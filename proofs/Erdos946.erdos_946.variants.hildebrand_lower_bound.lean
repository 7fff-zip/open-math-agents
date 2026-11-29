import FormalConjectures.ErdosProblems.«946»
import Mathlib

/-!
# Hildebrand's lower bound for Erdos Problem 946

We prove `(fun x => x / (x.log.log)^3) =O[atTop] Erdos946.erdos946Count`, showing that
the number of `n <= x` with `tau(n) = tau(n + 1)` is `>> x / (log log x)^3` (Hildebrand 1987).

Architecture and attributions:
- The seven-dimensional Selberg-weighted sieve (Sections 1-5) adapts the verified
  dimension-seven Selberg-weighted sieve from PR #37105 (`Erdos946.erdos_946.variants.heathbrown_lower_bound`,
  by @Rickxscz, adapting @mattdorman's PR #16901), uniformized over Hildebrand's family of
  admissible 7-tuples via an explicit bad-prime set `Sbad` and normalized `Hsum` upper bound.
- The seven-point divisor-balance witness (`HeathBrownSeven.seven`) is adapted from @marcusbuffett.
- The prime-square counting bound (`SquareFactorCount.card_largePrimeSquareRows_le`) is adapted
  from @justusklocke-cloud.
- Sections 6-9 implement Hildebrand's (1987) uniform squarefree sieve filtering, CRT construction
  with exact local root counts, reciprocal mass estimate (4.6) via elementary prime-set recursion,
  and unique reconstruction to establish the `x / (log log x)^3` lower bound.
-/

namespace Erdos946Hildebrand

open Finset Filter Real
open scoped Classical ArithmeticFunction.sigma BigOperators

structure Form7 where
  s : Fin 7 → ℕ
  c : Fin 7 → ℕ
  hs : ∀ i,0< s i
  hdistinct : ∀ i j,i ≠ j → s i*c j ≠ s j*c i
  hadm : ∀ p : ℕ,p.Prime → ∃ t : ℕ,∀ i,¬ p ∣ s i*t+c i

def F (F7 : Form7) (n : ℕ) : ℕ :=
  ∏ i : Fin 7,(F7.s i*n+F7.c i)

def Msc (F7 : Form7) : ℕ :=
  max 1 (∑ i : Fin 7,(F7.s i+F7.c i))

def P0 (F7 : Form7) : ℕ :=
  max 60 (max (Msc F7) (∑ i : Fin 7,∑ j : Fin 7,F7.s i*F7.c j))

def Bmin (F7 : Form7) : ℕ :=
  max 6000 (max (P0 F7+1) (2*Msc F7))

lemma Msc_pos (F7 : Form7) : 0< Msc F7 :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

lemma P0_ge_60 (F7 : Form7) : 60≤ P0 F7 := le_max_left _ _

lemma s_le_Msc (F7 : Form7) (i : Fin 7) : F7.s i≤ Msc F7 := by
  have h1 : F7.s i≤ F7.s i+F7.c i := Nat.le_add_right _ _
  have h2 : F7.s i+F7.c i≤ ∑ k : Fin 7,(F7.s k+F7.c k) :=
    single_le_sum (f := fun k => F7.s k+F7.c k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (h1.trans h2).trans (le_max_right _ _)

lemma s_add_c_le_Msc (F7 : Form7) (i : Fin 7) : F7.s i+F7.c i≤ Msc F7 :=
  (single_le_sum (f := fun k => F7.s k+F7.c k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
    (le_max_right _ _)

lemma s_le_P0 (F7 : Form7) (i : Fin 7) : F7.s i≤ P0 F7 :=
  (s_le_Msc F7 i).trans ((le_max_left _ _).trans (le_max_right _ _))

lemma s_mul_c_le_P0 (F7 : Form7) (i j : Fin 7) : F7.s i*F7.c j≤ P0 F7 := by
  have h1 : F7.s i*F7.c j≤ ∑ k : Fin 7,F7.s i*F7.c k :=
    single_le_sum (f := fun k => F7.s i*F7.c k) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have h2 : ∑ k : Fin 7,F7.s i*F7.c k≤ ∑ a : Fin 7,∑ k : Fin 7,F7.s a*F7.c k :=
    single_le_sum (f := fun a => ∑ k : Fin 7,F7.s a*F7.c k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))

lemma F_pos (F7 : Form7) {n : ℕ} (hn : 0< n) : 0< F F7 n := by
  unfold F
  exact prod_pos fun i _ => Nat.add_pos_left (Nat.mul_pos (F7.hs i) hn) _

lemma F_le_of_le (F7 : Form7) {n X : ℕ} (hX : 1≤ X) (hn : n≤ 2*X) :
    F F7 n≤ (2*Msc F7*X)^7 := by
  unfold F
  calc ∏ i : Fin 7,(F7.s i*n+F7.c i)
      ≤ ∏ _i : Fin 7,(2*Msc F7*X) := by
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro i _
        have hsc := s_add_c_le_Msc F7 i
        have h1 : F7.s i*n≤ F7.s i*(2*X) := Nat.mul_le_mul_left _ hn
        have h2 : F7.c i≤ F7.c i*(2*X) := Nat.le_mul_of_pos_right _ (by omega)
        nlinarith
    _ = (2*Msc F7*X)^7 := by simp

lemma prime_dvd_F_iff (F7 : Form7) {p n : ℕ} (hp : p.Prime) :
    p ∣ F F7 n ↔ ∃ i : Fin 7,p ∣ F7.s i*n+F7.c i := by
  unfold F
  rw [hp.prime.dvd_finsetProd_iff]
  simp

lemma cross_dvd_of_common_dvd (F7 : Form7) {p n : ℕ} {i j : Fin 7}
    (hi : p ∣ F7.s i*n+F7.c i) (hj : p ∣ F7.s j*n+F7.c j) :
    (F7.s i*F7.c j< F7.s j*F7.c i → p ∣ F7.s j*F7.c i - F7.s i*F7.c j) ∧
    (F7.s j*F7.c i< F7.s i*F7.c j → p ∣ F7.s i*F7.c j - F7.s j*F7.c i) := by
  have h1 : p ∣ F7.s j*(F7.s i*n+F7.c i) := dvd_mul_of_dvd_right hi _
  have h2 : p ∣ F7.s i*(F7.s j*n+F7.c j) := dvd_mul_of_dvd_right hj _
  constructor
  · intro hlt
    have heq : F7.s i*(F7.s j*n+F7.c j)+(F7.s j*F7.c i - F7.s i*F7.c j) =
        F7.s j*(F7.s i*n+F7.c i) := by
      have : F7.s i*F7.c j+(F7.s j*F7.c i - F7.s i*F7.c j)=F7.s j*F7.c i :=
        Nat.add_sub_cancel' hlt.le
      nlinarith
    exact (Nat.dvd_add_right h2).mp (heq.symm ▸ h1)
  · intro hlt
    have heq : F7.s j*(F7.s i*n+F7.c i)+(F7.s i*F7.c j - F7.s j*F7.c i) =
        F7.s i*(F7.s j*n+F7.c j) := by
      have : F7.s j*F7.c i+(F7.s i*F7.c j - F7.s j*F7.c i)=F7.s i*F7.c j :=
        Nat.add_sub_cancel' hlt.le
      nlinarith
    exact (Nat.dvd_add_right h1).mp (heq.symm ▸ h2)

lemma not_common_dvd_of_gt_P0 (F7 : Form7) {p n : ℕ} {i j : Fin 7}
    (hpP0 : P0 F7< p) (hne : i ≠ j)
    (hi : p ∣ F7.s i*n+F7.c i) (hj : p ∣ F7.s j*n+F7.c j) : False := by
  have hdiff := F7.hdistinct i j hne
  have hcr := cross_dvd_of_common_dvd F7 hi hj
  rcases lt_or_gt_of_ne hdiff with hlt | hgt
  · have hd := hcr.1 hlt
    have hpos : 0< F7.s j*F7.c i - F7.s i*F7.c j := Nat.sub_pos_of_lt hlt
    have hle : F7.s j*F7.c i - F7.s i*F7.c j≤ P0 F7 :=
      (Nat.sub_le _ _).trans (s_mul_c_le_P0 F7 j i)
    exact (Nat.le_of_dvd hpos hd).not_gt (lt_of_le_of_lt hle hpP0)
  · have hd := hcr.2 hgt
    have hpos : 0< F7.s i*F7.c j - F7.s j*F7.c i := Nat.sub_pos_of_lt hgt
    have hle : F7.s i*F7.c j - F7.s j*F7.c i≤ P0 F7 :=
      (Nat.sub_le _ _).trans (s_mul_c_le_P0 F7 i j)
    exact (Nat.le_of_dvd hpos hd).not_gt (lt_of_le_of_lt hle hpP0)

lemma pairwise_coprime_of_rough (F7 : Form7) {B n : ℕ} (hB : P0 F7≤ B) (hn : 0< n)
    (hrough : ∀ p ∈ (F F7 n).primeFactors,B< p) :
    ∀ i j : Fin 7,i ≠ j → Nat.Coprime (F7.s i*n+F7.c i) (F7.s j*n+F7.c j) := by
  intro i j hne
  apply Nat.coprime_of_dvd
  intro p hp hip hjp
  have hpF : p ∈ (F F7 n).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp,(prime_dvd_F_iff F7 hp).mpr ⟨i,hip⟩,(F_pos F7 hn).ne'⟩
  exact not_common_dvd_of_gt_P0 F7 (lt_of_le_of_lt hB (hrough p hpF)) hne hip hjp

lemma sum_primeFactors_card_eq_F (F7 : Form7) {B n : ℕ} (hB : P0 F7≤ B) (hn : 0< n)
    (hrough : ∀ p ∈ (F F7 n).primeFactors,B< p) :
    ∑ i : Fin 7,(F7.s i*n+F7.c i).primeFactors.card=(F F7 n).primeFactors.card := by
  have hcop := pairwise_coprime_of_rough F7 hB hn hrough
  have hbiUnion : (F F7 n).primeFactors =
      (Finset.univ : Finset (Fin 7)).biUnion (fun i => (F7.s i*n+F7.c i).primeFactors) := by
    ext p
    simp only [Nat.mem_primeFactors,mem_biUnion,mem_univ,true_and,
      (F_pos F7 hn).ne',ne_eq,not_false_eq_true,and_true]
    constructor
    · rintro ⟨hp,hd⟩
      obtain ⟨i,hid⟩ := (prime_dvd_F_iff F7 hp).mp hd
      have hpos_i : F7.s i*n+F7.c i ≠ 0 := (Nat.add_pos_left (Nat.mul_pos (F7.hs i) hn) _).ne'
      exact ⟨i,hp,hid,hpos_i⟩
    · rintro ⟨i,hp,hid,_⟩
      exact ⟨hp,(prime_dvd_F_iff F7 hp).mpr ⟨i,hid⟩⟩
  rw [hbiUnion,card_biUnion]
  intro i _ j _ hne
  dsimp only [Function.onFun]
  rw [disjoint_left]
  intro p hpi hpj
  rw [Nat.mem_primeFactors] at hpi hpj
  have h1 : p ∣ Nat.gcd (F7.s i*n+F7.c i) (F7.s j*n+F7.c j) := Nat.dvd_gcd hpi.2.1 hpj.2.1
  rw [(hcop i j hne).gcd_eq_one] at h1
  exact hpi.1.not_dvd_one h1

lemma F_mod_dvd_iff (F7 : Form7) {d a b : ℕ} (hab : a % d=b % d) :
    d ∣ F F7 a ↔ d ∣ F F7 b := by
  have hcong : F F7 a ≡ F F7 b [MOD d] := by
    unfold F
    have hterm : ∀ i : Fin 7,F7.s i*a+F7.c i ≡ F7.s i*b+F7.c i [MOD d] := fun i =>
      ((Nat.ModEq.refl (F7.s i)).mul hab).add_right (F7.c i)
    generalize (Finset.univ : Finset (Fin 7))=S
    induction S using Finset.induction_on with
    | empty => simp [Nat.ModEq.refl]
    | @insert i S hi ih =>
      rw [prod_insert hi,prod_insert hi]
      exact (hterm i).mul ih
  exact Nat.ModEq.dvd_iff hcong dvd_rfl

def omegaP (F7 : Form7) (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun a => p ∣ F F7 a)).card

lemma exists_unique_root_mod_prime {p s c : ℕ} (hp : p.Prime) (hs : ¬ p ∣ s) :
    ∃! a,a< p ∧ p ∣ s*a+c := by
  have : Fact p.Prime := ⟨hp⟩
  have hs0 : (s : ZMod p) ≠ 0 := by
    intro h
    exact hs ((ZMod.natCast_eq_zero_iff s p).mp h)
  let x : ZMod p := -(c : ZMod p)*(s : ZMod p)⁻¹
  refine ⟨x.val,⟨x.val_lt,?_⟩,?_⟩
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp only [x]
    calc (s : ZMod p)*(-(c : ZMod p)*(s : ZMod p)⁻¹)+(c : ZMod p)
        = -(c : ZMod p)*((s : ZMod p)*(s : ZMod p)⁻¹)+(c : ZMod p) := by ring
      _ = -(c : ZMod p)*1+(c : ZMod p) := by rw [mul_inv_cancel₀ hs0]
      _ = 0 := by ring
  · intro a ⟨ha,hda⟩
    have ha0 : ((s*a+c : ℕ) : ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hda
    push_cast at ha0
    have ha_eq : (a : ZMod p)=x := by
      have h1 : (s : ZMod p)*(a : ZMod p)=-(c : ZMod p) := eq_neg_of_add_eq_zero_left ha0
      calc (a : ZMod p)=(s : ZMod p)⁻¹*((s : ZMod p)*(a : ZMod p)) := by
            rw [← mul_assoc,inv_mul_cancel₀ hs0,one_mul]
        _ = (s : ZMod p)⁻¹*-(c : ZMod p) := by rw [h1]
        _ = x := by dsimp only [x]; ring
    have hval := congrArg ZMod.val ha_eq
    rwa [ZMod.val_natCast_of_lt ha] at hval

lemma omegaP_lt_self (F7 : Form7) {p : ℕ} (hp : p.Prime) : omegaP F7 p< p := by
  unfold omegaP
  obtain ⟨t,ht⟩ := F7.hadm p hp
  have hnot_t : ¬ p ∣ F F7 t := by
    rw [prime_dvd_F_iff F7 hp]
    push Not
    exact ht
  have hnot_mod : ¬ p ∣ F F7 (t % p) := by
    rw [F_mod_dvd_iff F7 (Nat.mod_mod t p)]
    exact hnot_t
  have hss : (Finset.range p).filter (fun a => p ∣ F F7 a) ⊂ Finset.range p := by
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    exact ⟨t % p,mem_range.mpr (Nat.mod_lt t hp.pos),
      fun h => hnot_mod (mem_filter.mp h).2⟩
  simpa using card_lt_card hss

lemma omegaP_le_seven (F7 : Form7) {p : ℕ} (hp : p.Prime) : omegaP F7 p≤ 7 := by
  unfold omegaP
  have hsub : (Finset.range p).filter (fun a => p ∣ F F7 a) ⊆
      (Finset.univ : Finset (Fin 7)).biUnion
        (fun i => (Finset.range p).filter (fun a => p ∣ F7.s i*a+F7.c i)) := by
    intro a ha
    rw [mem_filter] at ha
    obtain ⟨i,hid⟩ := (prime_dvd_F_iff F7 hp).mp ha.2
    exact mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨ha.1,hid⟩⟩
  calc ((Finset.range p).filter (fun a => p ∣ F F7 a)).card
      ≤ ((Finset.univ : Finset (Fin 7)).biUnion
          (fun i => (Finset.range p).filter (fun a => p ∣ F7.s i*a+F7.c i))).card :=
        card_le_card hsub
    _ ≤ ∑ i : Fin 7,((Finset.range p).filter (fun a => p ∣ F7.s i*a+F7.c i)).card :=
        card_biUnion_le
    _ ≤ ∑ _i : Fin 7,1 := by
        apply sum_le_sum
        intro i _
        by_cases hsp : p ∣ F7.s i
        · have hnotc : ¬ p ∣ F7.c i := by
            intro hcp
            obtain ⟨t,ht⟩ := F7.hadm p hp
            exact ht i (dvd_add (dvd_mul_of_dvd_left hsp t) hcp)
          have hempty : (Finset.range p).filter (fun a => p ∣ F7.s i*a+F7.c i)=∅ := by
            ext a
            simp only [mem_filter,notMem_empty,iff_false,not_and]
            intro _ hd
            exact hnotc ((Nat.dvd_add_right (dvd_mul_of_dvd_left hsp a)).mp hd)
          simp [hempty]
        · obtain ⟨a0,⟨ha0,hda0⟩,huniq⟩ := exists_unique_root_mod_prime hp hsp
          have heq : (Finset.range p).filter (fun a => p ∣ F7.s i*a+F7.c i)={a0} := by
            ext a
            simp only [mem_filter,mem_range,mem_singleton]
            exact ⟨fun h => huniq a h,fun h => h ▸ ⟨ha0,hda0⟩⟩
          simp [heq]
    _ = 7 := by simp

lemma omegaP_eq_seven (F7 : Form7) {p : ℕ} (hp : p.Prime) (hpP0 : P0 F7< p) :
    omegaP F7 p=7 := by
  unfold omegaP
  have heq : (Finset.range p).filter (fun a => p ∣ F F7 a) =
      (Finset.univ : Finset (Fin 7)).biUnion
        (fun i => (Finset.range p).filter (fun a => p ∣ F7.s i*a+F7.c i)) := by
    ext a
    simp only [mem_filter,mem_biUnion,mem_univ,true_and]
    constructor
    · rintro ⟨ha,hd⟩
      obtain ⟨i,hid⟩ := (prime_dvd_F_iff F7 hp).mp hd
      exact ⟨i,ha,hid⟩
    · rintro ⟨i,ha,hid⟩
      exact ⟨ha,(prime_dvd_F_iff F7 hp).mpr ⟨i,hid⟩⟩
  rw [heq,card_biUnion]
  · have h1 : ∀ i : Fin 7,((Finset.range p).filter (fun a => p ∣ F7.s i*a+F7.c i)).card=1 := by
      intro i
      have hndvd : ¬ p ∣ F7.s i := by
        intro hd
        have := Nat.le_of_dvd (F7.hs i) hd
        have := s_le_P0 F7 i
        omega
      obtain ⟨a0,⟨ha0,hda0⟩,huniq⟩ := exists_unique_root_mod_prime hp hndvd
      have hs : (Finset.range p).filter (fun a => p ∣ F7.s i*a+F7.c i)={a0} := by
        ext a
        simp only [mem_filter,mem_range,mem_singleton]
        exact ⟨fun h => huniq a h,fun h => h ▸ ⟨ha0,hda0⟩⟩
      simp [hs]
    rw [sum_congr rfl fun i _ => h1 i]
    simp
  · intro i _ j _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro a hai haj
    rw [mem_filter] at hai haj
    exact not_common_dvd_of_gt_P0 F7 hpP0 hne hai.2 haj.2

def omegaD (F7 : Form7) (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors,omegaP F7 p

lemma omegaD_one (F7 : Form7) : omegaD F7 1=1 := by
  simp [omegaD]

lemma omegaD_prime (F7 : Form7) {p : ℕ} (hp : p.Prime) : omegaD F7 p=omegaP F7 p := by
  simp [omegaD,hp.primeFactors]

lemma omegaD_pos_iff (F7 : Form7) (d : ℕ) :
    0< omegaD F7 d ↔ ∀ p ∈ d.primeFactors,0< omegaP F7 p := by
  unfold omegaD
  constructor
  · intro h p hp
    by_contra h0
    have hz : omegaP F7 p=0 := by omega
    have := prod_eq_zero hp hz
    omega
  · intro h
    exact prod_pos h

lemma omegaD_pos_of_dvd (F7 : Form7) {d e : ℕ} (hd : 0< omegaD F7 d)
    (he : e ∣ d) (hd0 : d ≠ 0) : 0< omegaD F7 e := by
  rw [omegaD_pos_iff] at hd ⊢
  intro p hp
  exact hd p (Nat.primeFactors_mono he hd0 hp)

lemma omegaD_pos_of_dvd_F (F7 : Form7) {d n : ℕ} (hd : d ∣ F F7 n) :
    0< omegaD F7 d := by
  rw [omegaD_pos_iff]
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ F F7 n := (Nat.dvd_of_mem_primeFactors hp).trans hd
  have hpmod : p ∣ F F7 (n % p) := (F_mod_dvd_iff F7 (Nat.mod_mod n p)).mpr hpn
  exact card_pos.mpr ⟨n % p,mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt n hprime.pos),hpmod⟩⟩

lemma omegaD_mul_of_coprime (F7 : Form7) {a b : ℕ} (hab : Nat.Coprime a b) :
    omegaD F7 (a*b)=omegaD F7 a*omegaD F7 b := by
  unfold omegaD
  rw [hab.primeFactors_mul,prod_union hab.disjoint_primeFactors]

lemma omegaD_lcm_pos (F7 : Form7) {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : 0< omegaD F7 a) (hb : 0< omegaD F7 b) : 0< omegaD F7 (Nat.lcm a b) := by
  rw [omegaD_pos_iff] at ha hb ⊢
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hplcm := Nat.dvd_of_mem_primeFactors hp
  have hpmul : p ∣ a*b := hplcm.trans (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))
  rcases hprime.dvd_mul.mp hpmul with hpa | hpb
  · exact ha p (Nat.mem_primeFactors.mpr ⟨hprime,hpa,ha0⟩)
  · exact hb p (Nat.mem_primeFactors.mpr ⟨hprime,hpb,hb0⟩)

lemma card_roots_mod_squarefree (F7 : Form7) {d : ℕ} (hd : Squarefree d) :
    ((Finset.range d).filter (fun a => d ∣ F F7 a)).card=omegaD F7 d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d=1
    · subst hd1
      simp [omegaD_one]
    have hd_pos : 0< d := Nat.pos_of_ne_zero hd.ne_zero
    have hd_gt1 : 1< d := by omega
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd_gt1.ne'
    obtain ⟨m,rfl⟩ := hpd
    have hcop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      exact hp.not_isUnit (hd p ⟨m/p,by have := Nat.mul_div_cancel' hpm; nlinarith⟩)
    have hm_sf : Squarefree m := hd.squarefree_of_dvd (dvd_mul_left m p)
    have hm_lt : m< p*m := by
      have hm_pos : 0< m := Nat.pos_of_ne_zero hm_sf.ne_zero
      nlinarith [hp.one_lt]
    rw [omegaD_mul_of_coprime F7 hcop,omegaD_prime F7 hp,← ih m hm_lt hm_sf]
    let Sp := (Finset.range p).filter (fun a => p ∣ F F7 a)
    let Sm := (Finset.range m).filter (fun a => m ∣ F F7 a)
    let Spm := (Finset.range (p*m)).filter (fun a => p*m ∣ F F7 a)
    change Spm.card=Sp.card*Sm.card
    rw [← card_product]
    apply card_bij (fun a _ => (a % p,a % m))
    · intro a ha
      rw [mem_filter,mem_range] at ha
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a hp.pos),?_⟩,
              mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt a (Nat.pos_of_ne_zero hm_sf.ne_zero)),?_⟩⟩
      · exact (F_mod_dvd_iff F7 (Nat.mod_mod a p)).mpr ((dvd_mul_right p m).trans ha.2)
      · exact (F_mod_dvd_iff F7 (Nat.mod_mod a m)).mpr ((dvd_mul_left m p).trans ha.2)
    · intro a ha b hb hpair
      rw [Prod.mk.injEq] at hpair
      rw [mem_filter,mem_range] at ha hb
      have hmod : a ≡ b [MOD p*m] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hpair.1,hpair.2⟩
      rw [Nat.ModEq,Nat.mod_eq_of_lt ha.1,Nat.mod_eq_of_lt hb.1] at hmod
      exact hmod
    · intro ⟨x,y⟩ hxy
      rw [mem_product] at hxy
      obtain ⟨hx,hy⟩ := hxy
      rw [mem_filter,mem_range] at hx hy
      let crt := Nat.chineseRemainder hcop x y
      let a := crt.val % (p*m)
      have ha_lt : a< p*m := Nat.mod_lt _ (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hm_sf.ne_zero))
      have hap : a % p=x := by
        have h1 : a ≡ crt.val [MOD p] := (Nat.mod_modEq crt.val (p*m)).of_dvd (dvd_mul_right p m)
        have h2 : crt.val ≡ x [MOD p] := crt.property.1
        have h3 : a ≡ x [MOD p] := h1.trans h2
        rwa [Nat.ModEq,Nat.mod_eq_of_lt hx.1] at h3
      have ham : a % m=y := by
        have h1 : a ≡ crt.val [MOD m] := (Nat.mod_modEq crt.val (p*m)).of_dvd (dvd_mul_left m p)
        have h2 : crt.val ≡ y [MOD m] := crt.property.2
        have h3 : a ≡ y [MOD m] := h1.trans h2
        rwa [Nat.ModEq,Nat.mod_eq_of_lt hy.1] at h3
      refine ⟨a,mem_filter.mpr ⟨mem_range.mpr ha_lt,?_⟩,Prod.ext hap ham⟩
      have hdp : p ∣ F F7 a := (F_mod_dvd_iff F7 (by rw [hap,Nat.mod_eq_of_lt hx.1])).mpr hx.2
      have hdm : m ∣ F F7 a := (F_mod_dvd_iff F7 (by rw [ham,Nat.mod_eq_of_lt hy.1])).mpr hy.2
      exact hcop.mul_dvd_of_dvd_of_dvd hdp hdm

noncomputable section

lemma count_mod_Ioc_bound (X d a : ℕ) (hd : 0< d) (ha : a< d) :
    |(((Ioc X (2*X)).filter (fun n => n % d=a)).card : ℝ) - (X : ℝ)/(d : ℝ)| ≤ 1 := by
  let q := X/d
  let r := X % d
  have hX : X=q*d+r := (Nat.div_add_mod' X d).symm
  have hr : r< d := Nat.mod_lt X hd
  let I1 := Ioc X (X+q*d)
  let I2 := Ioc (X+q*d) (2*X)
  have hdisj : Disjoint I1 I2 := by
    rw [disjoint_left]
    intro n hn1 hn2
    rw [mem_Ioc] at hn1 hn2
    omega
  have hunion : Ioc X (2*X)=I1 ∪ I2 := by
    ext n
    simp only [I1,I2,mem_union,mem_Ioc]
    omega
  have hcard1 : (I1.filter (fun n => n % d=a)).card=q := by
    have hbij : (I1.filter (fun n => n % d=a)).card=(Finset.range q).card := by
      apply card_bij (fun n _ => (n - (X+1))/d)
      · intro n hn
        rw [mem_filter,mem_Ioc] at hn
        rw [mem_range]
        have hlt : n - (X+1)< d*q := by
          have : n≤ X+q*d := hn.1.2
          have : q*d=d*q := mul_comm q d
          omega
        exact Nat.div_lt_of_lt_mul hlt
      · intro n1 hn1 n2 hn2 heq
        rw [mem_filter,mem_Ioc] at hn1 hn2
        have h1 := Nat.div_add_mod (n1 - (X+1)) d
        have h2 := Nat.div_add_mod (n2 - (X+1)) d
        have hmod_eq : (n1 - (X+1)) % d=(n2 - (X+1)) % d := by
          have hc : n1 ≡ n2 [MOD d] := hn1.2.trans hn2.2.symm
          have hsub1 : (n1 - (X+1))+(X+1)=n1 := by omega
          have hsub2 : (n2 - (X+1))+(X+1)=n2 := by omega
          exact Nat.ModEq.add_right_cancel' (X+1) (by rwa [hsub1,hsub2])
        have hsub_eq : n1 - (X+1)=n2 - (X+1) := by
          calc n1 - (X+1)=d*((n1 - (X+1))/d)+(n1 - (X+1)) % d := h1.symm
            _ = d*((n2 - (X+1))/d)+(n2 - (X+1)) % d := by rw [heq,hmod_eq]
            _ = n2 - (X+1) := h2
        omega
      · intro k hk
        rw [mem_range] at hk
        let base := X+1+k*d
        let step := (a+d - base % d) % d
        let n := base+step
        have hstep_lt : step< d := Nat.mod_lt _ hd
        have hn_mod : n % d=a := by
          have hb : base % d< d := Nat.mod_lt _ hd
          have hadd : base % d+(a+d - base % d)=a+d := by omega
          calc n % d=(base % d+step % d) % d := Nat.add_mod base step d
            _ = (base % d+(a+d - base % d) % d) % d := by rw [Nat.mod_mod]
            _ = (base % d+(a+d - base % d)) % d := by rw [Nat.add_mod_mod]
            _ = (a+d) % d := by rw [hadd]
            _ = a := by rw [Nat.add_mod_right,Nat.mod_eq_of_lt ha]
        have hn_mem : n ∈ I1.filter (fun m => m % d=a) := by
          rw [mem_filter,mem_Ioc]
          refine ⟨⟨by omega,?_⟩,hn_mod⟩
          have hk1 : k+1≤ q := hk
          have hmul_le : (k+1)*d≤ q*d := Nat.mul_le_mul_right d hk1
          have hkd : k*d+step< (k+1)*d := by nlinarith
          change X+1+k*d+step≤ X+q*d
          omega
        refine ⟨n,hn_mem,?_⟩
        have hsub : n - (X+1)=d*k+step := by
          change (X+1+k*d+step) - (X+1)=d*k+step
          have : k*d=d*k := mul_comm k d
          omega
        rw [hsub,Nat.mul_add_div hd,Nat.div_eq_of_lt hstep_lt,add_zero]
    simpa using hbij
  have hcard2 : (I2.filter (fun n => n % d=a)).card≤ 1 := by
    rw [card_le_one]
    intro n1 hn1 n2 hn2
    rw [mem_filter,mem_Ioc] at hn1 hn2
    have hdiff : n1< X+q*d+d ∧ n2< X+q*d+d := by omega
    have hmod : n1 ≡ n2 [MOD d] := hn1.2.trans hn2.2.symm
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : d ∣ n2 - n1 := (Nat.modEq_iff_dvd' hlt.le).mp hmod
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      omega
    · have hdvd : d ∣ n1 - n2 := (Nat.modEq_iff_dvd' hgt.le).mp hmod.symm
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hdvd
      omega
  have htot : ((Ioc X (2*X)).filter (fun n => n % d=a)).card =
      q+(I2.filter (fun n => n % d=a)).card := by
    rw [hunion,filter_union,card_union_of_disjoint
      (Finset.disjoint_filter_filter hdisj),hcard1]
  have hd_pos : (0 : ℝ)< d := Nat.cast_pos.mpr hd
  have hq_le : (q : ℝ)≤ (X : ℝ)/(d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    have : q*d≤ X := by omega
    exact_mod_cast this
  have hq_gt : (X : ℝ)/(d : ℝ)< (q : ℝ)+1 := by
    rw [div_lt_iff₀ hd_pos]
    have : X< (q+1)*d := by nlinarith
    exact_mod_cast this
  have hc2 : ((I2.filter (fun n => n % d=a)).card : ℝ)≤ 1 := by exact_mod_cast hcard2
  have hc2_nn : (0 : ℝ)≤ ((I2.filter (fun n => n % d=a)).card : ℝ) := Nat.cast_nonneg _
  rw [htot,Nat.cast_add,abs_le]
  constructor <;> linarith

lemma count_dvd_F_Ioc (F7 : Form7) (X d : ℕ) (hd : Squarefree d) :
    |(((Ioc X (2*X)).filter (fun n => d ∣ F F7 n)).card : ℝ) -
      (X : ℝ)*((omegaD F7 d : ℝ)/(d : ℝ))| ≤ (omegaD F7 d : ℝ) := by
  have hd_pos : 0< d := Nat.pos_of_ne_zero hd.ne_zero
  let Rset := (Finset.range d).filter (fun a => d ∣ F F7 a)
  have hRcard : Rset.card=omegaD F7 d := card_roots_mod_squarefree F7 hd
  have hpart : ((Ioc X (2*X)).filter (fun n => d ∣ F F7 n)).card =
      ∑ a ∈ Rset,((Ioc X (2*X)).filter (fun n => n % d=a)).card := by
    rw [← card_biUnion]
    · congr 1
      ext n
      simp only [mem_filter,mem_biUnion,Rset,mem_range]
      constructor
      · rintro ⟨hn,hdn⟩
        exact ⟨n % d,⟨Nat.mod_lt n hd_pos,(F_mod_dvd_iff F7 (Nat.mod_mod n d)).mpr hdn⟩,hn,rfl⟩
      · rintro ⟨a,⟨ha_lt,hda⟩,hn,hmod⟩
        exact ⟨hn,(F_mod_dvd_iff F7 (hmod.trans (Nat.mod_eq_of_lt ha_lt).symm)).mpr hda⟩
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro n hna hnb
      rw [mem_filter] at hna hnb
      exact hab (hna.2.symm.trans hnb.2)
  rw [hpart,Nat.cast_sum]
  have hmain : (X : ℝ)*((omegaD F7 d : ℝ)/(d : ℝ))=∑ _a ∈ Rset,(X : ℝ)/(d : ℝ) := by
    rw [sum_const,nsmul_eq_mul,hRcard]
    ring
  rw [hmain,← sum_sub_distrib]
  calc |∑ a ∈ Rset,((((Ioc X (2*X)).filter (fun n => n % d=a)).card : ℝ) -
          (X : ℝ)/(d : ℝ))|
      ≤ ∑ a ∈ Rset,|(((Ioc X (2*X)).filter (fun n => n % d=a)).card : ℝ) -
          (X : ℝ)/(d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Rset,(1 : ℝ) := by
        apply sum_le_sum
        intro a ha
        exact count_mod_Ioc_bound X d a hd_pos (mem_range.mp (mem_filter.mp ha).1)
    _ = (omegaD F7 d : ℝ) := by simp [hRcard]

def gF (F7 : Form7) (d : ℕ) : ℝ := (omegaD F7 d : ℝ)/(d : ℝ)

def phiG (F7 : Form7) (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors,
    if omegaP F7 p=0 then (1 : ℝ) else ((p : ℝ) - (omegaP F7 p : ℝ))/(omegaP F7 p : ℝ)

lemma gF_one (F7 : Form7) : gF F7 1=1 := by simp [gF,omegaD_one]

lemma phiG_one (F7 : Form7) : phiG F7 1=1 := by simp [phiG]

lemma gF_prime (F7 : Form7) {p : ℕ} (hp : p.Prime) : gF F7 p=(omegaP F7 p : ℝ)/(p : ℝ) := by
  simp [gF,omegaD_prime F7 hp]

lemma phiG_prime (F7 : Form7) {p : ℕ} (hp : p.Prime) (hom : 0< omegaP F7 p) :
    phiG F7 p=((p : ℝ) - (omegaP F7 p : ℝ))/(omegaP F7 p : ℝ) := by
  simp [phiG,hp.primeFactors,hom.ne']

lemma gF_nonneg (F7 : Form7) (d : ℕ) : 0≤ gF F7 d := by
  unfold gF; positivity

lemma gF_pos (F7 : Form7) {d : ℕ} (hd : 0< d) (hom : 0< omegaD F7 d) : 0< gF F7 d :=
  div_pos (Nat.cast_pos.mpr hom) (Nat.cast_pos.mpr hd)

lemma phiG_pos (F7 : Form7) (d : ℕ) : 0< phiG F7 d := by
  unfold phiG
  apply prod_pos
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  by_cases hom : omegaP F7 p=0
  · simp [hom]
  · simp only [hom,↓reduceIte]
    have hlt : (omegaP F7 p : ℝ)< (p : ℝ) := Nat.cast_lt.mpr (omegaP_lt_self F7 hprime)
    have hpos : (0 : ℝ)< (omegaP F7 p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hom)
    exact div_pos (sub_pos.mpr hlt) hpos

lemma gF_mul_coprime (F7 : Form7) {a b : ℕ} (hab : Nat.Coprime a b) :
    gF F7 (a*b)=gF F7 a*gF F7 b := by
  unfold gF
  rw [omegaD_mul_of_coprime F7 hab,Nat.cast_mul,Nat.cast_mul]
  ring

lemma phiG_mul_coprime (F7 : Form7) {a b : ℕ} (hab : Nat.Coprime a b) :
    phiG F7 (a*b)=phiG F7 a*phiG F7 b := by
  unfold phiG
  rw [hab.primeFactors_mul,prod_union hab.disjoint_primeFactors]

lemma inv_gF_prime_eq (F7 : Form7) {p : ℕ} (hp : p.Prime) (hom : 0< omegaP F7 p) :
    1/gF F7 p=1+phiG F7 p := by
  rw [gF_prime F7 hp,phiG_prime F7 hp hom]
  have hom0 : (omegaP F7 p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hom).ne'
  have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp.pos).ne'
  field_simp
  ring

lemma inv_gF_eq_sum_phiG (F7 : Form7) {a : ℕ} (ha : Squarefree a) (hom : 0< omegaD F7 a) :
    1/gF F7 a=∑ r ∈ a.divisors,phiG F7 r := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha1 : a=1
    · subst ha1; simp [gF_one,phiG_one]
    have ha_pos : 0< a := Nat.pos_of_ne_zero ha.ne_zero
    obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd ha1
    obtain ⟨m,rfl⟩ := hpa
    have hcop : Nat.Coprime p m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      exact hp.not_isUnit (ha p ⟨m/p,by have := Nat.mul_div_cancel' hpm; nlinarith⟩)
    have hm_sf : Squarefree m := ha.squarefree_of_dvd (dvd_mul_left m p)
    have hm_lt : m< p*m := by
      have hm_pos : 0< m := Nat.pos_of_ne_zero hm_sf.ne_zero
      nlinarith [hp.one_lt]
    have hom_p : 0< omegaP F7 p := by
      have := omegaD_pos_of_dvd F7 hom (dvd_mul_right p m) ha.ne_zero
      rwa [omegaD_prime F7 hp] at this
    have hom_m : 0< omegaD F7 m := omegaD_pos_of_dvd F7 hom (dvd_mul_left m p) ha.ne_zero
    rw [gF_mul_coprime F7 hcop,← one_div_mul_one_div,inv_gF_prime_eq F7 hp hom_p,
      ih m hm_lt hm_sf hom_m]
    have hdiv_eq : ∑ r ∈ (p*m).divisors,phiG F7 r =
        (∑ x ∈ p.divisors,phiG F7 x)*(∑ y ∈ m.divisors,phiG F7 y) := by
      rw [sum_mul_sum,← sum_product']
      symm
      apply sum_bij (fun xy _ => xy.1*xy.2)
      · intro xy hxy
        rw [mem_product,Nat.mem_divisors,Nat.mem_divisors] at hxy
        rw [Nat.mem_divisors]
        exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1,mul_ne_zero hxy.1.2 hxy.2.2⟩
      · intro xy1 hxy1 xy2 hxy2 heq
        rw [mem_product,Nat.mem_divisors,Nat.mem_divisors] at hxy1 hxy2
        have hc1 : Nat.Coprime xy1.1 xy2.2 := (hcop.coprime_dvd_left hxy1.1.1).coprime_dvd_right hxy2.2.1
        have hc2 : Nat.Coprime xy2.1 xy1.2 := (hcop.coprime_dvd_left hxy2.1.1).coprime_dvd_right hxy1.2.1
        have h1d2 : xy1.1 ∣ xy2.1 := hc1.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right xy1.1 xy1.2)
        have h2d1 : xy2.1 ∣ xy1.1 := hc2.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right xy2.1 xy2.2)
        have hx : xy1.1=xy2.1 := Nat.dvd_antisymm h1d2 h2d1
        have hpos : 0< xy1.1 := Nat.pos_of_dvd_of_pos hxy1.1.1 hp.pos
        have hy : xy1.2=xy2.2 := Nat.eq_of_mul_eq_mul_left hpos (hx ▸ heq)
        exact Prod.ext hx hy
      · intro r hr
        rw [Nat.mem_divisors] at hr
        by_cases hpr : p ∣ r
        · have hrm : r/p ∣ m := by
            obtain ⟨c,hc⟩ := hpr
            have hpm_dvd : p*c ∣ p*m := hc ▸ hr.1
            have hcm : c ∣ m := (mul_dvd_mul_iff_left hp.ne_zero).mp hpm_dvd
            rwa [hc,Nat.mul_div_cancel_left c hp.pos]
          refine ⟨(p,r/p),mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_rfl,hp.ne_zero⟩,
             Nat.mem_divisors.mpr ⟨hrm,hm_sf.ne_zero⟩⟩,Nat.mul_div_cancel' hpr⟩
        · have hrm : r ∣ m := (hp.coprime_iff_not_dvd.mpr hpr).symm.dvd_of_dvd_mul_left hr.1
          refine ⟨(1,r),mem_product.mpr
            ⟨Nat.mem_divisors.mpr ⟨one_dvd p,hp.ne_zero⟩,
             Nat.mem_divisors.mpr ⟨hrm,hm_sf.ne_zero⟩⟩,one_mul r⟩
      · intro xy hxy
        rw [mem_product,Nat.mem_divisors,Nat.mem_divisors] at hxy
        exact (phiG_mul_coprime F7 ((hcop.coprime_dvd_left hxy.1.1).coprime_dvd_right hxy.2.1)).symm
    rw [hdiv_eq,hp.divisors,sum_pair hp.ne_one.symm,phiG_one]

lemma gF_lcm_eq (F7 : Form7) {d1 d2 : ℕ} (h1 : Squarefree d1) (h2 : Squarefree d2)
    (hom1 : 0< omegaD F7 d1) :
    gF F7 (Nat.lcm d1 d2)=gF F7 d1*gF F7 d2*∑ r ∈ (Nat.gcd d1 d2).divisors,phiG F7 r := by
  have hd1_pos : 0< d1 := Nat.pos_of_ne_zero h1.ne_zero
  let g := Nat.gcd d1 d2
  have hg_sf : Squarefree g := h1.squarefree_of_dvd (Nat.gcd_dvd_left d1 d2)
  have hg_pos : 0< g := Nat.gcd_pos_of_pos_left d2 hd1_pos
  have hom_g : 0< omegaD F7 g := omegaD_pos_of_dvd F7 hom1 (Nat.gcd_dvd_left d1 d2) h1.ne_zero
  have h1' : d1=g*(d1/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 d2)).symm
  have h2' : d2=g*(d2/g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d1 d2)).symm
  have hcop1 : Nat.Coprime g (d1/g) := by
    apply Nat.coprime_of_dvd
    intro p hp hpg hpd
    exact hp.not_isUnit (h1 p (by rw [h1']; exact mul_dvd_mul hpg hpd))
  have hcop2 : Nat.Coprime g (d2/g) := by
    apply Nat.coprime_of_dvd
    intro p hp hpg hpd
    exact hp.not_isUnit (h2 p (by rw [h2']; exact mul_dvd_mul hpg hpd))
  have hcop12 : Nat.Coprime (d1/g) (d2/g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hlcm : Nat.lcm d1 d2=g*((d1/g)*(d2/g)) := by
    have hmul : Nat.gcd d1 d2*Nat.lcm d1 d2=d1*d2 := Nat.gcd_mul_lcm d1 d2
    have heq : g*Nat.lcm d1 d2=g*(g*((d1/g)*(d2/g))) := by
      calc g*Nat.lcm d1 d2=d1*d2 := hmul
        _ = (g*(d1/g))*(g*(d2/g)) := by rw [← h1',← h2']
        _ = g*(g*((d1/g)*(d2/g))) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos heq
  rw [hlcm,gF_mul_coprime F7 (hcop1.mul_right hcop2),gF_mul_coprime F7 hcop12]
  have hsum_g : ∑ r ∈ (Nat.gcd d1 d2).divisors,phiG F7 r=1/gF F7 g :=
    (inv_gF_eq_sum_phiG F7 hg_sf hom_g).symm
  rw [hsum_g]
  conv_rhs => rw [h1',h2',gF_mul_coprime F7 hcop1,gF_mul_coprime F7 hcop2]
  have hgp : gF F7 g ≠ 0 := (gF_pos F7 hg_pos hom_g).ne'
  field_simp

def sfLE (F7 : Form7) (R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun d => Squarefree d ∧ 0< omegaD F7 d)

def zW (F7 : Form7) (R r : ℕ) : ℝ :=
  if Squarefree r ∧ 0< omegaD F7 r ∧ r≤ R ∧ 1≤ r then
    ((ArithmeticFunction.moebius r : ℤ) : ℝ)*(1 - log (r : ℝ)/log (R : ℝ))
  else 0

def yW (F7 : Form7) (R r : ℕ) : ℝ :=
  zW F7 R r/phiG F7 r

def lam (F7 : Form7) (R d : ℕ) : ℝ :=
  if Squarefree d ∧ 0< omegaD F7 d ∧ d≤ R ∧ 1≤ d then
    (1/gF F7 d)*∑ r ∈ (sfLE F7 R).filter (fun r => d ∣ r),
      ((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)*yW F7 R r
  else 0

def selbergW (F7 : Form7) (R n : ℕ) : ℝ :=
  (∑ d ∈ (sfLE F7 R).filter (fun d => d ∣ F F7 n),lam F7 R d)^2

lemma lam_inversion (F7 : Form7) (R r : ℕ) (hr : r ∈ sfLE F7 R) :
    ∑ d ∈ (sfLE F7 R).filter (fun d => r ∣ d),lam F7 R d*gF F7 d=yW F7 R r := by
  have hr_prop := (mem_filter.mp hr).2
  have hr_bounds := mem_Icc.mp (mem_filter.mp hr).1
  have hinner : ∀ d ∈ (sfLE F7 R).filter (fun d => r ∣ d),
      lam F7 R d*gF F7 d=∑ m ∈ (sfLE F7 R).filter (fun m => d ∣ m),
        ((ArithmeticFunction.moebius (m/d) : ℤ) : ℝ)*yW F7 R m := by
    intro d hd
    have hd_mem := (mem_filter.mp hd).1
    have hd_prop := (mem_filter.mp hd_mem).2
    have hd_Icc := mem_Icc.mp (mem_filter.mp hd_mem).1
    have hgne : gF F7 d ≠ 0 := (gF_pos F7 (by omega) hd_prop.2).ne'
    simp only [lam,hd_prop.1,hd_prop.2,hd_Icc.1,hd_Icc.2,and_self,↓reduceIte]
    field_simp
  rw [sum_congr rfl hinner]
  have hswap : ∑ d ∈ (sfLE F7 R).filter (fun d => r ∣ d),
      ∑ m ∈ (sfLE F7 R).filter (fun m => d ∣ m),
        ((ArithmeticFunction.moebius (m/d) : ℤ) : ℝ)*yW F7 R m =
      ∑ m ∈ (sfLE F7 R).filter (fun m => r ∣ m),
        (∑ d ∈ (m/r).divisors,((ArithmeticFunction.moebius d : ℤ) : ℝ))*yW F7 R m := by
    trans ∑ d ∈ sfLE F7 R,∑ m ∈ sfLE F7 R,
      if r ∣ d ∧ d ∣ m then ((ArithmeticFunction.moebius (m/d) : ℤ) : ℝ)*yW F7 R m else 0
    · rw [sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases hrd : r ∣ d
      · simp [hrd,sum_filter]
      · simp [hrd]
    · rw [sum_comm]
      trans ∑ m ∈ (sfLE F7 R).filter (fun m => r ∣ m),
        ∑ d ∈ (sfLE F7 R).filter (fun d => r ∣ d ∧ d ∣ m),
          ((ArithmeticFunction.moebius (m/d) : ℤ) : ℝ)*yW F7 R m
      · rw [sum_filter]
        refine sum_congr rfl fun m _ => ?_
        by_cases hrm : r ∣ m
        · simp [hrm,sum_filter]
        · rw [if_neg hrm]
          refine sum_eq_zero fun d _ => ?_
          rw [if_neg]
          rintro ⟨h1,h2⟩
          exact hrm (h1.trans h2)
      · refine sum_congr rfl fun m hm => ?_
        rw [sum_mul]
        have hm_mem := (mem_filter.mp hm).1
        have hrm : r ∣ m := (mem_filter.mp hm).2
        have hm_prop := (mem_filter.mp hm_mem).2
        have hm_Icc := mem_Icc.mp (mem_filter.mp hm_mem).1
        apply sum_bij (fun d _ => m/d)
        · intro d hd
          have hdm : d ∣ m := (mem_filter.mp hd).2.2
          have hrd : r ∣ d := (mem_filter.mp hd).2.1
          have hm_pos : 0< m := by omega
          have hr_pos : 0< r := by omega
          rw [Nat.mem_divisors]
          refine ⟨?_,(Nat.div_pos (Nat.le_of_dvd hm_pos hrm) hr_pos).ne'⟩
          obtain ⟨a,rfl⟩ := hrd
          obtain ⟨b,hb⟩ := hdm
          have ha_pos : 0< a := by
            by_contra ha0; simp at ha0; subst ha0; simp at hb; omega
          have hmd : m/(r*a)=b := by
            rw [hb,Nat.mul_div_cancel_left b (Nat.mul_pos hr_pos ha_pos)]
          have hmr : m/r=a*b := by
            rw [hb,mul_assoc,Nat.mul_div_cancel_left (a*b) hr_pos]
          rw [hmd,hmr]
          exact dvd_mul_left b a
        · intro d1 hd1 d2 hd2 heq
          have hd1m := (mem_filter.mp hd1).2.2
          have hd2m := (mem_filter.mp hd2).2.2
          have hm_pos : 0< m := by omega
          have hq1 : d1*(m/d1)=m := Nat.mul_div_cancel' hd1m
          have hq2 : d2*(m/d2)=m := Nat.mul_div_cancel' hd2m
          have hpos : 0< m/d1 := Nat.div_pos (Nat.le_of_dvd hm_pos hd1m)
            (Nat.pos_of_dvd_of_pos hd1m hm_pos)
          rw [heq] at hq1
          exact Nat.eq_of_mul_eq_mul_right (heq ▸ hpos) (hq1.trans hq2.symm)
        · intro k hk
          rw [Nat.mem_divisors] at hk
          have hk_pos : 0< k := Nat.pos_of_dvd_of_pos hk.1 (Nat.pos_of_ne_zero hk.2)
          have hkm : k ∣ m := hk.1.trans (Nat.div_dvd_of_dvd hrm)
          refine ⟨m/k,?_,Nat.div_div_self hkm (by omega)⟩
          rw [mem_filter]
          have hmk_dvd : m/k ∣ m := Nat.div_dvd_of_dvd hkm
          have hmk_pos : 0< m/k := Nat.div_pos (Nat.le_of_dvd (by omega) hkm) hk_pos
          have hmk_le : m/k≤ R := (Nat.div_le_self m k).trans hm_Icc.2
          have hr_dvd_mk : r ∣ m/k := by
            obtain ⟨c,hc⟩ := hk.1
            refine ⟨c,?_⟩
            have h1 : r*(m/r)=m := Nat.mul_div_cancel' hrm
            have h2 : k*(m/k)=m := Nat.mul_div_cancel' hkm
            have : k*(r*c)=k*(m/k) := by
              calc k*(r*c)=r*(k*c) := by ring
                _ = r*(m/r) := by rw [← hc]
                _ = m := h1
                _ = k*(m/k) := h2.symm
            exact (Nat.eq_of_mul_eq_mul_left hk_pos this).symm
          exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hmk_pos,hmk_le⟩,
            hm_prop.1.squarefree_of_dvd hmk_dvd,
            omegaD_pos_of_dvd F7 hm_prop.2 hmk_dvd hm_prop.1.ne_zero⟩,hr_dvd_mk,hmk_dvd⟩
        · intro _ _; rfl
  rw [hswap]
  rw [sum_eq_single r]
  · have hrr : r/r=1 := Nat.div_self (by omega)
    simp [hrr]
  · intro m hm hmr
    have hrm : r ∣ m := (mem_filter.mp hm).2
    have hne1 : m/r ≠ 1 := by
      intro h1
      have := Nat.mul_div_cancel' hrm
      rw [h1,mul_one] at this
      exact hmr this.symm
    have hmu0 : ∑ d ∈ (m/r).divisors,(ArithmeticFunction.moebius d : ℤ)=0 := by
      have h1 : (ArithmeticFunction.moebius*(ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (m/r) =
          ∑ d ∈ (m/r).divisors,(ArithmeticFunction.moebius d : ℤ) := by
        simpa using ArithmeticFunction.coe_mul_zeta_apply (f := ArithmeticFunction.moebius) (x := m/r)
      rw [← h1,ArithmeticFunction.moebius_mul_coe_zeta]
      simp [hne1]
    have hmu0R : ∑ d ∈ (m/r).divisors,((ArithmeticFunction.moebius d : ℤ) : ℝ)=0 := by
      exact_mod_cast hmu0
    rw [hmu0R,zero_mul]
  · intro hnot
    exact absurd (mem_filter.mpr ⟨hr,dvd_rfl⟩) hnot

lemma selberg_diag_main (F7 : Form7) (R : ℕ) :
    ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm d1 d2) =
      ∑ r ∈ sfLE F7 R,(zW F7 R r)^2/phiG F7 r := by
  have h1 : ∀ d1 ∈ sfLE F7 R,∀ d2 ∈ sfLE F7 R,
      lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm d1 d2) =
      ∑ r ∈ sfLE F7 R,if r ∣ d1 ∧ r ∣ d2 then
        phiG F7 r*(lam F7 R d1*gF F7 d1)*(lam F7 R d2*gF F7 d2) else 0 := by
    intro d1 hd1 d2 hd2
    have hp1 := (mem_filter.mp hd1).2
    have hp2 := (mem_filter.mp hd2).2
    rw [gF_lcm_eq F7 hp1.1 hp2.1 hp1.2,Finset.mul_sum]
    have hsub : (Nat.gcd d1 d2).divisors=(sfLE F7 R).filter (fun r => r ∣ d1 ∧ r ∣ d2) := by
      ext r
      simp only [Nat.mem_divisors,mem_filter,sfLE,mem_Icc]
      have hd1_Icc := mem_Icc.mp (mem_filter.mp hd1).1
      have hg_pos : 0< Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 (by omega)
      constructor
      · rintro ⟨hrg,_⟩
        have hr1 := hrg.trans (Nat.gcd_dvd_left d1 d2)
        have hr2 := hrg.trans (Nat.gcd_dvd_right d1 d2)
        exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hr1 (by omega),
          (Nat.le_of_dvd (by omega) hr1).trans hd1_Icc.2⟩,
          hp1.1.squarefree_of_dvd hr1,
          omegaD_pos_of_dvd F7 hp1.2 hr1 hp1.1.ne_zero⟩,hr1,hr2⟩
      · rintro ⟨_,hr1,hr2⟩
        exact ⟨Nat.dvd_gcd hr1 hr2,hg_pos.ne'⟩
    rw [hsub,Finset.mul_sum,sum_filter]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  calc ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm d1 d2)
      = ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,∑ r ∈ sfLE F7 R,
          if r ∣ d1 ∧ r ∣ d2 then phiG F7 r*(lam F7 R d1*gF F7 d1)*(lam F7 R d2*gF F7 d2) else 0 :=
        sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => h1 d1 hd1 d2 hd2
    _ = ∑ d1 ∈ sfLE F7 R,∑ r ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
          if r ∣ d1 ∧ r ∣ d2 then phiG F7 r*(lam F7 R d1*gF F7 d1)*(lam F7 R d2*gF F7 d2) else 0 :=
        sum_congr rfl fun d1 _ => sum_comm
    _ = ∑ r ∈ sfLE F7 R,∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
          if r ∣ d1 ∧ r ∣ d2 then phiG F7 r*(lam F7 R d1*gF F7 d1)*(lam F7 R d2*gF F7 d2) else 0 :=
        sum_comm
    _ = ∑ r ∈ sfLE F7 R,phiG F7 r*(∑ d ∈ (sfLE F7 R).filter (fun d => r ∣ d),lam F7 R d*gF F7 d)^2 := by
        refine sum_congr rfl fun r _ => ?_
        rw [sq,sum_mul,Finset.mul_sum]
        trans ∑ d1 ∈ (sfLE F7 R).filter (fun d => r ∣ d),
            ∑ d2 ∈ (sfLE F7 R).filter (fun d => r ∣ d),
              phiG F7 r*(lam F7 R d1*gF F7 d1)*(lam F7 R d2*gF F7 d2)
        · rw [sum_filter]
          refine sum_congr rfl fun d1 _ => ?_
          by_cases h1r : r ∣ d1
          · simp [h1r,sum_filter]
          · simp [h1r]
        · refine sum_congr rfl fun d1 _ => ?_
          rw [Finset.mul_sum,Finset.mul_sum]
          refine sum_congr rfl fun d2 _ => by ring
    _ = ∑ r ∈ sfLE F7 R,(zW F7 R r)^2/phiG F7 r := by
        refine sum_congr rfl fun r hr => ?_
        rw [lam_inversion F7 R r hr,yW]
        have hph : phiG F7 r ≠ 0 := (phiG_pos F7 r).ne'
        field_simp

lemma selberg_diag_prime (F7 : Form7) (R p : ℕ) (hp : p.Prime) :
    ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
      lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2)) =
      gF F7 p*∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),
        (zW F7 R r+zW F7 R (p*r))^2/phiG F7 r := by
  by_cases hom0 : omegaP F7 p=0
  · have hgp0 : gF F7 p=0 := by rw [gF_prime F7 hp,hom0]; simp
    rw [hgp0,zero_mul]
    refine sum_eq_zero fun d1 hd1 => sum_eq_zero fun d2 hd2 => ?_
    have hsf1 := (mem_filter.mp hd1).2.1
    have hsf2 := (mem_filter.mp hd2).2.1
    have hne : Nat.lcm p (Nat.lcm d1 d2) ≠ 0 :=
      Nat.lcm_ne_zero hp.ne_zero (Nat.lcm_ne_zero hsf1.ne_zero hsf2.ne_zero)
    have hmem : p ∈ (Nat.lcm p (Nat.lcm d1 d2)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_lcm_left p _,hne⟩
    have homD0 : omegaD F7 (Nat.lcm p (Nat.lcm d1 d2))=0 :=
      prod_eq_zero hmem hom0
    simp [gF,homD0]
  have hom_pos : 0< omegaP F7 p := Nat.pos_of_ne_zero hom0
  let S0 := (sfLE F7 R).filter (fun d => ¬ p ∣ d)
  let lam' (d : ℕ) : ℝ := lam F7 R d+lam F7 R (p*d)
  have hcollapse : ∀ f : ℕ → ℝ,
      (∀ d,Squarefree d → ¬ p ∣ d → f (p*d)=f d) →
      ∑ d ∈ sfLE F7 R,lam F7 R d*f d=∑ d ∈ S0,lam' d*f d := by
    intro f hf
    have hsplit := (sum_filter_add_sum_filter_not (sfLE F7 R) (fun d => ¬ p ∣ d)
      (fun d => lam F7 R d*f d)).symm
    rw [hsplit]
    have hsecond : ∑ d ∈ (sfLE F7 R).filter (fun d => ¬ ¬ p ∣ d),lam F7 R d*f d =
        ∑ d ∈ S0,lam F7 R (p*d)*f d := by
      have hbi : ∑ d ∈ (sfLE F7 R).filter (fun d => p ∣ d),lam F7 R d*f d =
          ∑ d ∈ S0.filter (fun d => p*d≤ R),lam F7 R (p*d)*f d := by
        apply sum_bij (fun d _ => d/p)
        · intro d hd
          obtain ⟨hd_sfLE,hpd⟩ := mem_filter.mp hd
          have hd_prop := (mem_filter.mp hd_sfLE).2
          have hd_Icc := mem_Icc.mp (mem_filter.mp hd_sfLE).1
          have hdp_pos : 0< d/p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
          have hdp_le : d/p≤ R := (Nat.div_le_self d p).trans hd_Icc.2
          have hndvd : ¬ p ∣ d/p := by
            intro hpp
            exact hp.not_isUnit (hd_prop.1 p (by rw [← Nat.mul_div_cancel' hpd]; exact mul_dvd_mul_left p hpp))
          refine mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hdp_pos,hdp_le⟩,
              hd_prop.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd),
              omegaD_pos_of_dvd F7 hd_prop.2 (Nat.div_dvd_of_dvd hpd) hd_prop.1.ne_zero⟩,hndvd⟩,?_⟩
          rw [Nat.mul_div_cancel' hpd]; exact hd_Icc.2
        · intro d1 hd1 d2 hd2 heq
          rw [← Nat.mul_div_cancel' (mem_filter.mp hd1).2,
            ← Nat.mul_div_cancel' (mem_filter.mp hd2).2,heq]
        · intro d hd
          obtain ⟨hdS0,hpdR⟩ := mem_filter.mp hd
          obtain ⟨hd_sfLE,hndvd⟩ := mem_filter.mp hdS0
          have hd_prop := (mem_filter.mp hd_sfLE).2
          have hd_Icc := mem_Icc.mp (mem_filter.mp hd_sfLE).1
          have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hndvd
          have hpd_sf : Squarefree (p*d) := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree,hd_prop.1⟩
          have hpd_om : 0< omegaD F7 (p*d) := by
            rw [omegaD_mul_of_coprime F7 hcop,omegaD_prime F7 hp]
            exact Nat.mul_pos hom_pos hd_prop.2
          refine ⟨p*d,mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hd_Icc.1,hpdR⟩,hpd_sf,hpd_om⟩,
            dvd_mul_right p d⟩,Nat.mul_div_cancel_left d hp.pos⟩
        · intro d hd
          obtain ⟨hd_sfLE,hpd⟩ := mem_filter.mp hd
          have hd_sf := (mem_filter.mp hd_sfLE).2.1
          have hndvd : ¬ p ∣ d/p := by
            intro hpp
            exact hp.not_isUnit (hd_sf p (by rw [← Nat.mul_div_cancel' hpd]; exact mul_dvd_mul_left p hpp))
          rw [Nat.mul_div_cancel' hpd]
          congr 1
          have := hf (d/p) (hd_sf.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)) hndvd
          rwa [Nat.mul_div_cancel' hpd] at this
      have hsimp : (sfLE F7 R).filter (fun d => ¬ ¬ p ∣ d)=(sfLE F7 R).filter (fun d => p ∣ d) := by
        ext d; simp
      rw [hsimp,hbi]
      apply sum_subset (filter_subset _ _)
      intro d hd hnot
      rw [mem_filter] at hnot
      have hgt : ¬ p*d≤ R := fun hle => hnot ⟨hd,hle⟩
      simp [lam,hgt]
    rw [hsecond,← sum_add_distrib]
    refine sum_congr rfl fun d _ => by dsimp [lam']; ring
  have hlcm_p : ∀ a b : ℕ,Squarefree a → ¬ p ∣ a →
      Nat.lcm p (Nat.lcm (p*a) b)=Nat.lcm p (Nat.lcm a b) := by
    intro a b _ hnd
    rw [← Nat.lcm_assoc,← Nat.lcm_assoc]
    congr 1
    rw [Nat.lcm_eq_right (dvd_mul_right p a),(hp.coprime_iff_not_dvd.mpr hnd).lcm_eq_mul]
  have hstep1 : ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
      lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2)) =
      ∑ d1 ∈ S0,∑ d2 ∈ S0,lam' d1*lam' d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2)) := by
    calc ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
          lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2))
        = ∑ d1 ∈ sfLE F7 R,lam F7 R d1 *
            (∑ d2 ∈ sfLE F7 R,lam F7 R d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2))) := by
          refine sum_congr rfl fun d1 _ => ?_
          rw [Finset.mul_sum]; refine sum_congr rfl fun d2 _ => by ring
      _ = ∑ d1 ∈ S0,lam' d1 *
            (∑ d2 ∈ sfLE F7 R,lam F7 R d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2))) := by
          apply hcollapse
          intro d1 hsf1 hnd1
          refine sum_congr rfl fun d2 _ => by rw [hlcm_p d1 d2 hsf1 hnd1]
      _ = ∑ d1 ∈ S0,lam' d1 *
            (∑ d2 ∈ S0,lam' d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2))) := by
          refine sum_congr rfl fun d1 _ => ?_
          congr 1
          apply hcollapse
          intro d2 hsf2 hnd2
          rw [Nat.lcm_comm d1 (p*d2),hlcm_p d2 d1 hsf2 hnd2,Nat.lcm_comm d2 d1]
      _ = ∑ d1 ∈ S0,∑ d2 ∈ S0,lam' d1*lam' d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2)) := by
          refine sum_congr rfl fun d1 _ => ?_
          rw [Finset.mul_sum]; refine sum_congr rfl fun d2 _ => by ring
  rw [hstep1]
  have hstep2 : ∑ d1 ∈ S0,∑ d2 ∈ S0,lam' d1*lam' d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2)) =
      gF F7 p*∑ d1 ∈ S0,∑ d2 ∈ S0,lam' d1*lam' d2*gF F7 (Nat.lcm d1 d2) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun d1 hd1 => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun d2 hd2 => ?_
    have hnd1 := (mem_filter.mp hd1).2
    have hnd2 := (mem_filter.mp hd2).2
    have hnd_lcm : ¬ p ∣ Nat.lcm d1 d2 := by
      intro hd
      have hmul : p ∣ d1*d2 := hd.trans (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
      rcases hp.dvd_mul.mp hmul with h1 | h2
      · exact hnd1 h1
      · exact hnd2 h2
    have hcop : Nat.Coprime p (Nat.lcm d1 d2) := hp.coprime_iff_not_dvd.mpr hnd_lcm
    rw [hcop.lcm_eq_mul,gF_mul_coprime F7 hcop]
    ring
  rw [hstep2]
  congr 1
  have hdiag : ∑ d1 ∈ S0,∑ d2 ∈ S0,lam' d1*lam' d2*gF F7 (Nat.lcm d1 d2) =
      ∑ r ∈ S0,phiG F7 r*(∑ d ∈ S0.filter (fun d => r ∣ d),lam' d*gF F7 d)^2 := by
    have hterm : ∀ d1 ∈ S0,∀ d2 ∈ S0,
        lam' d1*lam' d2*gF F7 (Nat.lcm d1 d2) =
        ∑ r ∈ S0,if r ∣ d1 ∧ r ∣ d2 then
          phiG F7 r*(lam' d1*gF F7 d1)*(lam' d2*gF F7 d2) else 0 := by
      intro d1 hd1 d2 hd2
      have hp1 := (mem_filter.mp (mem_filter.mp hd1).1).2
      have hp2 := (mem_filter.mp (mem_filter.mp hd2).1).2
      have hnd1 := (mem_filter.mp hd1).2
      have hd1_Icc := mem_Icc.mp (mem_filter.mp (mem_filter.mp hd1).1).1
      rw [gF_lcm_eq F7 hp1.1 hp2.1 hp1.2,Finset.mul_sum]
      have hsub : (Nat.gcd d1 d2).divisors=S0.filter (fun r => r ∣ d1 ∧ r ∣ d2) := by
        ext r
        simp only [Nat.mem_divisors,mem_filter,S0,sfLE,mem_Icc]
        have hg_pos : 0< Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 (by omega)
        constructor
        · rintro ⟨hrg,_⟩
          have hr1 := hrg.trans (Nat.gcd_dvd_left d1 d2)
          have hr2 := hrg.trans (Nat.gcd_dvd_right d1 d2)
          exact ⟨⟨⟨⟨Nat.pos_of_dvd_of_pos hr1 (by omega),
            (Nat.le_of_dvd (by omega) hr1).trans hd1_Icc.2⟩,
            hp1.1.squarefree_of_dvd hr1,
            omegaD_pos_of_dvd F7 hp1.2 hr1 hp1.1.ne_zero⟩,
            fun hpr => hnd1 (hpr.trans hr1)⟩,hr1,hr2⟩
        · rintro ⟨_,hr1,hr2⟩
          exact ⟨Nat.dvd_gcd hr1 hr2,hg_pos.ne'⟩
      rw [hsub,Finset.mul_sum,sum_filter]
      refine sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    calc ∑ d1 ∈ S0,∑ d2 ∈ S0,lam' d1*lam' d2*gF F7 (Nat.lcm d1 d2)
        = ∑ d1 ∈ S0,∑ d2 ∈ S0,∑ r ∈ S0,
            if r ∣ d1 ∧ r ∣ d2 then phiG F7 r*(lam' d1*gF F7 d1)*(lam' d2*gF F7 d2) else 0 :=
          sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => hterm d1 hd1 d2 hd2
      _ = ∑ d1 ∈ S0,∑ r ∈ S0,∑ d2 ∈ S0,
            if r ∣ d1 ∧ r ∣ d2 then phiG F7 r*(lam' d1*gF F7 d1)*(lam' d2*gF F7 d2) else 0 :=
          sum_congr rfl fun d1 _ => sum_comm
      _ = ∑ r ∈ S0,∑ d1 ∈ S0,∑ d2 ∈ S0,
            if r ∣ d1 ∧ r ∣ d2 then phiG F7 r*(lam' d1*gF F7 d1)*(lam' d2*gF F7 d2) else 0 :=
          sum_comm
      _ = ∑ r ∈ S0,phiG F7 r*(∑ d ∈ S0.filter (fun d => r ∣ d),lam' d*gF F7 d)^2 := by
          refine sum_congr rfl fun r _ => ?_
          rw [sq,sum_mul,Finset.mul_sum]
          trans ∑ d1 ∈ S0.filter (fun d => r ∣ d),∑ d2 ∈ S0.filter (fun d => r ∣ d),
              phiG F7 r*(lam' d1*gF F7 d1)*(lam' d2*gF F7 d2)
          · rw [sum_filter (s := S0)]
            refine sum_congr rfl fun d1 _ => ?_
            by_cases h1r : r ∣ d1
            · simp [h1r,sum_filter (s := S0)]
            · simp [h1r]
          · refine sum_congr rfl fun d1 _ => ?_
            rw [Finset.mul_sum,Finset.mul_sum]
            refine sum_congr rfl fun d2 _ => by ring
  rw [hdiag]
  refine sum_congr rfl fun r hr => ?_
  have hr_sfLE := (mem_filter.mp hr).1
  have hr_prop := (mem_filter.mp hr_sfLE).2
  have hr_Icc := mem_Icc.mp (mem_filter.mp hr_sfLE).1
  have hr_nd := (mem_filter.mp hr).2
  have hinner : ∑ d ∈ S0.filter (fun d => r ∣ d),lam' d*gF F7 d =
      (zW F7 R r+zW F7 R (p*r))/phiG F7 r := by
    have hadd : ∑ d ∈ S0.filter (fun d => r ∣ d),lam' d*gF F7 d =
        (∑ d ∈ S0.filter (fun d => r ∣ d),lam F7 R d*gF F7 d) +
        (∑ d ∈ S0.filter (fun d => r ∣ d),lam F7 R (p*d)*gF F7 d) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun d _ => by dsimp [lam']; ring
    rw [hadd]
    have hcop_r : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hr_nd
    have hpr_om : 0< omegaD F7 (p*r) := by
      rw [omegaD_mul_of_coprime F7 hcop_r,omegaD_prime F7 hp]
      exact Nat.mul_pos hom_pos hr_prop.2
    have hsum_pr_all : ∑ m ∈ (sfLE F7 R).filter (fun m => p*r ∣ m),lam F7 R m*gF F7 m =
        yW F7 R (p*r) := by
      by_cases hprR : p*r≤ R
      · have hpr_mem : p*r ∈ sfLE F7 R :=
          mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hr_Icc.1,hprR⟩,
            (Nat.squarefree_mul hcop_r).mpr ⟨hp.squarefree,hr_prop.1⟩,hpr_om⟩
        exact lam_inversion F7 R (p*r) hpr_mem
      · have hempty : (sfLE F7 R).filter (fun m => p*r ∣ m)=∅ := by
          ext m
          simp only [mem_filter,notMem_empty,iff_false,not_and]
          intro hm hprm
          have hm_Icc := mem_Icc.mp (mem_filter.mp hm).1
          have := Nat.le_of_dvd (by omega) hprm
          omega
        rw [hempty,sum_empty]
        simp [yW,zW,hprR]
    have hsum1 : ∑ d ∈ S0.filter (fun d => r ∣ d),lam F7 R d*gF F7 d =
        yW F7 R r - yW F7 R (p*r) := by
      have hpart := (sum_filter_add_sum_filter_not ((sfLE F7 R).filter (fun d => r ∣ d))
        (fun d => ¬ p ∣ d) (fun d => lam F7 R d*gF F7 d)).symm
      rw [lam_inversion F7 R r hr_sfLE] at hpart
      have hf1 : ((sfLE F7 R).filter (fun d => r ∣ d)).filter (fun d => ¬ p ∣ d) =
          S0.filter (fun d => r ∣ d) := by
        ext d; simp only [S0,mem_filter]; tauto
      have hf2 : ((sfLE F7 R).filter (fun d => r ∣ d)).filter (fun d => ¬ ¬ p ∣ d) =
          (sfLE F7 R).filter (fun m => p*r ∣ m) := by
        ext d
        simp only [mem_filter,not_not]
        constructor
        · rintro ⟨⟨hd,hrd⟩,hpd⟩; exact ⟨hd,hcop_r.mul_dvd_of_dvd_of_dvd hpd hrd⟩
        · rintro ⟨hd,hprd⟩; exact ⟨⟨hd,(dvd_mul_left r p).trans hprd⟩,(dvd_mul_right p r).trans hprd⟩
      rw [hf1,hf2,hsum_pr_all] at hpart
      linarith
    have hsum2 : ∑ d ∈ S0.filter (fun d => r ∣ d),lam F7 R (p*d)*gF F7 d =
        (1/gF F7 p)*yW F7 R (p*r) := by
      rw [← hsum_pr_all,Finset.mul_sum]
      have hdrop : ∑ d ∈ S0.filter (fun d => r ∣ d),lam F7 R (p*d)*gF F7 d =
          ∑ d ∈ (S0.filter (fun d => r ∣ d)).filter (fun d => p*d≤ R),lam F7 R (p*d)*gF F7 d := by
        symm
        apply sum_subset (filter_subset _ _)
        intro d hd hnot
        rw [mem_filter] at hnot
        have hgt : ¬ p*d≤ R := fun hle => hnot ⟨hd,hle⟩
        simp [lam,hgt]
      rw [hdrop]
      apply sum_bij (fun d _ => p*d)
      · intro d hd
        obtain ⟨hdS0r,hpdR⟩ := mem_filter.mp hd
        obtain ⟨hdS0,hrd⟩ := mem_filter.mp hdS0r
        obtain ⟨hd_sfLE,hnd⟩ := mem_filter.mp hdS0
        have hd_prop := (mem_filter.mp hd_sfLE).2
        have hd_Icc := mem_Icc.mp (mem_filter.mp hd_sfLE).1
        have hcop_d : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
        have hpd_om : 0< omegaD F7 (p*d) := by
          rw [omegaD_mul_of_coprime F7 hcop_d,omegaD_prime F7 hp]
          exact Nat.mul_pos hom_pos hd_prop.2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
          ⟨Nat.mul_pos hp.pos hd_Icc.1,hpdR⟩,
          (Nat.squarefree_mul hcop_d).mpr ⟨hp.squarefree,hd_prop.1⟩,hpd_om⟩,
          mul_dvd_mul_left p hrd⟩
      · intro d1 _ d2 _ heq
        exact Nat.eq_of_mul_eq_mul_left hp.pos heq
      · intro m hm
        obtain ⟨hm_sfLE,hprm⟩ := mem_filter.mp hm
        have hm_prop := (mem_filter.mp hm_sfLE).2
        have hm_Icc := mem_Icc.mp (mem_filter.mp hm_sfLE).1
        have hpm : p ∣ m := (dvd_mul_right p r).trans hprm
        have hnd_mp : ¬ p ∣ m/p := by
          intro hpp
          exact hp.not_isUnit (hm_prop.1 p (by rw [← Nat.mul_div_cancel' hpm]; exact mul_dvd_mul_left p hpp))
        have hr_mp : r ∣ m/p := by
          obtain ⟨c,hc⟩ := hprm
          refine ⟨c,?_⟩
          rw [hc,mul_assoc,Nat.mul_div_cancel_left (r*c) hp.pos]
        have hmp_pos : 0< m/p := Nat.div_pos (Nat.le_of_dvd (by omega) hpm) hp.pos
        refine ⟨m/p,?_,Nat.mul_div_cancel' hpm⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hmp_pos,(Nat.div_le_self m p).trans hm_Icc.2⟩,
            hm_prop.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hpm),
            omegaD_pos_of_dvd F7 hm_prop.2 (Nat.div_dvd_of_dvd hpm) hm_prop.1.ne_zero⟩,
            hnd_mp⟩,hr_mp⟩,?_⟩
        rw [Nat.mul_div_cancel' hpm]; exact hm_Icc.2
      · intro d hd
        obtain ⟨hdS0r,_⟩ := mem_filter.mp hd
        obtain ⟨hdS0,_⟩ := mem_filter.mp hdS0r
        have hnd := (mem_filter.mp hdS0).2
        have hcop_d : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
        rw [gF_mul_coprime F7 hcop_d]
        have hgp : gF F7 p ≠ 0 := (gF_pos F7 hp.pos (by rw [omegaD_prime F7 hp]; exact hom_pos)).ne'
        field_simp
    rw [hsum1,hsum2]
    have hinv := inv_gF_prime_eq F7 hp hom_pos
    have hphi_mul : phiG F7 (p*r)=phiG F7 p*phiG F7 r := phiG_mul_coprime F7 hcop_r
    have hphip : phiG F7 p ≠ 0 := (phiG_pos F7 p).ne'
    have hphir : phiG F7 r ≠ 0 := (phiG_pos F7 r).ne'
    simp only [yW,hphi_mul]
    rw [hinv]
    field_simp
    ring
  rw [hinner]
  have hph : phiG F7 r ≠ 0 := (phiG_pos F7 r).ne'
  field_simp

lemma zW_sq_eq (F7 : Form7) {R r : ℕ} (hr : r ∈ sfLE F7 R) :
    (zW F7 R r)^2=(1 - log (r : ℝ)/log (R : ℝ))^2 := by
  have hr_prop := (mem_filter.mp hr).2
  have hr_Icc := mem_Icc.mp (mem_filter.mp hr).1
  simp only [zW,hr_prop.1,hr_prop.2,hr_Icc.1,hr_Icc.2,and_self,↓reduceIte]
  rw [mul_pow]
  have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ)^2=1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hr_prop.1]
    push_cast
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [hmu2,one_mul]

lemma zW_add_sq_eq (F7 : Form7) {R p r : ℕ} (hR : 2≤ R) (hp : p.Prime)
    (hom : 0< omegaP F7 p) (hr : r ∈ sfLE F7 R) (hnd : ¬ p ∣ r) :
    (zW F7 R r+zW F7 R (p*r))^2 =
      (min (log (p : ℝ)/log (R : ℝ))
        (1 - log (r : ℝ)/log (R : ℝ)))^2 := by
  have hr_prop := (mem_filter.mp hr).2
  have hr_Icc := mem_Icc.mp (mem_filter.mp hr).1
  have hlogR : 0< log (R : ℝ) := log_pos (by exact_mod_cast (show 1< R by omega))
  have hr_pos : (0 : ℝ)< r := by exact_mod_cast hr_Icc.1
  have hp_pos : (0 : ℝ)< p := by exact_mod_cast hp.pos
  have hcop : Nat.Coprime p r := hp.coprime_iff_not_dvd.mpr hnd
  have hpr_om : 0< omegaD F7 (p*r) := by
    rw [omegaD_mul_of_coprime F7 hcop,omegaD_prime F7 hp]
    exact Nat.mul_pos hom hr_prop.2
  have hmu2 : ((ArithmeticFunction.moebius r : ℤ) : ℝ)^2=1 := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hr_prop.1]
    push_cast
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
  by_cases hprR : p*r≤ R
  · have hpr_sf : Squarefree (p*r) := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree,hr_prop.1⟩
    have hpr_pos : 1≤ p*r := Nat.mul_pos hp.pos hr_Icc.1
    have hmu_pr : (ArithmeticFunction.moebius (p*r) : ℤ)=-(ArithmeticFunction.moebius r : ℤ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp]
      ring
    have hlog_mul : log ((p*r : ℕ) : ℝ)=log (p : ℝ)+log (r : ℝ) := by
      rw [Nat.cast_mul,log_mul hp_pos.ne' hr_pos.ne']
    have hle : log (p : ℝ)/log (R : ℝ)≤ 1 - log (r : ℝ)/log (R : ℝ) := by
      have hlog_le : log (p : ℝ)+log (r : ℝ)≤ log (R : ℝ) := by
        rw [← hlog_mul]
        exact log_le_log (by positivity) (by exact_mod_cast hprR)
      rw [le_sub_iff_add_le,← add_div,div_le_one hlogR]
      exact hlog_le
    rw [min_eq_left hle]
    simp only [zW,hr_prop.1,hr_prop.2,hr_Icc.1,hr_Icc.2,hpr_sf,hpr_om,hprR,hpr_pos,
      and_self,↓reduceIte,hmu_pr,Int.cast_neg,hlog_mul]
    have hsimp : ((ArithmeticFunction.moebius r : ℤ) : ℝ)*(1 - log (r : ℝ)/log (R : ℝ)) +
        -((ArithmeticFunction.moebius r : ℤ) : ℝ) *
          (1 - (log (p : ℝ)+log (r : ℝ))/log (R : ℝ)) =
        ((ArithmeticFunction.moebius r : ℤ) : ℝ)*(log (p : ℝ)/log (R : ℝ)) := by
      ring
    rw [hsimp,mul_pow,hmu2,one_mul]
  · have hlt : 1 - log (r : ℝ)/log (R : ℝ)< log (p : ℝ)/log (R : ℝ) := by
      have hRlt : (R : ℝ)< (p : ℝ)*(r : ℝ) := by exact_mod_cast (show R< p*r by omega)
      have hlog_lt : log (R : ℝ)< log (p : ℝ)+log (r : ℝ) := by
        rw [← log_mul hp_pos.ne' hr_pos.ne']
        exact log_lt_log (by exact_mod_cast (show 0< R by omega)) hRlt
      rw [sub_lt_iff_lt_add,← add_div,one_lt_div hlogR]
      exact hlog_lt
    rw [min_eq_right hlt.le]
    simp only [zW,hr_prop.1,hr_prop.2,hr_Icc.1,hr_Icc.2,hprR,and_self,and_false,false_and,
      ↓reduceIte,add_zero]
    rw [mul_pow,hmu2,one_mul]

def Hsum (F7 : Form7) (u : ℕ) : ℝ :=
  ∑ r ∈ sfLE F7 u,(1 : ℝ)/phiG F7 r

lemma Hsum_nonneg (F7 : Form7) (u : ℕ) : 0≤ Hsum F7 u :=
  sum_nonneg fun r _ => div_nonneg zero_le_one (phiG_pos F7 r).le

lemma inv_gF_mul_phiG_le_Hsum (F7 : Form7) {R d : ℕ} (hd : d ∈ sfLE F7 R) :
    1/(gF F7 d*phiG F7 d)≤ Hsum F7 R := by
  have hd_prop := (mem_filter.mp hd).2
  have hd_Icc := mem_Icc.mp (mem_filter.mp hd).1
  have heq : 1/(gF F7 d*phiG F7 d)=∑ e ∈ d.divisors,(1 : ℝ)/phiG F7 e := by
    have h1 := inv_gF_eq_sum_phiG F7 hd_prop.1 hd_prop.2
    have hphid : phiG F7 d ≠ 0 := (phiG_pos F7 d).ne'
    calc 1/(gF F7 d*phiG F7 d)=(1/gF F7 d)/phiG F7 d := by ring
      _ = (∑ r ∈ d.divisors,phiG F7 r)/phiG F7 d := by rw [h1]
      _ = ∑ r ∈ d.divisors,phiG F7 r/phiG F7 d := sum_div _ _ _
      _ = ∑ e ∈ d.divisors,(1 : ℝ)/phiG F7 e := by
          apply sum_bij (fun r _ => d/r)
          · intro r hr
            rw [Nat.mem_divisors] at hr ⊢
            exact ⟨Nat.div_dvd_of_dvd hr.1,hr.2⟩
          · intro r1 hr1 r2 hr2 heq
            have h1d := Nat.dvd_of_mem_divisors hr1
            have h2d := Nat.dvd_of_mem_divisors hr2
            have hd_pos : 0< d := by omega
            have hq1 := Nat.mul_div_cancel' h1d
            have hq2 := Nat.mul_div_cancel' h2d
            have hpos : 0< d/r1 := Nat.div_pos (Nat.le_of_dvd hd_pos h1d)
              (Nat.pos_of_dvd_of_pos h1d hd_pos)
            rw [heq] at hq1
            exact Nat.eq_of_mul_eq_mul_right (heq ▸ hpos) (hq1.trans hq2.symm)
          · intro e he
            rw [Nat.mem_divisors] at he
            exact ⟨d/e,Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd he.1,he.2⟩,
              Nat.div_div_self he.1 he.2⟩
          · intro r hr
            have hrd := Nat.dvd_of_mem_divisors hr
            have hcop : Nat.Coprime r (d/r) := by
              apply Nat.coprime_of_dvd
              intro p hp hpr hpdr
              exact hp.not_isUnit (hd_prop.1 p (by rw [← Nat.mul_div_cancel' hrd]; exact mul_dvd_mul hpr hpdr))
            have hmul : phiG F7 d=phiG F7 r*phiG F7 (d/r) := by
              conv_lhs => rw [← Nat.mul_div_cancel' hrd]
              exact phiG_mul_coprime F7 hcop
            rw [hmul]
            have hpr : phiG F7 r ≠ 0 := (phiG_pos F7 r).ne'
            have hpdr : phiG F7 (d/r) ≠ 0 := (phiG_pos F7 (d/r)).ne'
            field_simp
  rw [heq]
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    rw [Nat.mem_divisors] at he
    exact mem_filter.mpr ⟨mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos he.1 (by omega),(Nat.le_of_dvd (by omega) he.1).trans hd_Icc.2⟩,
      hd_prop.1.squarefree_of_dvd he.1,
      omegaD_pos_of_dvd F7 hd_prop.2 he.1 hd_prop.1.ne_zero⟩
  · intro r _ _
    exact div_nonneg zero_le_one (phiG_pos F7 r).le

lemma abs_lam_le_inv_gF_phiG_mul_Hsum (F7 : Form7) {R d : ℕ} (hR : 2≤ R)
    (hd : d ∈ sfLE F7 R) :
    |lam F7 R d| ≤ (1/(gF F7 d*phiG F7 d))*Hsum F7 R := by
  have hd_prop := (mem_filter.mp hd).2
  have hd_Icc := mem_Icc.mp (mem_filter.mp hd).1
  have hlogR : 0< log (R : ℝ) := log_pos (by exact_mod_cast (show 1< R by omega))
  simp only [lam,hd_prop.1,hd_prop.2,hd_Icc.1,hd_Icc.2,and_self,↓reduceIte]
  rw [abs_mul,abs_of_pos (div_pos one_pos (gF_pos F7 (by omega) hd_prop.2))]
  have hsum_le : |∑ r ∈ (sfLE F7 R).filter (fun r => d ∣ r),
      ((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)*yW F7 R r| ≤
      (1/phiG F7 d)*Hsum F7 R := by
    calc |∑ r ∈ (sfLE F7 R).filter (fun r => d ∣ r),
          ((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)*yW F7 R r|
        ≤ ∑ r ∈ (sfLE F7 R).filter (fun r => d ∣ r),
          |((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)*yW F7 R r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ (sfLE F7 R).filter (fun r => d ∣ r),(1 : ℝ)/phiG F7 r := by
          apply sum_le_sum
          intro r hr
          have hr_mem := (mem_filter.mp hr).1
          have hr_prop := (mem_filter.mp hr_mem).2
          have hr_Icc := mem_Icc.mp (mem_filter.mp hr_mem).1
          rw [abs_mul,yW,abs_div,abs_of_pos (phiG_pos F7 r)]
          have hmu_le1 : |((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)| ≤ 1 := by
            have hsf_rd : Squarefree (r/d) := hr_prop.1.squarefree_of_dvd
              (Nat.div_dvd_of_dvd (mem_filter.mp hr).2)
            rw [ArithmeticFunction.moebius_apply_of_squarefree hsf_rd]
            push_cast
            rw [abs_pow,abs_neg,abs_one,one_pow]
          have hz_le1 : |zW F7 R r| ≤ 1 := by
            simp only [zW,hr_prop.1,hr_prop.2,hr_Icc.1,hr_Icc.2,and_self,↓reduceIte]
            rw [abs_mul]
            have hm1 : |((ArithmeticFunction.moebius r : ℤ) : ℝ)| = 1 := by
              rw [ArithmeticFunction.moebius_apply_of_squarefree hr_prop.1]
              push_cast
              rw [abs_pow,abs_neg,abs_one,one_pow]
            rw [hm1,one_mul]
            have hlog_nn : 0≤ log (r : ℝ) := log_nonneg (by exact_mod_cast hr_Icc.1)
            have hlog_le : log (r : ℝ)≤ log (R : ℝ) :=
              log_le_log (by exact_mod_cast hr_Icc.1) (by exact_mod_cast hr_Icc.2)
            have hdiv_nn : 0≤ log (r : ℝ)/log (R : ℝ) := div_nonneg hlog_nn hlogR.le
            have hdiv_le : log (r : ℝ)/log (R : ℝ)≤ 1 := (div_le_one hlogR).mpr hlog_le
            rw [abs_of_nonneg (by linarith)]
            linarith
          have hmul_le : |((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)| * |zW F7 R r| ≤ 1 := by
            nlinarith [abs_nonneg ((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ),abs_nonneg (zW F7 R r)]
          calc |((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)| * (|zW F7 R r| / phiG F7 r)
              = (|((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)| * |zW F7 R r|)/phiG F7 r := by ring
            _ ≤ 1/phiG F7 r := div_le_div_of_nonneg_right hmul_le (phiG_pos F7 r).le
      _ ≤ (1/phiG F7 d)*Hsum F7 R := by
          unfold Hsum
          rw [Finset.mul_sum]
          have himg : ∑ r ∈ (sfLE F7 R).filter (fun r => d ∣ r),(1 : ℝ)/phiG F7 r =
              ∑ m ∈ (sfLE F7 R).filter (fun m => Nat.Coprime d m ∧ d*m≤ R),
                (1/phiG F7 d)*(1/phiG F7 m) := by
            apply sum_bij (fun r _ => r/d)
            · intro r hr
              obtain ⟨hr_mem,hdr⟩ := mem_filter.mp hr
              have hr_prop := (mem_filter.mp hr_mem).2
              have hr_Icc := mem_Icc.mp (mem_filter.mp hr_mem).1
              have hcop : Nat.Coprime d (r/d) := by
                apply Nat.coprime_of_dvd
                intro p hp hpd hprd
                exact hp.not_isUnit (hr_prop.1 p (by rw [← Nat.mul_div_cancel' hdr]; exact mul_dvd_mul hpd hprd))
              have hpos : 0< r/d := Nat.div_pos (Nat.le_of_dvd (by omega) hdr) (by omega)
              refine mem_filter.mpr ⟨mem_filter.mpr
                ⟨mem_Icc.mpr ⟨hpos,(Nat.div_le_self r d).trans hr_Icc.2⟩,
                  hr_prop.1.squarefree_of_dvd (Nat.div_dvd_of_dvd hdr),
                  omegaD_pos_of_dvd F7 hr_prop.2 (Nat.div_dvd_of_dvd hdr) hr_prop.1.ne_zero⟩,
                hcop,?_⟩
              rw [Nat.mul_div_cancel' hdr]; exact hr_Icc.2
            · intro r1 hr1 r2 hr2 heq
              rw [← Nat.mul_div_cancel' (mem_filter.mp hr1).2,
                ← Nat.mul_div_cancel' (mem_filter.mp hr2).2,heq]
            · intro m hm
              obtain ⟨hm_mem,hcop,hdmR⟩ := mem_filter.mp hm
              have hm_prop := (mem_filter.mp hm_mem).2
              have hm_Icc := mem_Icc.mp (mem_filter.mp hm_mem).1
              have hdm_om : 0< omegaD F7 (d*m) := by
                rw [omegaD_mul_of_coprime F7 hcop]
                exact Nat.mul_pos hd_prop.2 hm_prop.2
              refine ⟨d*m,mem_filter.mpr ⟨mem_filter.mpr
                ⟨mem_Icc.mpr ⟨Nat.mul_pos (by omega) hm_Icc.1,hdmR⟩,
                  (Nat.squarefree_mul hcop).mpr ⟨hd_prop.1,hm_prop.1⟩,hdm_om⟩,
                dvd_mul_right d m⟩,Nat.mul_div_cancel_left m (by omega)⟩
            · intro r hr
              obtain ⟨hr_mem,hdr⟩ := mem_filter.mp hr
              have hr_sf := (mem_filter.mp hr_mem).2.1
              have hcop : Nat.Coprime d (r/d) := by
                apply Nat.coprime_of_dvd
                intro p hp hpd hprd
                exact hp.not_isUnit (hr_sf p (by rw [← Nat.mul_div_cancel' hdr]; exact mul_dvd_mul hpd hprd))
              have hmul : phiG F7 r=phiG F7 d*phiG F7 (r/d) := by
                conv_lhs => rw [← Nat.mul_div_cancel' hdr]
                exact phiG_mul_coprime F7 hcop
              rw [hmul]; ring
          rw [himg]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun m _ _ => mul_nonneg (div_nonneg zero_le_one (phiG_pos F7 d).le)
              (div_nonneg zero_le_one (phiG_pos F7 m).le)
  calc (1/gF F7 d) * |∑ r ∈ (sfLE F7 R).filter (fun r => d ∣ r),
          ((ArithmeticFunction.moebius (r/d) : ℤ) : ℝ)*yW F7 R r|
      ≤ (1/gF F7 d)*((1/phiG F7 d)*Hsum F7 R) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one (gF_pos F7 (by omega) hd_prop.2).le)
    _ = (1/(gF F7 d*phiG F7 d))*Hsum F7 R := by ring

lemma abs_lam_le_Hsum_sq (F7 : Form7) {R d : ℕ} (hR : 2≤ R) :
    |lam F7 R d| ≤ (Hsum F7 R)^2 := by
  by_cases hd : d ∈ sfLE F7 R
  · calc |lam F7 R d| ≤ (1/(gF F7 d*phiG F7 d))*Hsum F7 R :=
          abs_lam_le_inv_gF_phiG_mul_Hsum F7 hR hd
      _ ≤ Hsum F7 R*Hsum F7 R :=
          mul_le_mul_of_nonneg_right (inv_gF_mul_phiG_le_Hsum F7 hd) (Hsum_nonneg F7 R)
      _ = (Hsum F7 R)^2 := (sq _).symm
  · have hnot : ¬ (Squarefree d ∧ 0< omegaD F7 d ∧ d≤ R ∧ 1≤ d) := by
      rintro ⟨h1,h2,h3,h4⟩
      exact hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨h4,h3⟩,h1,h2⟩)
    simp only [lam,hnot,↓reduceIte,abs_zero]
    exact sq_nonneg _

lemma inv_gF_mul_phiG_le_two (F7 : Form7) {R B d : ℕ} (hB : 6000≤ B)
    (hd : d ∈ sfLE F7 R) (hrough : ∀ p ∈ d.primeFactors,B< p)
    (hcard : d.primeFactors.card≤ 27) :
    1/(gF F7 d*phiG F7 d)≤ 2 := by
  have hd_prop := (mem_filter.mp hd).2
  have hd_prod : (d : ℝ)=∏ p ∈ d.primeFactors,(p : ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hd_prop.1]
  have hprod_eq : gF F7 d*phiG F7 d =
      ∏ p ∈ d.primeFactors,(1 - (omegaP F7 p : ℝ)/(p : ℝ)) := by
    unfold gF omegaD phiG
    rw [hd_prod,Nat.cast_prod,← prod_div_distrib,← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hom : 0< omegaP F7 p := (omegaD_pos_iff F7 d).mp hd_prop.2 p hp
    have hom0 : (omegaP F7 p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hom).ne'
    have hp0 : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hprime.pos).ne'
    simp only [hom.ne',↓reduceIte]
    field_simp
  have hge_half : (1/2 : ℝ)≤ gF F7 d*phiG F7 d := by
    rw [hprod_eq]
    have hfactor : ∀ p ∈ d.primeFactors,(99/100 : ℝ)≤ 1 - (omegaP F7 p : ℝ)/(p : ℝ) := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hp6000 : (6000 : ℝ)< (p : ℝ) := by exact_mod_cast lt_of_le_of_lt hB (hrough p hp)
      have hom7 : (omegaP F7 p : ℝ)≤ 7 := by exact_mod_cast omegaP_le_seven F7 hprime
      have hdiv : (omegaP F7 p : ℝ)/(p : ℝ)≤ 1/100 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      linarith
    have h1 : (99/100 : ℝ)^d.primeFactors.card ≤
        ∏ p ∈ d.primeFactors,(1 - (omegaP F7 p : ℝ)/(p : ℝ)) := by
      rw [← prod_const]
      exact prod_le_prod (fun _ _ => by norm_num) hfactor
    have h2 : (99/100 : ℝ)^27≤ (99/100 : ℝ)^d.primeFactors.card :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
    have h3 : (1/2 : ℝ)≤ (99/100 : ℝ)^27 := by norm_num
    linarith
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma abs_lam_le_two_Hsum (F7 : Form7) {R B d : ℕ} (hR : 2≤ R) (hB : 6000≤ B)
    (hd : d ∈ sfLE F7 R) (hrough : ∀ p ∈ d.primeFactors,B< p)
    (hcard : d.primeFactors.card≤ 27) :
    |lam F7 R d| ≤ 2*Hsum F7 R :=
  (abs_lam_le_inv_gF_phiG_mul_Hsum F7 hR hd).trans
    (mul_le_mul_of_nonneg_right (inv_gF_mul_phiG_le_two F7 hB hd hrough hcard) (Hsum_nonneg F7 R))

lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0≤ x) (n : ℕ) :
    x^n/(n.factorial : ℝ)≤ exp x := by
  have h1 : x^n/(n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n+1),x^i/(i.factorial : ℝ) :=
    single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
      (mem_range.mpr (Nat.lt_succ_self n))
  exact h1.trans (Real.sum_le_exp_of_nonneg hx (n+1))

lemma log_factorial_ge {n : ℕ} (hn : 1≤ n) :
    (n : ℝ)*log n - n≤ log (n.factorial : ℝ) := by
  have hn_pos : (0 : ℝ)< n := by positivity
  have hfac_pos : (0 : ℝ)< n.factorial := by positivity
  have hbound : (n : ℝ)^n/(n.factorial : ℝ)≤ exp n :=
    pow_div_factorial_le_exp hn_pos.le n
  have h1 : (n : ℝ)^n≤ exp n*(n.factorial : ℝ) := (div_le_iff₀ hfac_pos).mp hbound
  have hlog : log ((n : ℝ)^n)≤ log (exp n*(n.factorial : ℝ)) :=
    log_le_log (pow_pos hn_pos n) h1
  rw [log_pow,log_mul (exp_pos _).ne' hfac_pos.ne',log_exp] at hlog
  linarith

lemma log_factorial_le (n : ℕ) :
    log (n.factorial : ℝ)≤ (n : ℝ)*log n := by
  have hfac_le : n.factorial≤ n^n := Nat.factorial_le_pow n
  have hfac_pos : (0 : ℝ)< n.factorial := by positivity
  have hlog : log (n.factorial : ℝ)≤ log ((n : ℝ)^n) :=
    log_le_log hfac_pos (by exact_mod_cast hfac_le)
  rwa [log_pow] at hlog

lemma log_factorial_eq_sum_primesLE (n : ℕ) :
    log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n,(n.factorial.factorization p : ℝ)*log p := by
  have hne : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hprod : n.factorial=∏ p ∈ n.factorial.primeFactors,p^(n.factorial.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hne).symm
  have hsub : n.factorial.primeFactors ⊆ Nat.primesLE n := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨hp.1.dvd_factorial.mp hp.2.1,hp.1⟩
  have hprod2 : n.factorial=∏ p ∈ Nat.primesLE n,p^(n.factorial.factorization p) := by
    conv_lhs => rw [hprod]
    apply prod_subset hsub
    intro p _ hp
    have hzero : n.factorial.factorization p=0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    rw [hzero,pow_zero]
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ Nat.primesLE n,((p : ℝ)^(n.factorial.factorization p)) := by
    conv_lhs => rw [hprod2]
    push_cast
    rfl
  rw [hcast,log_prod]
  · refine sum_congr rfl fun p _ => by rw [log_pow]
  · intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.mem_primesLE.mp hp).2.ne_zero)

lemma log_le_two_sqrt {x : ℝ} (hx : 0< x) : log x≤ 2*sqrt x := by
  have hs : 0< sqrt x := sqrt_pos.mpr hx
  have h1 : log (sqrt x)≤ sqrt x - 1 := log_le_sub_one_of_pos hs
  have h2 : log x=2*log (sqrt x) := by rw [log_sqrt hx.le]; ring
  linarith

lemma sum_log_div_p_mul_pred_le :
    ∃ C : ℝ,0≤ C ∧ ∀ n : ℕ,
      ∑ p ∈ Nat.primesLE n,log p/((p : ℝ)*((p : ℝ) - 1))≤ C := by
  have hsum : Summable (fun m : ℕ => (4 : ℝ)*(1/(m : ℝ)^((3 : ℝ)/2))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num)).mul_left 4
  refine ⟨∑' m : ℕ,(4 : ℝ)*(1/(m : ℝ)^((3 : ℝ)/2)),
    tsum_nonneg fun m => by positivity,fun n => ?_⟩
  have hle : ∑ p ∈ Nat.primesLE n,log p/((p : ℝ)*((p : ℝ) - 1)) ≤
      ∑ p ∈ Nat.primesLE n,(4 : ℝ)*(1/(p : ℝ)^((3 : ℝ)/2)) := by
    apply sum_le_sum
    intro p hp
    have hp2 : 2≤ p := (Nat.mem_primesLE.mp hp).2.two_le
    have hp_pos : (0 : ℝ)< p := by positivity
    have hp2r : (2 : ℝ)≤ p := by exact_mod_cast hp2
    have hpred : (p : ℝ)/2≤ (p : ℝ) - 1 := by linarith
    have hlog : log p≤ 2*sqrt p := log_le_two_sqrt hp_pos
    have hrpow : (p : ℝ)^((3 : ℝ)/2)=(p : ℝ)*sqrt p := by
      rw [sqrt_eq_rpow]
      conv_lhs => rw [show (3 : ℝ)/2=1+1/2 by norm_num,rpow_add hp_pos,rpow_one]
    calc log p/((p : ℝ)*((p : ℝ) - 1))
        ≤ (2*sqrt p)/((p : ℝ)*((p : ℝ)/2)) := by gcongr
      _ = 4/((p : ℝ)*sqrt p) := by
          have hsq : sqrt p*sqrt p=p := mul_self_sqrt hp_pos.le
          have hs_ne : sqrt p ≠ 0 := (sqrt_pos.mpr hp_pos).ne'
          field_simp; nlinarith [hsq]
      _ = 4*(1/(p : ℝ)^((3 : ℝ)/2)) := by rw [hrpow]; ring
  exact hle.trans (hsum.sum_le_tsum (Nat.primesLE n) (fun m _ => by positivity))

lemma mertens_first :
    ∃ C : ℝ,0< C ∧ ∀ n : ℕ,1≤ n →
      |∑ p ∈ Nat.primesLE n,log p/(p : ℝ) - log n| ≤ C := by
  obtain ⟨C2,hC2_nn,hC2⟩ := sum_log_div_p_mul_pred_le
  refine ⟨max (1+C2) (log 4),lt_of_lt_of_le (by linarith) (le_max_left _ _),fun n hn => ?_⟩
  have hn_pos : (0 : ℝ)< n := by positivity
  rw [abs_le]
  constructor
  · have h1 := log_factorial_ge hn
    rw [log_factorial_eq_sum_primesLE] at h1
    have h2 : ∑ p ∈ Nat.primesLE n,(n.factorial.factorization p : ℝ)*log p ≤
        (n : ℝ)*(∑ p ∈ Nat.primesLE n,log p/(p : ℝ)) +
        (n : ℝ)*(∑ p ∈ Nat.primesLE n,log p/((p : ℝ)*((p : ℝ) - 1))) := by
      rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have hp_prime := (Nat.mem_primesLE.mp hp).2
      have hp2 : (2 : ℝ)≤ p := by exact_mod_cast hp_prime.two_le
      have hp1_pos : (0 : ℝ)< (p : ℝ) - 1 := by linarith
      have hlog_nn : 0≤ log p := log_nonneg (by linarith)
      have hvp_nat : (p - 1)*n.factorial.factorization p≤ n := by
        rw [Nat.sub_one_mul_factorization_factorial hp_prime]; exact Nat.sub_le n _
      have hvp : (n.factorial.factorization p : ℝ)≤ (n : ℝ)/((p : ℝ) - 1) := by
        rw [le_div_iff₀ hp1_pos]
        have hcast : ((p - 1 : ℕ) : ℝ)*(n.factorial.factorization p : ℝ)≤ (n : ℝ) := by
          exact_mod_cast hvp_nat
        rw [Nat.cast_sub hp_prime.one_le,Nat.cast_one] at hcast
        linarith
      have hfrac : (n : ℝ)/((p : ℝ) - 1)*log p =
          (n : ℝ)*(log p/(p : ℝ)) +
          (n : ℝ)*(log p/((p : ℝ)*((p : ℝ) - 1))) := by field_simp; ring
      calc (n.factorial.factorization p : ℝ)*log p
          ≤ (n : ℝ)/((p : ℝ) - 1)*log p := by gcongr
        _ = _ := hfrac
    have h4 := hC2 n
    have hmax : 1+C2≤ max (1+C2) (log 4) := le_max_left _ _
    nlinarith
  · have h1 := log_factorial_le n
    rw [log_factorial_eq_sum_primesLE] at h1
    have htheta : ∑ p ∈ Nat.primesLE n,log p≤ log 4*n := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
    have h2 : (n : ℝ)*(∑ p ∈ Nat.primesLE n,log p/(p : ℝ)) ≤
        (∑ p ∈ Nat.primesLE n,(n.factorial.factorization p : ℝ)*log p) +
        (∑ p ∈ Nat.primesLE n,log p) := by
      rw [Finset.mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have hp_le := (Nat.mem_primesLE.mp hp).1
      have hp_prime := (Nat.mem_primesLE.mp hp).2
      have hp_pos : (0 : ℝ)< p := by exact_mod_cast hp_prime.pos
      have hlog_nn : 0≤ log p := log_nonneg (by exact_mod_cast hp_prime.one_le)
      have hdiv_le : n/p≤ n.factorial.factorization p := by
        rw [Nat.factorization_factorial hp_prime (Nat.lt_succ_self (Nat.log p n))]
        have h1log : 1≤ Nat.log p n := Nat.le_log_of_pow_le hp_prime.one_lt (by simpa using hp_le)
        have hmem : 1 ∈ Ico 1 (Nat.log p n+1) :=
          mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le h1log⟩
        simpa using single_le_sum (f := fun i => n/p^i) (fun _ _ => Nat.zero_le _) hmem
      have hfloor : (n : ℝ)/(p : ℝ)≤ (n/p : ℕ)+1 := by
        rw [div_le_iff₀ hp_pos]
        have hmod : n< (n/p+1)*p := by
          have := Nat.div_add_mod n p
          have := Nat.mod_lt n hp_prime.pos
          nlinarith
        have hcast : (n : ℝ)< ((n/p+1 : ℕ) : ℝ)*(p : ℝ) := by exact_mod_cast hmod
        push_cast at hcast; linarith
      have hbound : (n : ℝ)/(p : ℝ)≤ (n.factorial.factorization p : ℝ)+1 :=
        hfloor.trans (by gcongr)
      calc (n : ℝ)*(log p/(p : ℝ))
          = ((n : ℝ)/(p : ℝ))*log p := by ring
        _ ≤ ((n.factorial.factorization p : ℝ)+1)*log p := by gcongr
        _ = (n.factorial.factorization p : ℝ)*log p+log p := by ring
    have hmax : log 4≤ max (1+C2) (log 4) := le_max_right _ _
    nlinarith

lemma sum_Ico_sub_succ (f : ℕ → ℝ) (a b : ℕ) (hab : a≤ b) :
    ∑ n ∈ Ico a b,(f n - f (n+1))=f a - f b := by
  induction b with
  | zero =>
    have ha0 : a=0 := Nat.eq_zero_of_le_zero hab
    subst ha0; simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hle : a≤ b := Nat.lt_succ_iff.mp hlt
      have hIco : Ico a (b+1)=insert b (Ico a b) := by
        ext x; simp only [mem_Ico,mem_insert]; omega
      rw [hIco,sum_insert (by simp),ih hle]; ring

lemma abel_summation_Ioc (f g : ℕ → ℝ) (a b : ℕ) (hab : a< b) :
    ∑ n ∈ Ioc a b,(f n - f (n - 1))*g n =
      f b*g b - f a*g (a+1) +
      ∑ n ∈ Ico (a+1) b,f n*(g n - g (n+1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
    · have hIoc : Ioc a (a+1)={a+1} := by
        ext x; simp only [mem_Ioc,mem_singleton]; omega
      rw [hIoc,sum_singleton,add_tsub_cancel_right,Ico_self,sum_empty,
        add_zero]; ring
    · rw [sum_Ioc_succ_top hlt.le,ih hlt]
      have hIco : Ico (a+1) (b+1)=insert b (Ico (a+1) b) := by
        ext x; simp only [mem_Ico,mem_insert]; omega
      rw [hIco,sum_insert (by simp)]
      simp only [add_tsub_cancel_right]; ring

def Msum (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n,log p/(p : ℝ)

lemma Msum_diff {n : ℕ} (hn : 1≤ n) :
    Msum n - Msum (n - 1)=if n.Prime then log n/(n : ℝ) else 0 := by
  dsimp only [Msum]
  have hsucc : Nat.primesLE n =
      if n.Prime then insert n (Nat.primesLE (n - 1)) else Nat.primesLE (n - 1) := by
    ext p
    split_ifs with hp
    · simp only [Nat.mem_primesLE,mem_insert]
      constructor
      · rintro ⟨hle,hpp⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega,hpp⟩
      · rintro (rfl | ⟨hle,hpp⟩)
        · exact ⟨le_rfl,hp⟩
        · exact ⟨by omega,hpp⟩
    · simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hle,hpp⟩
        have hne : p ≠ n := fun h => hp (h ▸ hpp)
        exact ⟨by omega,hpp⟩
      · rintro ⟨hle,hpp⟩
        exact ⟨by omega,hpp⟩
  rw [hsucc]
  split_ifs with hp
  · have hnot : n ∉ Nat.primesLE (n - 1) := by
      simp only [Nat.mem_primesLE,not_and]; intro h; omega
    rw [sum_insert hnot,add_sub_cancel_right]
  · rw [sub_self]

lemma sum_primes_sdiff_eq_Ioc (a b : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,f p =
      ∑ n ∈ Ioc a b,if n.Prime then f n else 0 := by
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_sdiff,Nat.mem_primesLE,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨⟨hpb,hpp⟩,hna⟩
    exact ⟨⟨by by_contra hle; exact hna ⟨by omega,hpp⟩,hpb⟩,hpp⟩
  · rintro ⟨⟨hpa,hpb⟩,hpp⟩
    exact ⟨⟨hpb,hpp⟩,fun h => by omega⟩

lemma sum_log_sq_div_p_le :
    ∃ C : ℝ,0< C ∧ ∀ n : ℕ,2≤ n →
      ∑ p ∈ Nat.primesLE n,(log p)^2/(p : ℝ) ≤
        (1/2)*(log n)^2+C*(log n+1) := by
  obtain ⟨C1,hC1_pos,hC1⟩ := mertens_first
  refine ⟨2*C1+(log 2)^2+1,by positivity,fun n hn => ?_⟩
  have hM : ∀ k : ℕ,1≤ k → |Msum k - log k| ≤ C1 := fun k hk => hC1 k hk
  have h1 : ∑ p ∈ Nat.primesLE n,(log p)^2/(p : ℝ) =
      ∑ k ∈ Ioc 1 n,(Msum k - Msum (k - 1))*log k := by
    have hsdiff : Nat.primesLE n=Nat.primesLE n \ Nat.primesLE 1 := by
      ext p; simp only [Finset.mem_sdiff,Nat.mem_primesLE,not_and]
      exact ⟨fun h => ⟨h,fun h1 _ => absurd (h.2.two_le) (by omega)⟩,fun h => h.1⟩
    rw [hsdiff,sum_primes_sdiff_eq_Ioc]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1≤ k := by have := (mem_Ioc.mp hk).1; omega
    rw [Msum_diff hk1]
    split_ifs <;> ring
  rw [h1,abel_summation_Ioc Msum (fun k => log k) 1 n (by omega)]
  have hM1 : Msum 1=0 := by
    have : Nat.primesLE 1=∅ := by
      ext p; simp only [Nat.mem_primesLE,notMem_empty,iff_false,not_and]
      intro h1 hp; exact absurd hp.two_le (by omega)
    simp [Msum,this]
  rw [hM1,zero_mul,sub_zero]
  have hMn : Msum n≤ log n+C1 := by have := (abs_le.mp (hM n (by omega))).2; linarith
  have hlogn_nn : 0≤ log n := log_nonneg (by exact_mod_cast (show 1≤ n by omega))
  have hterm : ∀ k ∈ Ico 2 n,
      Msum k*(log k - log ((k+1 : ℕ) : ℝ)) ≤
      (1/2)*((log k)^2 - (log ((k+1 : ℕ) : ℝ))^2) +
      (1/2)*(1/((k : ℝ) - 1) - 1/(k : ℝ)) +
      C1*(log ((k+1 : ℕ) : ℝ) - log k) := by
    intro k hk
    have hk2 : 2≤ k := (mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ)< k := by positivity
    have hk1_pos : (0 : ℝ)< (k : ℝ) - 1 := by
      have : (2 : ℝ)≤ k := by exact_mod_cast hk2
      linarith
    have hlk_le : log k≤ log ((k+1 : ℕ) : ℝ) :=
      log_le_log hk_pos (by exact_mod_cast (Nat.le_succ k))
    have hdiff_nn : 0≤ log ((k+1 : ℕ) : ℝ) - log k := sub_nonneg.mpr hlk_le
    have hdiff_le : log ((k+1 : ℕ) : ℝ) - log k≤ 1/(k : ℝ) := by
      have h := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ)< (k+1 : ℕ)) hk_pos)
      rw [log_div (by positivity) hk_pos.ne'] at h
      have hsub : ((k+1 : ℕ) : ℝ)/(k : ℝ) - 1=1/(k : ℝ) := by push_cast; field_simp; ring
      linarith
    have hsq_le : (log ((k+1 : ℕ) : ℝ) - log k)^2 ≤
        1/((k : ℝ) - 1) - 1/(k : ℝ) := by
      have h1 : (log ((k+1 : ℕ) : ℝ) - log k)^2≤ (1/(k : ℝ))^2 :=
        pow_le_pow_left₀ hdiff_nn hdiff_le 2
      have h2 : (1/(k : ℝ))^2≤ 1/((k : ℝ) - 1) - 1/(k : ℝ) := by
        have heq : 1/((k : ℝ) - 1) - 1/(k : ℝ)=1/((k : ℝ)*((k : ℝ) - 1)) := by
          field_simp; ring
        rw [heq,one_div_pow]
        apply one_div_le_one_div_of_le (mul_pos hk_pos hk1_pos)
        nlinarith
      exact h1.trans h2
    have hMk_ge : log k - C1≤ Msum k := by
      have := (abs_le.mp (hM k (by omega))).1; linarith
    have h1 : Msum k*(log k - log ((k+1 : ℕ) : ℝ)) ≤
        (log k - C1)*(log k - log ((k+1 : ℕ) : ℝ)) := by
      nlinarith
    have h2 : (log k)*(log k - log ((k+1 : ℕ) : ℝ)) =
        (1/2)*((log k)^2 - (log ((k+1 : ℕ) : ℝ))^2) +
        (1/2)*(log ((k+1 : ℕ) : ℝ) - log k)^2 := by ring
    linarith
  have hsum_le := sum_le_sum hterm
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum] at hsum_le
  have htel1 : ∑ k ∈ Ico 2 n,((log k)^2 - (log ((k+1 : ℕ) : ℝ))^2) =
      (log 2)^2 - (log n)^2 := by
    simpa using sum_Ico_sub_succ (fun k => (log k)^2) 2 n hn
  have htel_inv : ∑ k ∈ Ico 2 n,(1/((k : ℝ) - 1) - 1/(k : ℝ)) =
      1 - 1/((n : ℝ) - 1) := by
    have := sum_Ico_sub_succ (fun k => 1/((k : ℝ) - 1)) 2 n hn
    have hcongr : ∑ k ∈ Ico 2 n,(1/((k : ℝ) - 1) - 1/(k : ℝ)) =
        ∑ k ∈ Ico 2 n,(1/((k : ℝ) - 1) - 1/(((k+1 : ℕ) : ℝ) - 1)) := by
      refine sum_congr rfl fun k _ => by push_cast; ring
    rw [hcongr,this]
    norm_num
  have htel2 : ∑ k ∈ Ico 2 n,(log ((k+1 : ℕ) : ℝ) - log k) =
      log n - log 2 := by
    have := sum_Ico_sub_succ (fun k => -log k) 2 n hn
    simpa [sub_neg_eq_add,neg_add_eq_sub] using this
  rw [htel1,htel_inv,htel2] at hsum_le
  have hlog2_pos : 0< log 2 := log_pos (by norm_num)
  have hn1_pos : (0 : ℝ)< (n : ℝ) - 1 := by
    have : (2 : ℝ)≤ n := by exact_mod_cast hn
    linarith
  have hinv_nn : (0 : ℝ)≤ 1/((n : ℝ) - 1) := by positivity
  nlinarith

lemma sum_log_cube_div_p_ge :
    ∃ C : ℝ,0< C ∧ ∀ n : ℕ,2≤ n →
      (1/3)*(log n)^3 - C*(log n+1)^2 ≤
        ∑ p ∈ Nat.primesLE n,(log p)^3/(p : ℝ) := by
  obtain ⟨C1,hC1_pos,hC1⟩ := mertens_first
  refine ⟨2*C1+1,by positivity,fun n hn => ?_⟩
  have hM : ∀ k : ℕ,1≤ k → |Msum k - log k| ≤ C1 := fun k hk => hC1 k hk
  have h1 : ∑ p ∈ Nat.primesLE n,(log p)^3/(p : ℝ) =
      ∑ k ∈ Ioc 1 n,(Msum k - Msum (k - 1))*(log k)^2 := by
    have hsdiff : Nat.primesLE n=Nat.primesLE n \ Nat.primesLE 1 := by
      ext p; simp only [Finset.mem_sdiff,Nat.mem_primesLE,not_and]
      exact ⟨fun h => ⟨h,fun h1 _ => absurd h.2.two_le (by omega)⟩,fun h => h.1⟩
    rw [hsdiff,sum_primes_sdiff_eq_Ioc]
    refine sum_congr rfl fun k hk => ?_
    have hk1 : 1≤ k := by have := (mem_Ioc.mp hk).1; omega
    rw [Msum_diff hk1]
    split_ifs <;> ring
  rw [h1,abel_summation_Ioc Msum (fun k => (log k)^2) 1 n (by omega)]
  have hM1 : Msum 1=0 := by
    have : Nat.primesLE 1=∅ := by
      ext p; simp only [Nat.mem_primesLE,notMem_empty,iff_false,not_and]
      intro h1 hp; exact absurd hp.two_le (by omega)
    simp [Msum,this]
  rw [hM1,zero_mul,sub_zero]
  have hMn : log n - C1≤ Msum n := by
    have := (abs_le.mp (hM n (by omega))).1; linarith
  have hlogn_nn : 0≤ log n := log_nonneg (by exact_mod_cast (show 1≤ n by omega))
  have hterm : ∀ k ∈ Ico 2 n,
      (2/3)*((log k)^3 - (log ((k+1 : ℕ) : ℝ))^3) -
      C1*((log ((k+1 : ℕ) : ℝ))^2 - (log k)^2) ≤
      Msum k*((log k)^2 - (log ((k+1 : ℕ) : ℝ))^2) := by
    intro k hk
    have hk2 : 2≤ k := (mem_Ico.mp hk).1
    have hlk_nn : 0≤ log k := log_nonneg (by exact_mod_cast (show 1≤ k by omega))
    have hlk_le : log k≤ log ((k+1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ k))
    have hsq_le : (log k)^2≤ (log ((k+1 : ℕ) : ℝ))^2 :=
      pow_le_pow_left₀ hlk_nn hlk_le 2
    have hMk_le : Msum k≤ log k+C1 := by
      have := (abs_le.mp (hM k (by omega))).2; linarith
    have hstep1 : (log k+C1)*((log k)^2 - (log ((k+1 : ℕ) : ℝ))^2) ≤
        Msum k*((log k)^2 - (log ((k+1 : ℕ) : ℝ))^2) := by
      nlinarith
    have halg : (2/3)*((log k)^3 - (log ((k+1 : ℕ) : ℝ))^3) ≤
        (log k)*((log k)^2 - (log ((k+1 : ℕ) : ℝ))^2) := by
      have hfac : 3*(log k*((log k)^2 - (log ((k+1 : ℕ) : ℝ))^2)) -
          2*((log k)^3 - (log ((k+1 : ℕ) : ℝ))^3) =
          (log ((k+1 : ℕ) : ℝ) - log k)^2 *
          (2*log ((k+1 : ℕ) : ℝ)+log k) := by ring
      have hnn : 0≤ (log ((k+1 : ℕ) : ℝ) - log k)^2 *
          (2*log ((k+1 : ℕ) : ℝ)+log k) := by positivity
      linarith
    linarith
  have hsum_ge := sum_le_sum hterm
  rw [sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at hsum_ge
  have htel1 : ∑ k ∈ Ico 2 n,((log k)^3 - (log ((k+1 : ℕ) : ℝ))^3) =
      (log 2)^3 - (log n)^3 := by
    simpa using sum_Ico_sub_succ (fun k => (log k)^3) 2 n hn
  have htel2 : ∑ k ∈ Ico 2 n,((log ((k+1 : ℕ) : ℝ))^2 - (log k)^2) =
      (log n)^2 - (log 2)^2 := by
    have := sum_Ico_sub_succ (fun k => -(log k)^2) 2 n hn
    simpa [sub_neg_eq_add,neg_add_eq_sub] using this
  rw [htel1,htel2] at hsum_ge
  have hlog2_pos : 0< log 2 := log_pos (by norm_num)
  nlinarith

lemma sum_inv_p_Ioc_le :
    ∃ C : ℝ,0< C ∧ ∀ a b : ℕ,2≤ a → a≤ b →
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) ≤
        log (log b/log a)+C/log a := by
  obtain ⟨C1,hC1_pos,hC1⟩ := mertens_first
  refine ⟨3*C1+1,by positivity,fun a b ha hab => ?_⟩
  have hM : ∀ k : ℕ,1≤ k → |Msum k - log k| ≤ C1 := fun k hk => hC1 k hk
  have hloga_pos : 0< log a := log_pos (by exact_mod_cast (show 1< a by omega))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self hloga_pos.ne']
    positivity
  have hlogb_pos : 0< log b := log_pos (by exact_mod_cast (show 1< b by omega))
  have h1 : ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) =
      ∑ k ∈ Ioc a b,(Msum k - Msum (k - 1))*(1/log k) := by
    rw [sum_primes_sdiff_eq_Ioc]
    refine sum_congr rfl fun k hk => ?_
    have hk2 : 2≤ k := by have := (mem_Ioc.mp hk).1; omega
    have hlk_pos : 0< log k := log_pos (by exact_mod_cast (show 1< k by omega))
    rw [Msum_diff (by omega)]
    split_ifs
    · field_simp [hlk_pos.ne']
    · ring
  rw [h1,abel_summation_Ioc Msum (fun k => 1/log k) a b hlt]
  have hlog_a1_pos : 0< log ((a+1 : ℕ) : ℝ) :=
    log_pos (by exact_mod_cast (show 1< a+1 by omega))
  have hloga_le_a1 : log a≤ log ((a+1 : ℕ) : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.le_succ a)
  have hloga_le_b : log a≤ log b :=
    log_le_log (by positivity) (by exact_mod_cast hlt.le)
  have hMb : Msum b*(1/log b)≤ 1+C1/log a := by
    have hle : Msum b≤ log b+C1 := by have := (abs_le.mp (hM b (by omega))).2; linarith
    have hdiv : C1/log b≤ C1/log a :=
      div_le_div_of_nonneg_left hC1_pos.le hloga_pos hloga_le_b
    calc Msum b*(1/log b)≤ (log b+C1)*(1/log b) := by
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 1+C1/log b := by field_simp [hlogb_pos.ne']
      _ ≤ 1+C1/log a := by linarith
  have hMa : -(Msum a*(1/log ((a+1 : ℕ) : ℝ))) ≤
      -(log a/log ((a+1 : ℕ) : ℝ))+C1/log a := by
    have hge : log a - C1≤ Msum a := by have := (abs_le.mp (hM a (by omega))).1; linarith
    have hdiv : C1/log ((a+1 : ℕ) : ℝ)≤ C1/log a :=
      div_le_div_of_nonneg_left hC1_pos.le hloga_pos hloga_le_a1
    have hmul : (log a - C1)*(1/log ((a+1 : ℕ) : ℝ)) ≤
        Msum a*(1/log ((a+1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hge (by positivity)
    have hrew : (log a - C1)*(1/log ((a+1 : ℕ) : ℝ)) =
        log a/log ((a+1 : ℕ) : ℝ) - C1/log ((a+1 : ℕ) : ℝ) := by ring
    linarith
  have hterm : ∀ k ∈ Ico (a+1) b,
      Msum k*(1/log k - 1/log ((k+1 : ℕ) : ℝ)) ≤
      (log (log ((k+1 : ℕ) : ℝ)) - log (log k)) +
      C1*(1/log k - 1/log ((k+1 : ℕ) : ℝ)) := by
    intro k hk
    have hk2 : 2≤ k := by have := (mem_Ico.mp hk).1; omega
    have hlk : 0< log k := log_pos (by exact_mod_cast (show 1< k by omega))
    have hlk1 : 0< log ((k+1 : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast (show 1< k+1 by omega))
    have hle : log k≤ log ((k+1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
    have hdiff_nn : 0≤ 1/log k - 1/log ((k+1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hlk hle)
    have hMk : Msum k≤ log k+C1 := by have := (abs_le.mp (hM k (by omega))).2; linarith
    have hstep1 : Msum k*(1/log k - 1/log ((k+1 : ℕ) : ℝ)) ≤
        (log k+C1)*(1/log k - 1/log ((k+1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hMk hdiff_nn
    have hlog_ineq : 1 - log k/log ((k+1 : ℕ) : ℝ) ≤
        log (log ((k+1 : ℕ) : ℝ)) - log (log k) := by
      have h := log_le_sub_one_of_pos (div_pos hlk hlk1)
      rw [log_div hlk.ne' hlk1.ne'] at h
      linarith
    have hsimp : log k*(1/log k - 1/log ((k+1 : ℕ) : ℝ)) =
        1 - log k/log ((k+1 : ℕ) : ℝ) := by field_simp [hlk.ne']
    linarith
  have hsum_le := sum_le_sum hterm
  rw [sum_add_distrib,← Finset.mul_sum] at hsum_le
  have htel1 : ∑ k ∈ Ico (a+1) b,
      (log (log ((k+1 : ℕ) : ℝ)) - log (log k)) =
      log (log b) - log (log ((a+1 : ℕ) : ℝ)) := by
    have := sum_Ico_sub_succ (fun k => -log (log k)) (a+1) b hlt
    simpa [sub_neg_eq_add,neg_add_eq_sub] using this
  have htel2 : ∑ k ∈ Ico (a+1) b,(1/log k - 1/log ((k+1 : ℕ) : ℝ)) =
      1/log ((a+1 : ℕ) : ℝ) - 1/log b := by
    simpa using sum_Ico_sub_succ (fun k => 1/log k) (a+1) b hlt
  rw [htel1,htel2] at hsum_le
  have hll_le : log (log b) - log (log ((a+1 : ℕ) : ℝ)) ≤
      log (log b/log a) := by
    rw [log_div hlogb_pos.ne' hloga_pos.ne']
    have : log (log a)≤ log (log ((a+1 : ℕ) : ℝ)) :=
      log_le_log hloga_pos hloga_le_a1
    linarith
  have hdiff_a1 : 1 - log a/log ((a+1 : ℕ) : ℝ)≤ 1/log a := by
    have hlog_step : log ((a+1 : ℕ) : ℝ) - log a≤ 1 := by
      have h := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ)< (a+1 : ℕ)) (by positivity : (0 : ℝ)< a))
      rw [log_div (by positivity) (by positivity)] at h
      have hle1 : ((a+1 : ℕ) : ℝ)/(a : ℝ) - 1≤ 1 := by
        push_cast
        have ha1 : (1 : ℝ)≤ a := by exact_mod_cast (show 1≤ a by omega)
        rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
        linarith
      linarith
    calc 1 - log a/log ((a+1 : ℕ) : ℝ)
        = (log ((a+1 : ℕ) : ℝ) - log a)/log ((a+1 : ℕ) : ℝ) := by
          field_simp [hlog_a1_pos.ne']
      _ ≤ 1/log ((a+1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hlog_step hlog_a1_pos.le
      _ ≤ 1/log a := one_div_le_one_div_of_le hloga_pos hloga_le_a1
  have hC1_tel : C1*(1/log ((a+1 : ℕ) : ℝ) - 1/log b)≤ C1/log a := by
    have h1 : 1/log ((a+1 : ℕ) : ℝ) - 1/log b≤ 1/log a := by
      have := one_div_le_one_div_of_le hloga_pos hloga_le_a1
      have : 0≤ 1/log b := by positivity
      linarith
    calc C1*(1/log ((a+1 : ℕ) : ℝ) - 1/log b)
        ≤ C1*(1/log a) := mul_le_mul_of_nonneg_left h1 hC1_pos.le
      _ = C1/log a := by ring
  have hsplit3 : (3*C1+1)/log a =
      C1/log a+C1/log a+1/log a+C1/log a := by ring
  linarith

lemma sum_inv_p_Ioc_ge :
    ∃ C : ℝ,0< C ∧ ∀ a b : ℕ,2≤ a → a≤ b →
      log (log b/log a) - C/log a ≤
        ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) := by
  obtain ⟨C1,hC1_pos,hC1⟩ := mertens_first
  refine ⟨3*C1+2,by positivity,fun a b ha hab => ?_⟩
  have hM : ∀ k : ℕ,1≤ k → |Msum k - log k| ≤ C1 := fun k hk => hC1 k hk
  have hloga_pos : 0< log a := log_pos (by exact_mod_cast (show 1< a by omega))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self hloga_pos.ne']
    positivity
  have hlogb_pos : 0< log b := log_pos (by exact_mod_cast (show 1< b by omega))
  have h1 : ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) =
      ∑ k ∈ Ioc a b,(Msum k - Msum (k - 1))*(1/log k) := by
    rw [sum_primes_sdiff_eq_Ioc]
    refine sum_congr rfl fun k hk => ?_
    have hk2 : 2≤ k := by have := (mem_Ioc.mp hk).1; omega
    have hlk_pos : 0< log k := log_pos (by exact_mod_cast (show 1< k by omega))
    rw [Msum_diff (by omega)]
    split_ifs
    · field_simp [hlk_pos.ne']
    · ring
  rw [h1,abel_summation_Ioc Msum (fun k => 1/log k) a b hlt]
  have hlog_a1_pos : 0< log ((a+1 : ℕ) : ℝ) :=
    log_pos (by exact_mod_cast (show 1< a+1 by omega))
  have hloga_le_a1 : log a≤ log ((a+1 : ℕ) : ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast Nat.le_succ a)
  have hloga_le_b : log a≤ log b :=
    log_le_log (by positivity) (by exact_mod_cast hlt.le)
  have hMb : 1 - C1/log a≤ Msum b*(1/log b) := by
    have hge : log b - C1≤ Msum b := by have := (abs_le.mp (hM b (by omega))).1; linarith
    have hdiv : C1/log b≤ C1/log a :=
      div_le_div_of_nonneg_left hC1_pos.le hloga_pos hloga_le_b
    calc 1 - C1/log a≤ 1 - C1/log b := by linarith
      _ = (log b - C1)*(1/log b) := by field_simp [hlogb_pos.ne']
      _ ≤ Msum b*(1/log b) := mul_le_mul_of_nonneg_right hge (by positivity)
  have hMa : -(log a/log ((a+1 : ℕ) : ℝ)) - C1/log a ≤
      -(Msum a*(1/log ((a+1 : ℕ) : ℝ))) := by
    have hle : Msum a≤ log a+C1 := by have := (abs_le.mp (hM a (by omega))).2; linarith
    have hdiv : C1/log ((a+1 : ℕ) : ℝ)≤ C1/log a :=
      div_le_div_of_nonneg_left hC1_pos.le hloga_pos hloga_le_a1
    have hmul : Msum a*(1/log ((a+1 : ℕ) : ℝ)) ≤
        (log a+C1)*(1/log ((a+1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have hrew : (log a+C1)*(1/log ((a+1 : ℕ) : ℝ)) =
        log a/log ((a+1 : ℕ) : ℝ)+C1/log ((a+1 : ℕ) : ℝ) := by ring
    linarith
  have hratio_le1 : log a/log ((a+1 : ℕ) : ℝ)≤ 1 :=
    (div_le_one hlog_a1_pos).mpr hloga_le_a1
  have hterm : ∀ k ∈ Ico (a+1) b,
      (log (log ((k+1 : ℕ) : ℝ)) - log (log k)) -
        (C1+1)*(1/log k - 1/log ((k+1 : ℕ) : ℝ)) ≤
      Msum k*(1/log k - 1/log ((k+1 : ℕ) : ℝ)) := by
    intro k hk
    have hk2 : 2≤ k := by have := (mem_Ico.mp hk).1; omega
    have hlk : 0< log k := log_pos (by exact_mod_cast (show 1< k by omega))
    have hlk1 : 0< log ((k+1 : ℕ) : ℝ) :=
      log_pos (by exact_mod_cast (show 1< k+1 by omega))
    have hle : log k≤ log ((k+1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
    have hdiff_nn : 0≤ 1/log k - 1/log ((k+1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hlk hle)
    have hlog_step : log ((k+1 : ℕ) : ℝ) - log k≤ 1 := by
      have h := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ)< (k+1 : ℕ)) (by positivity : (0 : ℝ)< k))
      rw [log_div (by positivity) (by positivity)] at h
      have hle1 : ((k+1 : ℕ) : ℝ)/(k : ℝ) - 1≤ 1 := by
        push_cast
        have hk1 : (1 : ℝ)≤ k := by exact_mod_cast (show 1≤ k by omega)
        rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hMk : log ((k+1 : ℕ) : ℝ) - (C1+1)≤ Msum k := by
      have := (abs_le.mp (hM k (by omega))).1
      linarith
    have hstep1 := mul_le_mul_of_nonneg_right hMk hdiff_nn
    have hlog_ineq : log (log ((k+1 : ℕ) : ℝ)) - log (log k) ≤
        log ((k+1 : ℕ) : ℝ)/log k - 1 := by
      have h := log_le_sub_one_of_pos (div_pos hlk1 hlk)
      rw [log_div hlk1.ne' hlk.ne'] at h
      linarith
    have hsimp : log ((k+1 : ℕ) : ℝ)*(1/log k - 1/log ((k+1 : ℕ) : ℝ)) =
        log ((k+1 : ℕ) : ℝ)/log k - 1 := by field_simp [hlk1.ne']
    linarith
  have hsum_ge := sum_le_sum hterm
  rw [sum_sub_distrib,← Finset.mul_sum] at hsum_ge
  have htel1 : ∑ k ∈ Ico (a+1) b,
      (log (log ((k+1 : ℕ) : ℝ)) - log (log k)) =
      log (log b) - log (log ((a+1 : ℕ) : ℝ)) := by
    have := sum_Ico_sub_succ (fun k => -log (log k)) (a+1) b hlt
    simpa [sub_neg_eq_add,neg_add_eq_sub] using this
  have htel2 : ∑ k ∈ Ico (a+1) b,(1/log k - 1/log ((k+1 : ℕ) : ℝ)) =
      1/log ((a+1 : ℕ) : ℝ) - 1/log b := by
    simpa using sum_Ico_sub_succ (fun k => 1/log k) (a+1) b hlt
  rw [htel1,htel2] at hsum_ge
  have hll_step : log (log ((a+1 : ℕ) : ℝ)) - log (log a)≤ 1/log a := by
    have h1' := log_le_sub_one_of_pos (div_pos hlog_a1_pos hloga_pos)
    rw [log_div hlog_a1_pos.ne' hloga_pos.ne'] at h1'
    have hlog_step : log ((a+1 : ℕ) : ℝ) - log a≤ 1 := by
      have h := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ)< (a+1 : ℕ)) (by positivity : (0 : ℝ)< a))
      rw [log_div (by positivity) (by positivity)] at h
      have hle1 : ((a+1 : ℕ) : ℝ)/(a : ℝ) - 1≤ 1 := by
        push_cast
        have ha1 : (1 : ℝ)≤ a := by exact_mod_cast (show 1≤ a by omega)
        rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hrew : log ((a+1 : ℕ) : ℝ)/log a - 1 =
        (log ((a+1 : ℕ) : ℝ) - log a)/log a := by field_simp [hloga_pos.ne']
    have hdiv := div_le_div_of_nonneg_right hlog_step hloga_pos.le
    linarith
  have hC1_tel : (C1+1)*(1/log ((a+1 : ℕ) : ℝ) - 1/log b)≤ (C1+1)/log a := by
    have h1' : 1/log ((a+1 : ℕ) : ℝ) - 1/log b≤ 1/log a := by
      have := one_div_le_one_div_of_le hloga_pos hloga_le_a1
      have : 0≤ 1/log b := by positivity
      linarith
    calc (C1+1)*(1/log ((a+1 : ℕ) : ℝ) - 1/log b)
        ≤ (C1+1)*(1/log a) := mul_le_mul_of_nonneg_left h1' (by positivity)
      _ = (C1+1)/log a := by ring
  have hlogdiv : log (log b/log a)=log (log b) - log (log a) :=
    log_div hlogb_pos.ne' hloga_pos.ne'
  have hsplit : (3*C1+2)/log a =
      C1/log a+C1/log a+(C1+1)/log a+1/log a := by ring
  linarith
lemma sum_log_div_p_Ioc_ge :
    ∃ C : ℝ,0< C ∧ ∀ a b : ℕ,2≤ a → a≤ b →
      log b - log a - C ≤
        ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,log p/(p : ℝ) := by
  obtain ⟨C1,hC1_pos,hC1⟩ := mertens_first
  refine ⟨2*C1,by positivity,fun a b ha hab => ?_⟩
  have hM : ∀ k : ℕ,1≤ k → |Msum k - log k| ≤ C1 := fun k hk => hC1 k hk
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hab,hp.2⟩
  have hsdiff : ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,log p/(p : ℝ)=Msum b - Msum a := by
    dsimp only [Msum]
    rw [sum_sdiff_eq_sub hsub]
  rw [hsdiff]
  have hb := (abs_le.mp (hM b (by omega))).1
  have ha' := (abs_le.mp (hM a (by omega))).2
  linarith

def tau : ℕ → ℕ → ℕ
  | 0,n => if n=1 then 1 else 0
  | m+1,n => ∑ d ∈ n.divisors,tau m d

lemma tau_zero_right (m : ℕ) : tau m 0=0 := by
  cases m <;> simp [tau]

lemma tau_one_apply {n : ℕ} (hn : 1≤ n) : tau 1 n=1 := by
  simp only [tau]
  rw [sum_eq_single 1]
  · simp
  · intro d _ hd1; simp [hd1]
  · intro h1; exact absurd (Nat.mem_divisors.mpr ⟨one_dvd n,by omega⟩) h1

lemma tau_eq_zeta_pow (m n : ℕ) :
    (tau m n : ℤ)=((ArithmeticFunction.zeta : ArithmeticFunction ℤ)^m) n := by
  induction m generalizing n with
  | zero =>
    simp [tau,ArithmeticFunction.one_apply]
  | succ m ih =>
    rw [pow_succ,ArithmeticFunction.coe_mul_zeta_apply]
    simp only [tau,Nat.cast_sum]
    exact sum_congr rfl fun d _ => ih d

lemma sum_inv_Icc_bound (u : ℕ) (hu : 1≤ u) :
    |∑ n ∈ Icc 1 u,(1 : ℝ)/(n : ℝ) - log u| ≤ 1 := by
  rw [abs_le]
  constructor
  ·
    have hstep : ∀ k ∈ Icc 1 u,log ((k+1 : ℕ) : ℝ) - log k≤ 1/(k : ℝ) := by
      intro k hk
      have hk1 : 1≤ k := (mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ)< k := by positivity
      have h := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ)< (k+1 : ℕ)) hk_pos)
      rw [log_div (by positivity) hk_pos.ne'] at h
      have hsub : ((k+1 : ℕ) : ℝ)/(k : ℝ) - 1=1/(k : ℝ) := by push_cast; field_simp; ring
      linarith
    have hsum := sum_le_sum hstep
    have hIcc_Ico : Icc 1 u=Ico 1 (u+1) := rfl
    have htel : ∑ k ∈ Icc 1 u,(log ((k+1 : ℕ) : ℝ) - log k) =
        log ((u+1 : ℕ) : ℝ) := by
      rw [hIcc_Ico]
      have := sum_Ico_sub_succ (fun k => -log k) 1 (u+1) (by omega)
      simpa [sub_neg_eq_add,neg_add_eq_sub,log_one] using this
    rw [htel] at hsum
    have hlu : log u≤ log ((u+1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast Nat.le_succ u)
    linarith
  ·
    have hsplit : ∑ n ∈ Icc 1 u,(1 : ℝ)/(n : ℝ) =
        1+∑ n ∈ Icc 2 u,(1 : ℝ)/(n : ℝ) := by
      have h1 : Icc 1 u=insert 1 (Icc 2 u) := by
        ext x; simp only [mem_Icc,mem_insert]; omega
      rw [h1,sum_insert (by simp)]
      norm_num
    rw [hsplit]
    have hstep : ∀ k ∈ Icc 2 u,(1 : ℝ)/(k : ℝ)≤ log k - log ((k - 1 : ℕ) : ℝ) := by
      intro k hk
      have hk2 : 2≤ k := (mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ)< k := by positivity
      have hk1_pos : (0 : ℝ)< (k - 1 : ℕ) := by exact_mod_cast (show 0< k - 1 by omega)
      have h := log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      rw [log_div hk1_pos.ne' hk_pos.ne'] at h
      have hsub : 1 - ((k - 1 : ℕ) : ℝ)/(k : ℝ)=1/(k : ℝ) := by
        rw [Nat.cast_sub (by omega : 1≤ k),Nat.cast_one]
        field_simp; ring
      linarith
    have hsum := sum_le_sum hstep
    have htel : ∑ k ∈ Icc 2 u,(log k - log ((k - 1 : ℕ) : ℝ))=log u := by
      rcases eq_or_lt_of_le hu with rfl | hgt
      · simp
      · have hbi : ∑ k ∈ Icc 2 u,(log k - log ((k - 1 : ℕ) : ℝ)) =
            ∑ k ∈ Ico 1 u,(log ((k+1 : ℕ) : ℝ) - log k) := by
          apply sum_bij (fun k _ => k - 1)
          · intro k hk; rw [mem_Icc] at hk; rw [mem_Ico]; omega
          · intro k1 hk1 k2 hk2 heq; rw [mem_Icc] at hk1 hk2; omega
          · intro k hk; rw [mem_Ico] at hk; refine ⟨k+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
          · intro k hk; rw [mem_Icc] at hk; rw [Nat.sub_add_cancel (by omega)]
        rw [hbi]
        have := sum_Ico_sub_succ (fun k => -log k) 1 u hu
        simpa [sub_neg_eq_add,neg_add_eq_sub,log_one] using this
    rw [htel] at hsum
    linarith

lemma pow_sub_pow_bounds {a b : ℝ} (ha : 0≤ a) (hab : a≤ b) (m : ℕ) :
    ((m+1 : ℕ) : ℝ)*a^m*(b - a)≤ b^(m+1) - a^(m+1) ∧
    b^(m+1) - a^(m+1)≤ ((m+1 : ℕ) : ℝ)*b^m*(b - a) := by
  have hgeom : b^(m+1) - a^(m+1)=(b - a)*∑ j ∈ Finset.range (m+1),b^j*a^(m - j) := by
    simpa [mul_comm] using (geom_sum₂_mul b a (m+1)).symm
  rw [hgeom]
  have hba : 0≤ b - a := sub_nonneg.mpr hab
  have hb : 0≤ b := ha.trans hab
  constructor
  · have hlo : ((m+1 : ℕ) : ℝ)*a^m≤ ∑ j ∈ Finset.range (m+1),b^j*a^(m - j) := by
      calc ((m+1 : ℕ) : ℝ)*a^m
          = ∑ _j ∈ Finset.range (m+1),a^m := by simp
        _ ≤ ∑ j ∈ Finset.range (m+1),b^j*a^(m - j) := by
            apply sum_le_sum
            intro j hj
            have hjm : j≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
            calc a^m=a^j*a^(m - j) := by rw [← pow_add,Nat.add_sub_cancel' hjm]
              _ ≤ b^j*a^(m - j) :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab j) (pow_nonneg ha _)
    nlinarith
  · have hhi : ∑ j ∈ Finset.range (m+1),b^j*a^(m - j)≤ ((m+1 : ℕ) : ℝ)*b^m := by
      calc ∑ j ∈ Finset.range (m+1),b^j*a^(m - j)
          ≤ ∑ _j ∈ Finset.range (m+1),b^m := by
            apply sum_le_sum
            intro j hj
            have hjm : j≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
            calc b^j*a^(m - j)≤ b^j*b^(m - j) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (pow_nonneg hb _)
              _ = b^m := by rw [← pow_add,Nat.add_sub_cancel' hjm]
        _ = ((m+1 : ℕ) : ℝ)*b^m := by simp
    nlinarith

lemma sum_inv_mul_log_sub_pow (m u : ℕ) (hu : 1≤ u) :
    (log u)^(m+1)/((m+1 : ℕ) : ℝ) ≤
      ∑ d ∈ Icc 1 u,(1/(d : ℝ))*(log u - log d)^m ∧
    ∑ d ∈ Icc 1 u,(1/(d : ℝ))*(log u - log d)^m ≤
      (log u)^(m+1)/((m+1 : ℕ) : ℝ)+(log u)^m := by
  have hm1_pos : (0 : ℝ)< (m+1 : ℕ) := by positivity
  constructor
  ·
    have hdrop : ∑ d ∈ Ico 1 u,(1/(d : ℝ))*(log u - log d)^m ≤
        ∑ d ∈ Icc 1 u,(1/(d : ℝ))*(log u - log d)^m := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd; rw [mem_Ico] at hd; rw [mem_Icc]; omega
      · intro d hd _
        rw [mem_Icc] at hd
        have hd_pos : (0 : ℝ)< d := Nat.cast_pos.mpr hd.1
        have hle : log d≤ log u := log_le_log hd_pos (by exact_mod_cast hd.2)
        exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hle) m)
    have hterm : ∀ d ∈ Ico 1 u,
        ((log u - log d)^(m+1) - (log u - log ((d+1 : ℕ) : ℝ))^(m+1)) /
          ((m+1 : ℕ) : ℝ) ≤
        (1/(d : ℝ))*(log u - log d)^m := by
      intro d hd
      rw [mem_Ico] at hd
      have hd_pos : (0 : ℝ)< d := Nat.cast_pos.mpr hd.1
      have hd1_pos : (0 : ℝ)< ((d+1 : ℕ) : ℝ) := by positivity
      have ha_nn : 0≤ log u - log ((d+1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (log_le_log hd1_pos (by exact_mod_cast hd.2))
      have hab : log u - log ((d+1 : ℕ) : ℝ)≤ log u - log d := by
        have hle : (d : ℝ)≤ ((d+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ d
        have := log_le_log hd_pos hle
        linarith
      have hpow := (pow_sub_pow_bounds ha_nn hab m).2
      have hdiff : (log u - log d) - (log u - log ((d+1 : ℕ) : ℝ))≤ 1/(d : ℝ) := by
        have h := log_le_sub_one_of_pos (div_pos hd1_pos hd_pos)
        rw [log_div hd1_pos.ne' hd_pos.ne'] at h
        have hsub : ((d+1 : ℕ) : ℝ)/(d : ℝ) - 1=1/(d : ℝ) := by push_cast; field_simp; ring
        linarith
      have hbn : 0≤ (log u - log d)^m := pow_nonneg (ha_nn.trans hab) m
      rw [div_le_iff₀ hm1_pos]
      calc (log u - log d)^(m+1) - (log u - log ((d+1 : ℕ) : ℝ))^(m+1)
          ≤ ((m+1 : ℕ) : ℝ)*(log u - log d)^m *
              ((log u - log d) - (log u - log ((d+1 : ℕ) : ℝ))) := hpow
        _ ≤ ((m+1 : ℕ) : ℝ)*(log u - log d)^m*(1/(d : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiff (mul_nonneg hm1_pos.le hbn)
        _ = (1/(d : ℝ))*(log u - log d)^m*((m+1 : ℕ) : ℝ) := by ring
    have hsum := sum_le_sum hterm
    rw [← sum_div] at hsum
    have htel : ∑ d ∈ Ico 1 u,
        ((log u - log d)^(m+1) - (log u - log ((d+1 : ℕ) : ℝ))^(m+1)) =
        (log u)^(m+1) := by
      have := sum_Ico_sub_succ (fun d => (log u - log d)^(m+1)) 1 u hu
      simpa [log_one,sub_zero,sub_self,zero_pow (Nat.succ_ne_zero m)] using this
    rw [htel] at hsum
    exact hsum.trans hdrop
  ·
    have hsplit : ∑ d ∈ Icc 1 u,(1/(d : ℝ))*(log u - log d)^m =
        (log u)^m+∑ d ∈ Icc 2 u,(1/(d : ℝ))*(log u - log d)^m := by
      have h1 : Icc 1 u=insert 1 (Icc 2 u) := by
        ext x; simp only [mem_Icc,mem_insert]; omega
      rw [h1,sum_insert (by simp)]
      simp [log_one]
    rw [hsplit]
    have hterm : ∀ d ∈ Icc 2 u,
        (1/(d : ℝ))*(log u - log d)^m ≤
        ((log u - log ((d - 1 : ℕ) : ℝ))^(m+1) - (log u - log d)^(m+1)) /
          ((m+1 : ℕ) : ℝ) := by
      intro d hd
      rw [mem_Icc] at hd
      have hd_pos : (0 : ℝ)< d := Nat.cast_pos.mpr (by omega)
      have hd1_pos : (0 : ℝ)< ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have ha_nn : 0≤ log u - log d :=
        sub_nonneg.mpr (log_le_log hd_pos (by exact_mod_cast hd.2))
      have hab : log u - log d≤ log u - log ((d - 1 : ℕ) : ℝ) := by
        have hle : ((d - 1 : ℕ) : ℝ)≤ (d : ℝ) := by exact_mod_cast (show d - 1≤ d by omega)
        have := log_le_log hd1_pos hle
        linarith
      have hpow := (pow_sub_pow_bounds ha_nn hab m).1
      have hdiff : 1/(d : ℝ)≤ (log u - log ((d - 1 : ℕ) : ℝ)) - (log u - log d) := by
        have h := log_le_sub_one_of_pos (div_pos hd1_pos hd_pos)
        rw [log_div hd1_pos.ne' hd_pos.ne'] at h
        have hsub : 1 - ((d - 1 : ℕ) : ℝ)/(d : ℝ)=1/(d : ℝ) := by
          rw [Nat.cast_sub (by omega : 1≤ d),Nat.cast_one]; field_simp; ring
        linarith
      have han : 0≤ (log u - log d)^m := pow_nonneg ha_nn m
      rw [le_div_iff₀ hm1_pos]
      calc (1/(d : ℝ))*(log u - log d)^m*((m+1 : ℕ) : ℝ)
          = ((m+1 : ℕ) : ℝ)*(log u - log d)^m*(1/(d : ℝ)) := by ring
        _ ≤ ((m+1 : ℕ) : ℝ)*(log u - log d)^m *
              ((log u - log ((d - 1 : ℕ) : ℝ)) - (log u - log d)) :=
            mul_le_mul_of_nonneg_left hdiff (mul_nonneg hm1_pos.le han)
        _ ≤ (log u - log ((d - 1 : ℕ) : ℝ))^(m+1) - (log u - log d)^(m+1) := hpow
    have hsum := sum_le_sum hterm
    rw [← sum_div] at hsum
    have htel : ∑ d ∈ Icc 2 u,
        ((log u - log ((d - 1 : ℕ) : ℝ))^(m+1) - (log u - log d)^(m+1)) =
        (log u)^(m+1) := by
      rcases eq_or_lt_of_le hu with rfl | hgt
      · simp [log_one,zero_pow (Nat.succ_ne_zero m)]
      · have hbi : ∑ d ∈ Icc 2 u,
            ((log u - log ((d - 1 : ℕ) : ℝ))^(m+1) - (log u - log d)^(m+1)) =
            ∑ k ∈ Ico 1 u,
              ((log u - log k)^(m+1) - (log u - log ((k+1 : ℕ) : ℝ))^(m+1)) := by
          apply sum_bij (fun d _ => d - 1)
          · intro d hd; rw [mem_Icc] at hd; rw [mem_Ico]; omega
          · intro d1 hd1 d2 hd2 heq; rw [mem_Icc] at hd1 hd2; omega
          · intro k hk; rw [mem_Ico] at hk; refine ⟨k+1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
          · intro d hd; rw [mem_Icc] at hd; rw [Nat.sub_add_cancel (by omega)]
        rw [hbi]
        have := sum_Ico_sub_succ (fun k => (log u - log k)^(m+1)) 1 u hu
        simpa [log_one,sub_zero,sub_self,zero_pow (Nat.succ_ne_zero m)] using this
    rw [htel] at hsum
    linarith

lemma sum_tau_div_id (m : ℕ) (hm : 1≤ m) :
    ∃ K : ℝ,0< K ∧ ∀ u : ℕ,1≤ u →
      |∑ n ∈ Icc 1 u,(tau m n : ℝ)/(n : ℝ) -
        (log u)^m/(m.factorial : ℝ)| ≤ K*(log u+1)^(m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨1,one_pos,fun u hu => ?_⟩
      have hcongr : ∑ n ∈ Icc 1 u,(tau 1 n : ℝ)/(n : ℝ) =
          ∑ n ∈ Icc 1 u,(1 : ℝ)/(n : ℝ) := by
        refine sum_congr rfl fun n hn => by rw [tau_one_apply (mem_Icc.mp hn).1]; norm_num
      rw [hcongr]
      simpa using sum_inv_Icc_bound u hu
    · obtain ⟨Km,hKm_pos,hKm⟩ := ih (by omega)
      let M := m+1
      have hM_pos : 1≤ M := by omega
      refine ⟨Km+2+((M : ℝ)*log 2+1)/(M.factorial : ℝ),by positivity,fun u hu => ?_⟩
      have hswap : ∑ n ∈ Icc 1 u,(tau (M+1) n : ℝ)/(n : ℝ) =
          ∑ d ∈ Icc 1 u,(1/(d : ℝ)) *
            (∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ)) := by
        have h1 : ∀ n ∈ Icc 1 u,(tau (M+1) n : ℝ)/(n : ℝ) =
            ∑ d ∈ n.divisors,(1/((n/d : ℕ) : ℝ))*((tau M d : ℝ)/(d : ℝ)) := by
          intro n hn
          have hn_pos : 0< n := (mem_Icc.mp hn).1
          simp only [tau,Nat.cast_sum,sum_div]
          refine sum_congr rfl fun q hq => ?_
          have hqn := Nat.dvd_of_mem_divisors hq
          have hq_pos : 0< q := Nat.pos_of_dvd_of_pos hqn hn_pos
          have hmul : (n : ℝ)=(q : ℝ)*((n/q : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' hqn).symm
          rw [hmul]
          have hqp : (q : ℝ) ≠ 0 := by positivity
          have hnd : ((n/q : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hn_pos hqn) hq_pos).ne'
          field_simp
        rw [sum_congr rfl h1]
        simp_rw [Finset.mul_sum]
        rw [sum_sigma',sum_sigma']
        apply sum_bij (fun nq _ => ⟨nq.1/nq.2,nq.2⟩)
        · intro nq hnq
          rw [mem_sigma,mem_Icc,Nat.mem_divisors] at hnq
          rw [mem_sigma,mem_Icc,mem_Icc]
          have hq_pos : 0< nq.2 := Nat.pos_of_dvd_of_pos hnq.2.1 hnq.1.1
          have hd_pos : 0< nq.1/nq.2 := Nat.div_pos (Nat.le_of_dvd hnq.1.1 hnq.2.1) hq_pos
          have hd_le : nq.1/nq.2≤ u := (Nat.div_le_self nq.1 nq.2).trans hnq.1.2
          have hq_le : nq.2≤ u/(nq.1/nq.2) := by
            rw [Nat.le_div_iff_mul_le hd_pos]
            rw [Nat.mul_div_cancel' hnq.2.1]
            exact hnq.1.2
          exact ⟨⟨hd_pos,hd_le⟩,⟨hq_pos,hq_le⟩⟩
        · intro a ha b hb heq
          rw [mem_sigma,Nat.mem_divisors] at ha hb
          have h1 : a.1/a.2=b.1/b.2 := congrArg Sigma.fst heq
          have h2 : a.2=b.2 := congrArg Sigma.snd heq
          have ha1 : a.1=a.2*(a.1/a.2) := (Nat.mul_div_cancel' ha.2.1).symm
          have hb1 : b.1=b.2*(b.1/b.2) := (Nat.mul_div_cancel' hb.2.1).symm
          exact Sigma.ext (by rw [ha1,hb1,h1,h2]) (by simp [h2])
        · intro dq hdq
          rw [mem_sigma,mem_Icc,mem_Icc] at hdq
          have hd_pos : 0< dq.1 := hdq.1.1
          have hq_pos : 0< dq.2 := hdq.2.1
          have hprod_le : dq.1*dq.2≤ u := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hdq.2.2
          have hprod_pos : 0< dq.1*dq.2 := Nat.mul_pos hd_pos hq_pos
          refine ⟨⟨dq.1*dq.2,dq.2⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hprod_pos,hprod_le⟩,
            Nat.mem_divisors.mpr ⟨dvd_mul_left dq.2 dq.1,hprod_pos.ne'⟩⟩,?_⟩
          exact Sigma.ext (Nat.mul_div_cancel dq.1 hq_pos) (by simp)
        · intro _ _; rfl
      rw [hswap]
      have hlu_nn : 0≤ log u := log_nonneg (by exact_mod_cast hu)
      have hsum_inv : ∑ d ∈ Icc 1 u,(1 : ℝ)/(d : ℝ)≤ log u+1 := by
        have := (abs_le.mp (sum_inv_Icc_bound u hu)).2; linarith
      have hfac_pos : (0 : ℝ)< M.factorial := by positivity
      have hinner_diff : ∀ d ∈ Icc 1 u,
          |∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ) -
            (log u - log d)^M/(M.factorial : ℝ)| ≤
          Km*(log u+1)^(M - 1) +
          ((M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^(M - 1) := by
        intro d hd
        rw [mem_Icc] at hd
        have hud_pos : 1≤ u/d := Nat.div_pos hd.2 hd.1
        have hud_r : (0 : ℝ)< ((u/d : ℕ) : ℝ) := Nat.cast_pos.mpr hud_pos
        have hih := hKm (u/d) hud_pos
        have hlog_ud_le : log ((u/d : ℕ) : ℝ)≤ log u :=
          log_le_log hud_r (by exact_mod_cast Nat.div_le_self u d)
        have hlog_ud_nn : 0≤ log ((u/d : ℕ) : ℝ) :=
          log_nonneg (by exact_mod_cast hud_pos)
        have hih_u : |∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ) -
            (log ((u/d : ℕ) : ℝ))^M/(M.factorial : ℝ)| ≤
            Km*(log u+1)^(M - 1) :=
          hih.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) _) hKm_pos.le)
        have hd_pos : (0 : ℝ)< d := Nat.cast_pos.mpr hd.1
        have hu_pos : (0 : ℝ)< u := Nat.cast_pos.mpr hu
        have hlog_le : log ((u/d : ℕ) : ℝ)≤ log u - log d := by
          rw [← log_div hu_pos.ne' hd_pos.ne']
          apply log_le_log hud_r
          rw [le_div_iff₀ hd_pos]
          exact_mod_cast Nat.div_mul_le_self u d
        have hlog_gap : (log u - log d) - log ((u/d : ℕ) : ℝ)≤ log 2 := by
          have h2 : (u : ℝ)≤ 2*((u/d : ℕ) : ℝ)*(d : ℝ) := by
            have hnat : u< (u/d+1)*d := by
              have := Nat.div_add_mod u d
              have := Nat.mod_lt u hd.1
              nlinarith
            have hnat2 : u/d+1≤ 2*(u/d) := by omega
            have hnat3 : u≤ 2*(u/d)*d := by nlinarith
            exact_mod_cast hnat3
          have hdiv2 : (u : ℝ)/(d : ℝ)≤ 2*((u/d : ℕ) : ℝ) := by
            rw [div_le_iff₀ hd_pos]; linarith
          have hlg := log_le_log (div_pos hu_pos hd_pos) hdiv2
          rw [log_div hu_pos.ne' hd_pos.ne',log_mul (by norm_num) hud_r.ne'] at hlg
          linarith
        have hpow_gap : |(log ((u/d : ℕ) : ℝ))^M - (log u - log d)^M| ≤
            (M : ℝ)*log 2*(log u+1)^(M - 1) := by
          have hMsub : M=(M - 1)+1 := by omega
          have hpb := (pow_sub_pow_bounds hlog_ud_nn hlog_le (M - 1)).2
          rw [← hMsub] at hpb
          have hle0 : (log ((u/d : ℕ) : ℝ))^M≤ (log u - log d)^M :=
            pow_le_pow_left₀ hlog_ud_nn hlog_le M
          rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle0)]
          have hsub_le : log u - log d≤ log u+1 := by
            have : 0≤ log d := log_nonneg (by exact_mod_cast hd.1)
            linarith
          have hpow_le : (log u - log d)^(M - 1)≤ (log u+1)^(M - 1) :=
            pow_le_pow_left₀ (hlog_ud_nn.trans hlog_le) hsub_le (M - 1)
          have hMnn : (0 : ℝ)≤ M := by positivity
          calc (log u - log d)^M - (log ((u/d : ℕ) : ℝ))^M
              ≤ (M : ℝ)*(log u - log d)^(M - 1) *
                  ((log u - log d) - log ((u/d : ℕ) : ℝ)) := hpb
            _ ≤ (M : ℝ)*(log u+1)^(M - 1)*log 2 := by
                have hgap_nn : 0≤ (log u - log d) - log ((u/d : ℕ) : ℝ) :=
                  sub_nonneg.mpr hlog_le
                have h1 : (M : ℝ)*(log u - log d)^(M - 1) ≤
                    (M : ℝ)*(log u+1)^(M - 1) :=
                  mul_le_mul_of_nonneg_left hpow_le hMnn
                exact mul_le_mul h1 hlog_gap hgap_nn (by positivity)
            _ = (M : ℝ)*log 2*(log u+1)^(M - 1) := by ring
        have htri : |∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ) -
            (log u - log d)^M/(M.factorial : ℝ)| ≤
            |∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ) -
              (log ((u/d : ℕ) : ℝ))^M/(M.factorial : ℝ)| +
            |(log ((u/d : ℕ) : ℝ))^M/(M.factorial : ℝ) -
              (log u - log d)^M/(M.factorial : ℝ)| := abs_sub_le _ _ _
        have hdiv_gap : |(log ((u/d : ℕ) : ℝ))^M/(M.factorial : ℝ) -
            (log u - log d)^M/(M.factorial : ℝ)| ≤
            ((M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^(M - 1) := by
          rw [← sub_div,abs_div,abs_of_pos hfac_pos]
          calc |(log ((u/d : ℕ) : ℝ))^M - (log u - log d)^M| / (M.factorial : ℝ)
              ≤ ((M : ℝ)*log 2*(log u+1)^(M - 1))/(M.factorial : ℝ) :=
                div_le_div_of_nonneg_right hpow_gap hfac_pos.le
            _ = _ := by ring
        linarith
      have hmain_b := sum_inv_mul_log_sub_pow M u hu
      have hfac_succ : ((M+1).factorial : ℝ)=((M+1 : ℕ) : ℝ)*(M.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hmain_err : |∑ d ∈ Icc 1 u,(1/(d : ℝ))*((log u - log d)^M/(M.factorial : ℝ)) -
          (log u)^(M+1)/((M+1).factorial : ℝ)| ≤
          (1/(M.factorial : ℝ))*(log u+1)^M := by
        have hrew : ∑ d ∈ Icc 1 u,(1/(d : ℝ))*((log u - log d)^M/(M.factorial : ℝ)) =
            (∑ d ∈ Icc 1 u,(1/(d : ℝ))*(log u - log d)^M)/(M.factorial : ℝ) := by
          rw [sum_div]; refine sum_congr rfl fun d _ => by ring
        rw [hrew,hfac_succ,abs_le]
        have hluM : (log u)^M≤ (log u+1)^M :=
          pow_le_pow_left₀ hlu_nn (by linarith) M
        constructor
        · have h1 : (log u)^(M+1)/(((M+1 : ℕ) : ℝ)*(M.factorial : ℝ)) ≤
              (∑ d ∈ Icc 1 u,(1/(d : ℝ))*(log u - log d)^M)/(M.factorial : ℝ) := by
            rw [← div_div]
            exact div_le_div_of_nonneg_right hmain_b.1 hfac_pos.le
          have hnn : 0≤ (1/(M.factorial : ℝ))*(log u+1)^M := by positivity
          linarith
        · have h1 : (∑ d ∈ Icc 1 u,(1/(d : ℝ))*(log u - log d)^M)/(M.factorial : ℝ) ≤
              (log u)^(M+1)/(((M+1 : ℕ) : ℝ)*(M.factorial : ℝ)) +
              (log u)^M/(M.factorial : ℝ) := by
            have := div_le_div_of_nonneg_right hmain_b.2 hfac_pos.le
            rw [add_div,div_div] at this
            exact this
          have h2 : (log u)^M/(M.factorial : ℝ)≤ (1/(M.factorial : ℝ))*(log u+1)^M := by
            rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hluM hfac_pos.le
          linarith
      have htot_diff : |∑ d ∈ Icc 1 u,(1/(d : ℝ))*(∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ)) -
          ∑ d ∈ Icc 1 u,(1/(d : ℝ))*((log u - log d)^M/(M.factorial : ℝ))| ≤
          (Km+(M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^M := by
        rw [← sum_sub_distrib]
        calc |∑ d ∈ Icc 1 u,((1/(d : ℝ))*(∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ)) -
                (1/(d : ℝ))*((log u - log d)^M/(M.factorial : ℝ)))|
            ≤ ∑ d ∈ Icc 1 u,|(1/(d : ℝ))*(∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ)) -
                (1/(d : ℝ))*((log u - log d)^M/(M.factorial : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Icc 1 u,(1/(d : ℝ)) *
                ((Km+(M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^(M - 1)) := by
              apply sum_le_sum
              intro d hd
              rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ)≤ 1/(d : ℝ))]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have := hinner_diff d hd
              linarith
          _ = (∑ d ∈ Icc 1 u,(1 : ℝ)/(d : ℝ)) *
                ((Km+(M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^(M - 1)) := by
              rw [← sum_mul]
          _ ≤ (log u+1) *
                ((Km+(M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^(M - 1)) := by
              exact mul_le_mul_of_nonneg_right hsum_inv (by positivity)
          _ = (Km+(M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^M := by
              have hpowM : (log u+1)*(log u+1)^(M - 1)=(log u+1)^M := by
                rw [← pow_succ',Nat.sub_add_cancel hM_pos]
              calc (log u+1)*((Km+(M : ℝ)*log 2/(M.factorial : ℝ)) *
                      (log u+1)^(M - 1))
                  = (Km+(M : ℝ)*log 2/(M.factorial : ℝ)) *
                      ((log u+1)*(log u+1)^(M - 1)) := by ring
                _ = (Km+(M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^M := by
                    rw [hpowM]
      have htri := abs_sub_le
        (∑ d ∈ Icc 1 u,(1/(d : ℝ))*(∑ q ∈ Icc 1 (u/d),(tau M q : ℝ)/(q : ℝ)))
        (∑ d ∈ Icc 1 u,(1/(d : ℝ))*((log u - log d)^M/(M.factorial : ℝ)))
        ((log u)^(M+1)/((M+1).factorial : ℝ))
      have hM_sub : M+1 - 1=M := rfl
      rw [hM_sub]
      have hcomb : (Km+(M : ℝ)*log 2/(M.factorial : ℝ))*(log u+1)^M +
          (1/(M.factorial : ℝ))*(log u+1)^M ≤
          (Km+2+((M : ℝ)*log 2+1)/(M.factorial : ℝ))*(log u+1)^M := by
        have hnn : 0≤ (log u+1)^M := by positivity
        nlinarith [show (Km+(M : ℝ)*log 2/(M.factorial : ℝ))+1/(M.factorial : ℝ) =
            Km+((M : ℝ)*log 2+1)/(M.factorial : ℝ) by ring]
      linarith

def aArith (F7 : Form7) : ArithmeticFunction ℝ where
  toFun n := if Squarefree n ∧ 0< omegaD F7 n ∧ 1≤ n then 1/phiG F7 n else 0
  map_zero' := by simp

def mu7Z : ArithmeticFunction ℤ :=
  (ArithmeticFunction.moebius : ArithmeticFunction ℤ)^7

def mu7Div : ArithmeticFunction ℝ where
  toFun n := (mu7Z n : ℝ)/(n : ℝ)
  map_zero' := by simp

def bArith : ArithmeticFunction ℝ where
  toFun n := (tau 7 n : ℝ)/(n : ℝ)
  map_zero' := by simp [tau_zero_right]

def cArith (F7 : Form7) : ArithmeticFunction ℝ := aArith F7*mu7Div

lemma aArith_nonneg (F7 : Form7) (n : ℕ) : 0≤ aArith F7 n := by
  dsimp only [aArith,ArithmeticFunction.coe_mk]
  split_ifs
  · exact div_nonneg zero_le_one (phiG_pos F7 n).le
  · exact le_rfl

lemma aArith_isMult (F7 : Form7) : (aArith F7).IsMultiplicative := by
  refine ⟨by simp [aArith,omegaD_one,phiG_one],fun {m n} hcop => ?_⟩
  by_cases hm : Squarefree m ∧ 0< omegaD F7 m ∧ 1≤ m
  · by_cases hn : Squarefree n ∧ 0< omegaD F7 n ∧ 1≤ n
    · have hmn : Squarefree (m*n) ∧ 0< omegaD F7 (m*n) ∧ 1≤ m*n :=
        ⟨(Nat.squarefree_mul hcop).mpr ⟨hm.1,hn.1⟩,
         by rw [omegaD_mul_of_coprime F7 hcop]; exact Nat.mul_pos hm.2.1 hn.2.1,
         Nat.mul_pos hm.2.2 hn.2.2⟩
      simp only [aArith,ArithmeticFunction.coe_mk,hm,hn,hmn,and_self,↓reduceIte,
        phiG_mul_coprime F7 hcop]
      ring
    · have hmn : ¬ (Squarefree (m*n) ∧ 0< omegaD F7 (m*n) ∧ 1≤ m*n) := by
        rintro ⟨hsf,hom,hpos⟩
        exact hn ⟨hsf.squarefree_of_dvd (dvd_mul_left n m),
          omegaD_pos_of_dvd F7 hom (dvd_mul_left n m) hsf.ne_zero,
          Nat.pos_of_mul_pos_left hpos⟩
      simp [aArith,hm,hn,hmn]
  · have hmn : ¬ (Squarefree (m*n) ∧ 0< omegaD F7 (m*n) ∧ 1≤ m*n) := by
      rintro ⟨hsf,hom,hpos⟩
      exact hm ⟨hsf.squarefree_of_dvd (dvd_mul_right m n),
        omegaD_pos_of_dvd F7 hom (dvd_mul_right m n) hsf.ne_zero,
        Nat.pos_of_mul_pos_right hpos⟩
    simp [aArith,hm,hmn]

lemma isMult_pow {R : Type*} [CommSemiring R] {f : ArithmeticFunction R}
    (hf : f.IsMultiplicative) (k : ℕ) : (f^k).IsMultiplicative := by
  induction k with
  | zero => exact ArithmeticFunction.isMultiplicative_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

lemma mu7Z_isMult : mu7Z.IsMultiplicative :=
  isMult_pow ArithmeticFunction.isMultiplicative_moebius 7

lemma mu7Div_isMult : mu7Div.IsMultiplicative := by
  refine ⟨by simp [mu7Div,mu7Z_isMult.map_one],fun {m n} hcop => ?_⟩
  simp only [mu7Div,ArithmeticFunction.coe_mk,mu7Z_isMult.map_mul_of_coprime hcop,
    Int.cast_mul,Nat.cast_mul]
  ring

lemma cArith_isMult (F7 : Form7) : (cArith F7).IsMultiplicative :=
  (aArith_isMult F7).mul mu7Div_isMult

lemma mu7Div_mul_bArith : mu7Div*bArith=1 := by
  ext n
  by_cases hn0 : n=0
  · subst hn0; simp
  rw [ArithmeticFunction.mul_apply]
  have h1 : ∑ x ∈ n.divisorsAntidiagonal,mu7Div x.1*bArith x.2 =
      ((∑ x ∈ n.divisorsAntidiagonal,mu7Z x.1*((ArithmeticFunction.zeta : ArithmeticFunction ℤ)^7) x.2 : ℤ) : ℝ) /
        (n : ℝ) := by
    rw [Int.cast_sum,sum_div]
    refine sum_congr rfl fun x hx => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hx
    simp only [mu7Div,bArith,ArithmeticFunction.coe_mk,← tau_eq_zeta_pow 7 x.2]
    have hmul : (x.1 : ℝ)*(x.2 : ℝ)=(n : ℝ) := by exact_mod_cast hx.1
    rw [← hmul]
    push_cast
    ring
  rw [h1]
  have hconv : ∑ x ∈ n.divisorsAntidiagonal,
      mu7Z x.1*((ArithmeticFunction.zeta : ArithmeticFunction ℤ)^7) x.2 =
      (1 : ArithmeticFunction ℤ) n := by
    rw [← ArithmeticFunction.mul_apply,mu7Z,← mul_pow,
      ArithmeticFunction.moebius_mul_coe_zeta,one_pow]
  rw [hconv]
  by_cases hn1 : n=1
  · subst hn1; simp
  · simp [hn1]

lemma cArith_mul_bArith (F7 : Form7) : cArith F7*bArith=aArith F7 := by
  rw [cArith,mul_assoc,mu7Div_mul_bArith,mul_one]

lemma moebius_pow_prime_pow (m : ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((ArithmeticFunction.moebius : ArithmeticFunction ℤ)^m) (p^k) =
      (-1 : ℤ)^k*(Nat.choose m k : ℤ) := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [hp.ne_one]
  | succ m ih =>
    rw [pow_succ,ArithmeticFunction.mul_apply]
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b =>
      ((ArithmeticFunction.moebius : ArithmeticFunction ℤ)^m) a*ArithmeticFunction.moebius b)]
    rw [Nat.sum_divisors_prime_pow hp]
    cases k with
    | zero =>
      rw [sum_range_one]
      simp only [pow_zero,Nat.div_one,ArithmeticFunction.moebius_apply_one,mul_one,
        Nat.choose_zero_right,Nat.cast_one]
      exact (isMult_pow ArithmeticFunction.isMultiplicative_moebius m).map_one
    | succ k =>
      have hsub : ∀ i ∈ Finset.range (k+2),
          ((ArithmeticFunction.moebius : ArithmeticFunction ℤ)^m) (p^i) *
            ArithmeticFunction.moebius (p^(k+1)/p^i) =
          if i=k+1 then ((ArithmeticFunction.moebius : ArithmeticFunction ℤ)^m) (p^(k+1))
          else if i=k then -((ArithmeticFunction.moebius : ArithmeticFunction ℤ)^m) (p^k)
          else 0 := by
        intro i hi
        have hi_le : i≤ k+1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
        rw [Nat.pow_div hi_le hp.pos]
        split_ifs with h1 h2
        · subst h1; simp
        · subst h2; simp [ArithmeticFunction.moebius_apply_prime hp]
        · have hge2 : 2≤ k+1 - i := by omega
          have hnsq : ¬ Squarefree (p^(k+1 - i)) := by
            intro hsf
            have hp2 : p*p ∣ p^(k+1 - i) := by
              rw [← sq]; exact pow_dvd_pow p hge2
            exact hp.not_isUnit (hsf p hp2)
          rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq,mul_zero]
      rw [sum_congr rfl hsub]
      have hsplit : Finset.range (k+2) =
          insert (k+1) (insert k ((Finset.range (k+2)).filter (fun i => i< k))) := by
        ext i; simp only [mem_range,mem_insert,mem_filter]; omega
      rw [hsplit,sum_insert (by simp),sum_insert (by simp)]
      have hrest : ∑ i ∈ (Finset.range (k+2)).filter (fun i => i< k),
          (if i=k+1 then ((ArithmeticFunction.moebius : ArithmeticFunction ℤ)^m) (p^(k+1))
           else if i=k then -((ArithmeticFunction.moebius : ArithmeticFunction ℤ)^m) (p^k)
           else 0)=0 := by
        refine sum_eq_zero fun i hi => ?_
        have hlt : i< k := (mem_filter.mp hi).2
        rw [if_neg (by omega),if_neg (by omega)]
      rw [hrest,add_zero,if_pos rfl,if_neg (by omega),if_pos rfl,ih (k+1),ih k,
        Nat.choose_succ_succ]
      push_cast
      ring

lemma cArith_prime_pow (F7 : Form7) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cArith F7 (p^k) =
      if k=0 then 1
      else (-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k +
        aArith F7 p*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1)) := by
  cases k with
  | zero => simp [(cArith_isMult F7).map_one]
  | succ k =>
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    rw [cArith,ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (f := fun a b => aArith F7 a*mu7Div b),
      Nat.sum_divisors_prime_pow hp]
    have hsplit : Finset.range (k+2) =
        insert 0 (insert 1 ((Finset.range (k+2)).filter (fun i => 2≤ i))) := by
      ext i; simp only [mem_range,mem_insert,mem_filter]; omega
    rw [hsplit,sum_insert (by simp),sum_insert (by simp)]
    have hrest : ∑ i ∈ (Finset.range (k+2)).filter (fun i => 2≤ i),
        aArith F7 (p^i)*mu7Div (p^(k+1)/p^i)=0 := by
      refine sum_eq_zero fun i hi => ?_
      have hi2 : 2≤ i := (mem_filter.mp hi).2
      have hnsq : ¬ Squarefree (p^i) := by
        intro hsf
        exact hp.not_isUnit (hsf p (by rw [← sq]; exact pow_dvd_pow p hi2))
      simp [aArith,hnsq]
    rw [hrest,add_zero]
    have ha0 : aArith F7 (p^0)=1 := by simp [aArith,omegaD_one,phiG_one]
    rw [ha0,one_mul,pow_zero,Nat.div_one,pow_one,pow_succ,Nat.mul_div_cancel _ hp.pos,← pow_succ]
    simp only [mu7Div,ArithmeticFunction.coe_mk,mu7Z,moebius_pow_prime_pow 7 hp]
    push_cast
    ring

lemma cArith_prime_pow_eq_zero (F7 : Form7) {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 9≤ k) :
    cArith F7 (p^k)=0 := by
  rw [cArith_prime_pow F7 hp k,if_neg (by omega)]
  have h1 : Nat.choose 7 k=0 := Nat.choose_eq_zero_of_lt (by omega)
  have h2 : Nat.choose 7 (k - 1)=0 := Nat.choose_eq_zero_of_lt (by omega)
  simp [h1,h2]

lemma sum_cArith_prime_pows (F7 : Form7) {p : ℕ} (hp : p.Prime) :
    ∑ k ∈ Finset.range 9,cArith F7 (p^k) =
      (1+aArith F7 p)*(1 - 1/(p : ℝ))^7 := by
  have hbin : (1 - 1/(p : ℝ))^7 =
      ∑ k ∈ Finset.range 8,(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k := by
    rw [sub_eq_add_neg,add_comm,add_pow]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow,mul_one,neg_pow,one_div_pow]
    ring
  rw [hbin,add_mul,one_mul,Finset.mul_sum,sum_range_succ']
  rw [pow_zero,(cArith_isMult F7).map_one]
  have hterm : ∀ k ∈ Finset.range 8,
      cArith F7 (p^(k+1)) =
        (-1 : ℝ)^(k+1)*(Nat.choose 7 (k+1) : ℝ)/(p : ℝ)^(k+1) +
        aArith F7 p*((-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k) := by
    intro k _
    rw [cArith_prime_pow F7 hp (k+1)]
    simp
  rw [sum_congr rfl hterm,sum_add_distrib]
  have hlhs_shift : ∑ k ∈ Finset.range 8,
      (-1 : ℝ)^(k+1)*(Nat.choose 7 (k+1) : ℝ)/(p : ℝ)^(k+1)+1 =
      ∑ k ∈ Finset.range 8,(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k := by
    rw [sum_range_succ,show Nat.choose 7 8=0 by decide]
    simp only [Nat.cast_zero,mul_zero,zero_div,add_zero]
    conv_rhs => rw [sum_range_succ']
    simp
  linarith

lemma aArith_prime_of_omegaP_seven (F7 : Form7) {p : ℕ} (hp : p.Prime)
    (hp60 : 60< p) (hom : omegaP F7 p=7) :
    aArith F7 p=7/((p : ℝ) - 7) := by
  have homD : 0< omegaD F7 p := by rw [omegaD_prime F7 hp,hom]; norm_num
  have hphi : phiG F7 p=((p : ℝ) - 7)/7 := by
    rw [phiG_prime F7 hp (by omega),hom]; norm_num
  simp only [aArith,ArithmeticFunction.coe_mk,hp.squarefree,homD,hp.one_le,and_self,
    ↓reduceIte,hphi]
  have hp60r : (60 : ℝ)< p := by exact_mod_cast hp60
  field_simp [show ((p : ℝ) - 7) ≠ 0 by linarith]

lemma cArith_prime_rpow_bound_of_omegaP_seven (F7 : Form7) {p : ℕ} (hp : p.Prime)
    (hp60 : 60< p) (hom : omegaP F7 p=7) :
    ∑ k ∈ Icc 1 8,|cArith F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4) ≤
      50000/(p : ℝ)^((3 : ℝ)/2) := by
  have hp_pos : (0 : ℝ)< p := by exact_mod_cast hp.pos
  have hp60r : (60 : ℝ)≤ p := by exact_mod_cast hp60.le
  have ha_eq := aArith_prime_of_omegaP_seven F7 hp hp60 hom
  have hp7_ge : (p : ℝ)/2≤ (p : ℝ) - 7 := by linarith
  have hp7_pos : (0 : ℝ)< (p : ℝ) - 7 := by linarith
  have hsplit : Icc 1 8=insert 1 (Icc 2 8) := by
    ext k; simp only [mem_Icc,mem_insert]; omega
  rw [hsplit,sum_insert (by simp)]
  have hk1 : |cArith F7 (p^1)| * ((p^1 : ℕ) : ℝ)^((1 : ℝ)/4) ≤
      98/(p : ℝ)^((3 : ℝ)/2) := by
    rw [cArith_prime_pow F7 hp 1,if_neg one_ne_zero,ha_eq]
    simp only [Nat.sub_self,pow_zero,pow_one,Nat.choose_one_right,Nat.choose_zero_right,
      Nat.cast_ofNat,Nat.cast_one,mul_one,div_one]
    have heq : (-1 : ℝ)*7/(p : ℝ)+7/((p : ℝ) - 7)=49/((p : ℝ)*((p : ℝ) - 7)) := by
      field_simp; ring
    rw [heq,abs_of_pos (by positivity)]
    have h1 : 49/((p : ℝ)*((p : ℝ) - 7))≤ 98/(p : ℝ)^(2 : ℕ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hrpow : (p : ℝ)^((1 : ℝ)/4)/(p : ℝ)^(2 : ℕ)≤ 1/(p : ℝ)^((3 : ℝ)/2) := by
      rw [← rpow_natCast (p : ℝ) 2,div_le_div_iff₀ (rpow_pos_of_pos hp_pos _)
        (rpow_pos_of_pos hp_pos _),one_mul,← rpow_add hp_pos]
      exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc 49/((p : ℝ)*((p : ℝ) - 7))*(p : ℝ)^((1 : ℝ)/4)
        ≤ 98/(p : ℝ)^(2 : ℕ)*(p : ℝ)^((1 : ℝ)/4) := by gcongr
      _ = 98*((p : ℝ)^((1 : ℝ)/4)/(p : ℝ)^(2 : ℕ)) := by ring
      _ ≤ 98*(1/(p : ℝ)^((3 : ℝ)/2)) := by gcongr
      _ = 98/(p : ℝ)^((3 : ℝ)/2) := by ring
  have hk28 : ∑ k ∈ Icc 2 8,|cArith F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4) ≤
      ∑ _k ∈ Icc 2 8,(5000/(p : ℝ)^((3 : ℝ)/2)) := by
    apply sum_le_sum
    intro k hk
    have hk2 : 2≤ k := (mem_Icc.mp hk).1
    have hch1 : (Nat.choose 7 k : ℝ)≤ 128 := by
      have : Nat.choose 7 k≤ 2^7 := Nat.choose_le_two_pow 7 k
      exact_mod_cast this
    have hch2 : (Nat.choose 7 (k - 1) : ℝ)≤ 128 := by
      have : Nat.choose 7 (k - 1)≤ 2^7 := Nat.choose_le_two_pow 7 (k - 1)
      exact_mod_cast this
    rw [cArith_prime_pow F7 hp k,if_neg (by omega),ha_eq]
    have habs : |(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k +
        7/((p : ℝ) - 7)*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))| ≤
        5000/(p : ℝ)^k := by
      have htri := abs_add_le
        ((-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k)
        (7/((p : ℝ) - 7)*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1)))
      have ht1 : |(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k| ≤ 128/(p : ℝ)^k := by
        rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (pow_pos hp_pos k)]
        exact div_le_div_of_nonneg_right hch1 (pow_nonneg hp_pos.le k)
      have ht2 : |7/((p : ℝ) - 7)*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))| ≤
          1792/(p : ℝ)^k := by
        rw [abs_mul,abs_of_pos (by positivity : (0 : ℝ)< 7/((p : ℝ) - 7)),
          abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (pow_pos hp_pos (k - 1))]
        have h7p : 7/((p : ℝ) - 7)≤ 14/(p : ℝ) := by
          rw [div_le_div_iff₀ hp7_pos hp_pos]; linarith
        have hpow_k : (p : ℝ)*(p : ℝ)^(k - 1)=(p : ℝ)^k := by
          rw [← pow_succ',Nat.sub_add_cancel (by omega)]
        calc 7/((p : ℝ) - 7)*((Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))
            ≤ (14/(p : ℝ))*(128/(p : ℝ)^(k - 1)) := by gcongr
          _ = 1792/((p : ℝ)*(p : ℝ)^(k - 1)) := by ring
          _ = 1792/(p : ℝ)^k := by rw [hpow_k]
      have h5000 : 128/(p : ℝ)^k+1792/(p : ℝ)^k≤ 5000/(p : ℝ)^k := by
        rw [← add_div]; apply div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hp_pos.le k)
      linarith
    have hrpow_k : ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)/(p : ℝ)^k≤ 1/(p : ℝ)^((3 : ℝ)/2) := by
      push_cast
      rw [← rpow_natCast (p : ℝ) k,← rpow_mul hp_pos.le,
        div_le_div_iff₀ (rpow_pos_of_pos hp_pos _) (rpow_pos_of_pos hp_pos _),
        one_mul,← rpow_add hp_pos]
      apply rpow_le_rpow_of_exponent_le (by linarith)
      have hk2r : (2 : ℝ)≤ k := by exact_mod_cast hk2
      linarith
    calc |(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k +
            7/((p : ℝ) - 7)*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))| *
            ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)
        ≤ (5000/(p : ℝ)^k)*((p^k : ℕ) : ℝ)^((1 : ℝ)/4) := by gcongr
      _ = 5000*(((p^k : ℕ) : ℝ)^((1 : ℝ)/4)/(p : ℝ)^k) := by ring
      _ ≤ 5000*(1/(p : ℝ)^((3 : ℝ)/2)) := by gcongr
      _ = 5000/(p : ℝ)^((3 : ℝ)/2) := by ring
  have hcard : (Icc 2 8).card=7 := by decide
  rw [sum_const,hcard,nsmul_eq_mul] at hk28
  have hden : (0 : ℝ)< (p : ℝ)^((3 : ℝ)/2) := rpow_pos_of_pos hp_pos _
  have h98 : 98/(p : ℝ)^((3 : ℝ)/2)+7*(5000/(p : ℝ)^((3 : ℝ)/2)) ≤
      50000/(p : ℝ)^((3 : ℝ)/2) := by
    have : 98/(p : ℝ)^((3 : ℝ)/2)+7*(5000/(p : ℝ)^((3 : ℝ)/2)) =
        35098/(p : ℝ)^((3 : ℝ)/2) := by ring
    rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hden.le
  linarith
lemma cArith_eq_prod_primeFactors (F7 : Form7) {d : ℕ} (hd : 1≤ d) :
    cArith F7 d=∏ p ∈ d.primeFactors,cArith F7 (p^(d.factorization p)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd1 : d=1
    · subst hd1; simp [(cArith_isMult F7).map_one]
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd1
    let e := d.factorization p
    have he_pos : 0< e := hp.factorization_pos_of_dvd (by omega) hpd
    let m := d/p^e
    have hpe_dvd : p^e ∣ d := Nat.ordProj_dvd d p
    have hd_eq : d=p^e*m := (Nat.mul_div_cancel' hpe_dvd).symm
    have hnd : ¬ p ∣ m := by
      intro hpm
      have hpe1 : p^(e+1) ∣ d := by
        rw [hd_eq,pow_succ]; exact mul_dvd_mul_left (p^e) hpm
      have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
      omega
    have hcop : Nat.Coprime (p^e) m := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
    have hm_pos : 1≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpe_dvd) (pow_pos hp.pos e)
    have hm_lt : m< d := by
      have hpe_gt1 : 1< p^e := one_lt_pow₀ hp.one_lt he_pos.ne'
      nlinarith
    rw [hd_eq,(cArith_isMult F7).map_mul_of_coprime hcop,ih m hm_lt hm_pos]
    rw [hcop.primeFactors_mul,prod_union hcop.disjoint_primeFactors]
    have hpf_pe : (p^e).primeFactors={p} := Nat.primeFactors_pow p he_pos.ne' ▸ hp.primeFactors
    rw [hpf_pe,prod_singleton]
    have hfac_p : (p^e*m).factorization p=e := by
      rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega),Finsupp.add_apply,
        hp.factorization_pow,Finsupp.single_eq_same]
      have h0 : m.factorization p=0 := Nat.factorization_eq_zero_of_not_dvd hnd
      omega
    rw [hfac_p]
    congr 1
    refine prod_congr rfl fun q hq => ?_
    have hqp : q ≠ p := fun heq => hnd (heq ▸ Nat.dvd_of_mem_primeFactors hq)
    have hfac_q : (p^e*m).factorization q=m.factorization q := by
      rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) (by omega),Finsupp.add_apply,
        hp.factorization_pow,Finsupp.single_eq_of_ne hqp,zero_add]
    rw [hfac_q]

def smoothNine (N : ℕ) : Finset ℕ :=
  (Icc 1 ((∏ p ∈ Nat.primesLE N,p)^8)).filter
    (fun d => (∀ p ∈ d.primeFactors,p≤ N) ∧ (∀ p ∈ d.primeFactors,d.factorization p≤ 8))

lemma mem_smoothNine_iff {N d : ℕ} :
    d ∈ smoothNine N ↔ 1≤ d ∧ (∀ p ∈ d.primeFactors,p≤ N ∧ d.factorization p≤ 8) := by
  simp only [smoothNine,mem_filter,mem_Icc]
  constructor
  · rintro ⟨⟨hd1,_⟩,h1,h2⟩
    exact ⟨hd1,fun p hp => ⟨h1 p hp,h2 p hp⟩⟩
  · rintro ⟨hd1,h⟩
    refine ⟨⟨hd1,?_⟩,fun p hp => (h p hp).1,fun p hp => (h p hp).2⟩
    have hd_prod : d=∏ p ∈ d.primeFactors,p^(d.factorization p) :=
      (Nat.prod_factorization_pow_eq_self (by omega)).symm
    have hsub : d.primeFactors ⊆ Nat.primesLE N := fun p hp =>
      Nat.mem_primesLE.mpr ⟨(h p hp).1,Nat.prime_of_mem_primeFactors hp⟩
    calc d=∏ p ∈ d.primeFactors,p^(d.factorization p) := hd_prod
      _ ≤ ∏ p ∈ d.primeFactors,p^8 :=
          prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
            Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos (h p hp).2
      _ = (∏ p ∈ d.primeFactors,p)^8 := prod_pow _ _ _
      _ ≤ (∏ p ∈ Nat.primesLE N,p)^8 := Nat.pow_le_pow_left
          (prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
            (Nat.mem_primesLE.mp hp).2.one_le) 8

lemma sum_smoothNine_eq_prod (N : ℕ) (f : ℕ → ℝ) (hf1 : f 1=1)
    (hf_mul : ∀ a b,Nat.Coprime a b → f (a*b)=f a*f b) :
    ∑ d ∈ smoothNine N,f d=∏ p ∈ Nat.primesLE N,∑ k ∈ Finset.range 9,f (p^k) := by
  suffices hgen : ∀ (S : Finset ℕ),(∀ p ∈ S,p.Prime) →
      ∑ d ∈ (Icc 1 ((∏ p ∈ S,p)^8)).filter
        (fun d => (∀ p ∈ d.primeFactors,p ∈ S ∧ d.factorization p≤ 8)),f d =
      ∏ p ∈ S,∑ k ∈ Finset.range 9,f (p^k) by
    have hS : ∀ p ∈ Nat.primesLE N,p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
    have hset : smoothNine N=(Icc 1 ((∏ p ∈ Nat.primesLE N,p)^8)).filter
        (fun d => (∀ p ∈ d.primeFactors,p ∈ Nat.primesLE N ∧ d.factorization p≤ 8)) := by
      ext d
      simp only [smoothNine,mem_filter,Nat.mem_primesLE]
      constructor
      · rintro ⟨hd,h1,h2⟩
        exact ⟨hd,fun p hp => ⟨⟨h1 p hp,Nat.prime_of_mem_primeFactors hp⟩,h2 p hp⟩⟩
      · rintro ⟨hd,h⟩
        exact ⟨hd,fun p hp => (h p hp).1.1,fun p hp => (h p hp).2⟩
    rw [hset]
    exact hgen (Nat.primesLE N) hS
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    have hset : (Icc 1 ((∏ p ∈ (∅ : Finset ℕ),p)^8)).filter
        (fun d => (∀ p ∈ d.primeFactors,p ∈ (∅ : Finset ℕ) ∧ d.factorization p≤ 8))={1} := by
      ext d
      simp only [prod_empty,one_pow,mem_filter,mem_Icc,
        notMem_empty,false_and,imp_false,mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; simp
    rw [hset,sum_singleton,prod_empty,hf1]
  | @insert p S hpS ih =>
    intro hall
    have hp : p.Prime := hall p (mem_insert_self p S)
    have hS : ∀ q ∈ S,q.Prime := fun q hq => hall q (mem_insert_of_mem hq)
    conv_rhs => rw [prod_insert hpS,← ih hS]
    rw [sum_mul_sum,← sum_product']
    symm
    apply sum_bij (fun km _ => p^km.1*km.2)
    · intro km hkm
      rw [mem_product,mem_range,mem_filter,mem_Icc] at hkm
      obtain ⟨hk,⟨hm1,_⟩,hm_pf⟩ := hkm
      have hm_ndvd : ¬ p ∣ km.2 := fun hd =>
        hpS (hm_pf p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)).1
      have hcop : Nat.Coprime (p^km.1) km.2 := (hp.coprime_iff_not_dvd.mpr hm_ndvd).pow_left km.1
      have hd_pos : 1≤ p^km.1*km.2 := Nat.mul_pos (pow_pos hp.pos _) hm1
      have hpf_all : ∀ q ∈ (p^km.1*km.2).primeFactors,
          q ∈ insert p S ∧ (p^km.1*km.2).factorization q≤ 8 := by
        intro q hq
        rw [hcop.primeFactors_mul,mem_union] at hq
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega),Finsupp.add_apply,
          hp.factorization_pow]
        rcases hq with hq1 | hq2
        · have hqp : q=p := by
            have hd := Nat.dvd_of_mem_primeFactors hq1
            exact ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq1) hp).mp
              (Nat.Prime.dvd_of_dvd_pow (Nat.prime_of_mem_primeFactors hq1) hd))
          subst hqp
          have h0 : km.2.factorization q=0 := Nat.factorization_eq_zero_of_not_dvd hm_ndvd
          simp only [mem_insert_self,Finsupp.single_eq_same,h0,add_zero,true_and]
          omega
        · have hqp : q ≠ p := fun h => hpS (h ▸ (hm_pf q hq2).1)
          simp only [Finsupp.single_eq_of_ne hqp,zero_add]
          exact ⟨mem_insert_of_mem (hm_pf q hq2).1,(hm_pf q hq2).2⟩
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos,?_⟩,hpf_all⟩
      have hd_prod : p^km.1*km.2 =
          ∏ q ∈ (p^km.1*km.2).primeFactors,q^((p^km.1*km.2).factorization q) :=
        (Nat.prod_factorization_pow_eq_self (by omega)).symm
      calc p^km.1*km.2=∏ q ∈ (p^km.1*km.2).primeFactors,
              q^((p^km.1*km.2).factorization q) := hd_prod
        _ ≤ ∏ q ∈ (p^km.1*km.2).primeFactors,q^8 :=
            prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq =>
              Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hpf_all q hq).2
        _ = (∏ q ∈ (p^km.1*km.2).primeFactors,q)^8 := prod_pow _ _ _
        _ ≤ (∏ q ∈ insert p S,q)^8 := Nat.pow_le_pow_left
            (prod_le_prod_of_subset_of_one_le'
              (fun q hq => (hpf_all q hq).1) fun q hq _ => (hall q hq).one_le) 8
    · intro a ha b hb heq
      rw [mem_product,mem_range,mem_filter,mem_Icc] at ha hb
      have ha_nd : ¬ p ∣ a.2 := fun hd =>
        hpS (ha.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)).1
      have hb_nd : ¬ p ∣ b.2 := fun hd =>
        hpS (hb.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)).1
      have hfac_eq := congrArg (fun x => x.factorization p) heq
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega),
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (by omega),
        Finsupp.add_apply,Finsupp.add_apply,hp.factorization_pow,hp.factorization_pow,
        Finsupp.single_eq_same,Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd ha_nd,
        Nat.factorization_eq_zero_of_not_dvd hb_nd] at hfac_eq
      have h1 : a.1=b.1 := by omega
      have h2 : a.2=b.2 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) (h1 ▸ heq)
      exact Prod.ext h1 h2
    · intro d hd
      rw [mem_filter,mem_Icc] at hd
      obtain ⟨⟨hd1,_⟩,hd_pf⟩ := hd
      let k := d.factorization p
      let m := d/p^k
      have hpk_dvd : p^k ∣ d := Nat.ordProj_dvd d p
      have hk_lt : k< 9 := by
        by_cases hpd : p ∣ d
        · have := (hd_pf p (Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩)).2; omega
        · have : k=0 := Nat.factorization_eq_zero_of_not_dvd hpd; omega
      have hm_pos : 1≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpk_dvd) (pow_pos hp.pos k)
      have hm_nd : ¬ p ∣ m := by
        intro hpm
        have hpk1 : p^(k+1) ∣ d := by
          rw [← Nat.mul_div_cancel' hpk_dvd,pow_succ]; exact mul_dvd_mul_left (p^k) hpm
        have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpk1
        omega
      have hm_pf : ∀ q ∈ m.primeFactors,q ∈ S ∧ m.factorization q≤ 8 := by
        intro q hq
        have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
        have hqd : q ∣ d := hqm.trans (Nat.div_dvd_of_dvd hpk_dvd)
        have hqp : q ≠ p := fun h => hm_nd (h ▸ hqm)
        have hq_d := hd_pf q (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,hqd,by omega⟩)
        have hqS : q ∈ S := (mem_insert.mp hq_d.1).resolve_left hqp
        have hfac_le : m.factorization q≤ d.factorization q :=
          Nat.factorization_le_iff_dvd (by omega) (by omega) |>.mpr (Nat.div_dvd_of_dvd hpk_dvd) q
        exact ⟨hqS,hfac_le.trans hq_d.2⟩
      have hm_le : m≤ (∏ q ∈ S,q)^8 := by
        have hm_prod : m=∏ q ∈ m.primeFactors,q^(m.factorization q) :=
          (Nat.prod_factorization_pow_eq_self (by omega)).symm
        calc m=∏ q ∈ m.primeFactors,q^(m.factorization q) := hm_prod
          _ ≤ ∏ q ∈ m.primeFactors,q^8 :=
              prod_le_prod (fun _ _ => Nat.zero_le _) fun q hq =>
                Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hq).pos (hm_pf q hq).2
          _ = (∏ q ∈ m.primeFactors,q)^8 := prod_pow _ _ _
          _ ≤ (∏ q ∈ S,q)^8 := Nat.pow_le_pow_left
              (prod_le_prod_of_subset_of_one_le'
                (fun q hq => (hm_pf q hq).1) fun q hq _ => (hS q hq).one_le) 8
      refine ⟨(k,m),mem_product.mpr ⟨mem_range.mpr hk_lt,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hm_pos,hm_le⟩,hm_pf⟩⟩,
        Nat.mul_div_cancel' hpk_dvd⟩
    · intro km hkm
      rw [mem_product,mem_range,mem_filter,mem_Icc] at hkm
      have hm_nd : ¬ p ∣ km.2 := fun hd =>
        hpS (hkm.2.2 p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)).1
      exact (hf_mul (p^km.1) km.2 ((hp.coprime_iff_not_dvd.mpr hm_nd).pow_left km.1)).symm

def C_exp_tail : ℝ :=
  exp (∑' m : ℕ,(50000 : ℝ)/(m : ℝ)^((3 : ℝ)/2))

lemma C_exp_tail_pos : 0< C_exp_tail := exp_pos _

lemma summable_tail_32 :
    Summable (fun m : ℕ => (50000 : ℝ)/(m : ℝ)^((3 : ℝ)/2)) := by
  have h := (Real.summable_one_div_nat_rpow.mpr (show (1 : ℝ)< (3 : ℝ)/2 by norm_num)).mul_left (50000 : ℝ)
  have heq : (fun m : ℕ => (50000 : ℝ)/(m : ℝ)^((3 : ℝ)/2)) =
      (fun m : ℕ => (50000 : ℝ)*(1/(m : ℝ)^((3 : ℝ)/2))) := by
    ext m; ring
  rw [heq]; exact h

set_option maxHeartbeats 500000 in
lemma summable_abs_cArith_rpow_Sbad (F7 : Form7) (Sbad : Finset ℕ)
    (hS_60 : Nat.primesLE 60 ⊆ Sbad)
    (hS_7 : ∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP F7 p=7) :
    Summable (fun d : ℕ => |cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)) ∧
    ∑' d : ℕ,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4) ≤
      (∏ p ∈ Sbad,∑ k ∈ Finset.range 9,|cArith F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)) *
        C_exp_tail := by
  let w : ℕ → ℝ := fun d => |cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)
  have hw_nn : ∀ d,0≤ w d := fun d => by dsimp [w]; positivity
  have hw1 : w 1=1 := by simp [w,(cArith_isMult F7).map_one]
  have hw_mul : ∀ a b,Nat.Coprime a b → w (a*b)=w a*w b := by
    intro a b hab
    simp only [w,(cArith_isMult F7).map_mul_of_coprime hab,abs_mul,Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
    ring
  let M_S : ℝ := ∏ p ∈ Sbad,∑ k ∈ Finset.range 9,w (p^k)
  let B : ℝ := M_S*C_exp_tail
  have hbound : ∀ N : ℕ,∑ d ∈ Finset.range N,w d≤ B := by
    intro N
    have hsub : ∑ d ∈ Finset.range N,w d≤ ∑ d ∈ smoothNine N,w d := by
      have hfilt : ∑ d ∈ Finset.range N,w d =
          ∑ d ∈ (Finset.range N).filter (fun d => d ∈ smoothNine N),w d := by
        symm
        apply sum_subset (filter_subset _ _)
        intro d hd hnot
        rw [mem_filter] at hnot
        have hnotS : d ∉ smoothNine N := fun h => hnot ⟨hd,h⟩
        by_cases hd0 : d=0
        · subst hd0; simp [w]
        have hd1 : 1≤ d := by omega
        have hlt : d< N := mem_range.mp hd
        have hex : ∃ p ∈ d.primeFactors,9≤ d.factorization p := by
          by_contra! hall
          apply hnotS
          rw [mem_smoothNine_iff]
          refine ⟨hd1,fun p hp => ⟨?_,by have := hall p hp; omega⟩⟩
          exact (Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)).trans hlt.le
        obtain ⟨p,hp,hge9⟩ := hex
        have hc0 : cArith F7 d=0 := by
          rw [cArith_eq_prod_primeFactors F7 hd1]
          exact prod_eq_zero hp (cArith_prime_pow_eq_zero F7 (Nat.prime_of_mem_primeFactors hp) hge9)
        simp [w,hc0]
      rw [hfilt]
      exact sum_le_sum_of_subset_of_nonneg (fun d hd => (mem_filter.mp hd).2)
        fun d _ _ => hw_nn d
    rw [sum_smoothNine_eq_prod N w hw1 hw_mul] at hsub
    refine hsub.trans ?_
    have hsplit : ∏ p ∈ Nat.primesLE N,∑ k ∈ Finset.range 9,w (p^k) =
        (∏ p ∈ (Nat.primesLE N).filter (· ∈ Sbad),∑ k ∈ Finset.range 9,w (p^k)) *
        (∏ p ∈ (Nat.primesLE N).filter (fun p => p ∉ Sbad),∑ k ∈ Finset.range 9,w (p^k)) :=
      (prod_filter_mul_prod_filter_not (Nat.primesLE N) (· ∈ Sbad) _).symm
    rw [hsplit]
    have hterm_ge1 : ∀ p : ℕ,1≤ ∑ k ∈ Finset.range 9,w (p^k) := by
      intro p
      have h0 : 0 ∈ Finset.range 9 := mem_range.mpr (by omega)
      calc (1 : ℝ)=w (p^0) := by simp [hw1]
        _ ≤ ∑ k ∈ Finset.range 9,w (p^k) := single_le_sum (fun k _ => hw_nn _) h0
    have hsmall : ∏ p ∈ (Nat.primesLE N).filter (· ∈ Sbad),∑ k ∈ Finset.range 9,w (p^k)≤ M_S := by
      have hsubS : (Nat.primesLE N).filter (· ∈ Sbad) ⊆ Sbad := fun p hp => (mem_filter.mp hp).2
      have hMS_eq : M_S=(∏ p ∈ (Nat.primesLE N).filter (· ∈ Sbad),∑ k ∈ Finset.range 9,w (p^k)) *
          (∏ p ∈ Sbad \ (Nat.primesLE N).filter (· ∈ Sbad),∑ k ∈ Finset.range 9,w (p^k)) :=
        (prod_sdiff hsubS).symm.trans (mul_comm _ _)
      have hrest_ge1 : 1≤ ∏ p ∈ Sbad \ (Nat.primesLE N).filter (· ∈ Sbad),
          ∑ k ∈ Finset.range 9,w (p^k) :=
        one_le_prod fun p _ => hterm_ge1 p
      have hnn_lhs : 0≤ ∏ p ∈ (Nat.primesLE N).filter (· ∈ Sbad),∑ k ∈ Finset.range 9,w (p^k) :=
        prod_nonneg fun p _ => le_trans zero_le_one (hterm_ge1 p)
      nlinarith
    have hlarge : ∏ p ∈ (Nat.primesLE N).filter (fun p => p ∉ Sbad),∑ k ∈ Finset.range 9,w (p^k) ≤
        C_exp_tail := by
      calc ∏ p ∈ (Nat.primesLE N).filter (fun p => p ∉ Sbad),∑ k ∈ Finset.range 9,w (p^k)
          ≤ ∏ p ∈ (Nat.primesLE N).filter (fun p => p ∉ Sbad),
              exp ((50000 : ℝ)/(p : ℝ)^((3 : ℝ)/2)) := by
            apply prod_le_prod (fun p _ => le_trans zero_le_one (hterm_ge1 p))
            intro p hp
            obtain ⟨hpN,hpS⟩ := mem_filter.mp hp
            have hprime := (Nat.mem_primesLE.mp hpN).2
            have hp60 : 60< p := by
              by_contra! hle
              exact hpS (hS_60 (Nat.mem_primesLE.mpr ⟨hle,hprime⟩))
            have h0 : Finset.range 9=insert 0 (Icc 1 8) := by
              ext k; simp only [mem_range,mem_insert,mem_Icc]; omega
            rw [h0,sum_insert (by simp),pow_zero,hw1]
            have hbound := cArith_prime_rpow_bound_of_omegaP_seven F7 hprime hp60 (hS_7 p hprime hpS)
            have hexp := add_one_le_exp ((50000 : ℝ)/(p : ℝ)^((3 : ℝ)/2))
            dsimp only [w]
            linarith
        _ = exp (∑ p ∈ (Nat.primesLE N).filter (fun p => p ∉ Sbad),
              (50000 : ℝ)/(p : ℝ)^((3 : ℝ)/2)) := (exp_sum _ _).symm
        _ ≤ C_exp_tail :=
            exp_le_exp.mpr (summable_tail_32.sum_le_tsum _ fun m _ =>
              div_nonneg (by norm_num) (rpow_nonneg (Nat.cast_nonneg m) _))
    have hMS_nn : 0≤ M_S := prod_nonneg fun p _ => le_trans zero_le_one (hterm_ge1 p)
    exact mul_le_mul hsmall hlarge
      (prod_nonneg fun p _ => le_trans zero_le_one (hterm_ge1 p)) hMS_nn
  have hsum : Summable w := summable_of_sum_range_le hw_nn (c := B) hbound
  refine ⟨hsum,?_⟩
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hbound)

lemma summable_abs_cArith_rpow (F7 : Form7) :
    Summable (fun d : ℕ => |cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)) := by
  refine (summable_abs_cArith_rpow_Sbad F7 (Nat.primesLE (P0 F7)) ?_ ?_).1
  · intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (P0_ge_60 F7),hp.2⟩
  · intro p hp hnot
    have hpP0 : P0 F7< p := by
      by_contra! hle
      exact hnot (Nat.mem_primesLE.mpr ⟨hle,hp⟩)
    exact omegaP_eq_seven F7 hp hpP0

lemma summable_abs_cArith (F7 : Form7) : Summable (fun d : ℕ => |cArith F7 d|) := by
  refine Summable.of_nonneg_of_le (fun d => abs_nonneg _) (fun d => ?_) (summable_abs_cArith_rpow F7)
  by_cases hd0 : d=0
  · subst hd0; simp
  have hd1 : (1 : ℝ)≤ d := by exact_mod_cast (show 1≤ d by omega)
  have hr : (1 : ℝ)≤ (d : ℝ)^((1 : ℝ)/4) := one_le_rpow hd1 (by norm_num)
  nlinarith [abs_nonneg (cArith F7 d)]

lemma summable_cArith (F7 : Form7) : Summable (fun d : ℕ => cArith F7 d) :=
  (summable_abs_cArith F7).of_abs

lemma abs_tsum_le {f : ℕ → ℝ} (hf : Summable (fun d => |f d|)) :
    |∑' d : ℕ,f d| ≤ ∑' d : ℕ,|f d| := by
  have hfn : Summable (fun d => ‖f d‖) := by simpa only [Real.norm_eq_abs] using hf
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hfn

set_option maxHeartbeats 700000 in
lemma tsum_cArith_bounds_Sbad (F7 : Form7) (Sbad : Finset ℕ)
    (hS_prime : ∀ p ∈ Sbad,p.Prime) (hS_60 : Nat.primesLE 60 ⊆ Sbad)
    (hS_7 : ∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP F7 p=7) :
    let cS : ℝ := ∏ p ∈ Sbad,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7)
    0< cS ∧ cS≤ ∑' d : ℕ,cArith F7 d ∧ ∑' d : ℕ,cArith F7 d≤ cS*C_exp_tail := by
  dsimp only
  let cS : ℝ := ∏ p ∈ Sbad,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7)
  have hcS_pos : 0< cS := by
    apply prod_pos
    intro p hp
    have hprime := hS_prime p hp
    have hp2 : (2 : ℝ)≤ p := by exact_mod_cast hprime.two_le
    have h1 : 0< 1+aArith F7 p := by linarith [aArith_nonneg F7 p]
    have h2 : 0< 1 - 1/(p : ℝ) := by
      have : 1/(p : ℝ)≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    exact mul_pos h1 (pow_pos h2 7)
  let NS := Sbad.sup id+1
  have hS_sub : ∀ N : ℕ,NS≤ N → Sbad ⊆ Nat.primesLE N := by
    intro N hN p hp
    have hle : p≤ Sbad.sup id := le_sup (f := id) hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (by omega),hS_prime p hp⟩
  have hbounds_N : ∀ N : ℕ,NS≤ N →
      cS≤ ∑ d ∈ smoothNine N,cArith F7 d ∧
      ∑ d ∈ smoothNine N,cArith F7 d≤ cS*C_exp_tail := by
    intro N hN
    rw [sum_smoothNine_eq_prod N (fun d => cArith F7 d) (cArith_isMult F7).map_one
      (fun a b hab => (cArith_isMult F7).map_mul_of_coprime hab)]
    have hcongr : ∏ p ∈ Nat.primesLE N,∑ k ∈ Finset.range 9,cArith F7 (p^k) =
        ∏ p ∈ Nat.primesLE N,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7) :=
      prod_congr rfl fun p hp => sum_cArith_prime_pows F7 (Nat.mem_primesLE.mp hp).2
    rw [hcongr]
    have hsplit_N : ∏ p ∈ Nat.primesLE N,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7) =
        cS*∏ p ∈ Nat.primesLE N \ Sbad,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7) :=
      (prod_sdiff (hS_sub N hN)).symm.trans (mul_comm _ _)
    rw [hsplit_N]
    have hfac_ge1 : ∀ p ∈ Nat.primesLE N \ Sbad,
        1≤ (1+aArith F7 p)*(1 - 1/(p : ℝ))^7 := by
      intro p hp
      obtain ⟨hpN,hnotS⟩ := Finset.mem_sdiff.mp hp
      have hprime := (Nat.mem_primesLE.mp hpN).2
      have hp60 : 60< p := by
        by_contra! hle
        exact hnotS (hS_60 (Nat.mem_primesLE.mpr ⟨hle,hprime⟩))
      have hp_pos : (0 : ℝ)< p := by exact_mod_cast hprime.pos
      have hp60r : (60 : ℝ)≤ p := by exact_mod_cast hp60.le
      have hp7_pos : (0 : ℝ)< (p : ℝ) - 7 := by linarith
      have ha_eq : 1+aArith F7 p=(p : ℝ)/((p : ℝ) - 7) := by
        rw [aArith_prime_of_omegaP_seven F7 hprime hp60 (hS_7 p hprime hnotS)]
        field_simp [hp7_pos.ne']; ring
      rw [ha_eq]
      have hbern : 1 - 7/(p : ℝ)≤ (1 - 1/(p : ℝ))^7 := by
        have h := one_add_mul_le_pow (a := -(1/(p : ℝ))) (by
          have : 1/(p : ℝ)≤ 1 := by rw [div_le_one hp_pos]; linarith
          linarith) 7
        have hrew1 : 1+-(1/(p : ℝ))=1 - 1/(p : ℝ) := by ring
        have hrew2 : 1+(7 : ℕ)*-(1/(p : ℝ))=1 - 7/(p : ℝ) := by push_cast; ring
        linarith
      calc (1 : ℝ)=((p : ℝ)/((p : ℝ) - 7))*(1 - 7/(p : ℝ)) := by field_simp [hp7_pos.ne',hp_pos.ne']
        _ ≤ ((p : ℝ)/((p : ℝ) - 7))*(1 - 1/(p : ℝ))^7 :=
            mul_le_mul_of_nonneg_left hbern (div_nonneg hp_pos.le hp7_pos.le)
    have hrest_ge1 : 1≤ ∏ p ∈ Nat.primesLE N \ Sbad,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7) :=
      one_le_prod hfac_ge1
    have hrest_le : ∏ p ∈ Nat.primesLE N \ Sbad,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7)≤ C_exp_tail := by
      calc ∏ p ∈ Nat.primesLE N \ Sbad,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7)
          ≤ ∏ p ∈ Nat.primesLE N \ Sbad,exp ((50000 : ℝ)/(p : ℝ)^((3 : ℝ)/2)) := by
            apply prod_le_prod (fun p hp => le_trans zero_le_one (hfac_ge1 p hp))
            intro p hp
            obtain ⟨hpN,hnotS⟩ := Finset.mem_sdiff.mp hp
            have hprime := (Nat.mem_primesLE.mp hpN).2
            have hp60 : 60< p := by
              by_contra! hle
              exact hnotS (hS_60 (Nat.mem_primesLE.mpr ⟨hle,hprime⟩))
            rw [← sum_cArith_prime_pows F7 hprime]
            have h0 : Finset.range 9=insert 0 (Icc 1 8) := by
              ext k; simp only [mem_range,mem_insert,mem_Icc]; omega
            rw [h0,sum_insert (by simp),pow_zero,(cArith_isMult F7).map_one]
            have hsum_le : ∑ k ∈ Icc 1 8,cArith F7 (p^k) ≤
                ∑ k ∈ Icc 1 8,|cArith F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4) := by
              apply sum_le_sum
              intro k _
              have h1 : (1 : ℝ)≤ ((p^k : ℕ) : ℝ)^((1 : ℝ)/4) :=
                one_le_rpow (by exact_mod_cast (pow_pos hprime.pos k)) (by norm_num)
              have h2 : cArith F7 (p^k)≤ |cArith F7 (p^k)| := le_abs_self _
              nlinarith [abs_nonneg (cArith F7 (p^k))]
            have hbound := cArith_prime_rpow_bound_of_omegaP_seven F7 hprime hp60 (hS_7 p hprime hnotS)
            have hexp := add_one_le_exp ((50000 : ℝ)/(p : ℝ)^((3 : ℝ)/2))
            linarith
        _ = exp (∑ p ∈ Nat.primesLE N \ Sbad,(50000 : ℝ)/(p : ℝ)^((3 : ℝ)/2)) :=
            (exp_sum _ _).symm
        _ ≤ C_exp_tail :=
            exp_le_exp.mpr (summable_tail_32.sum_le_tsum _ fun m _ =>
              div_nonneg (by norm_num) (rpow_nonneg (Nat.cast_nonneg m) _))
    exact ⟨le_mul_of_one_le_right hcS_pos.le hrest_ge1,
      mul_le_mul_of_nonneg_left hrest_le hcS_pos.le⟩
  have htail : ∀ N : ℕ,1≤ N →
      |(∑' d : ℕ,cArith F7 d) - ∑ d ∈ smoothNine N,cArith F7 d| ≤
        (∑' d : ℕ,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4))/(N : ℝ)^((1 : ℝ)/4) := by
    intro N hN
    have hN_pos : (0 : ℝ)< N := Nat.cast_pos.mpr hN
    have hdiff : (∑' d : ℕ,cArith F7 d) - ∑ d ∈ smoothNine N,cArith F7 d =
        ∑' d : ℕ,if d ∈ smoothNine N then 0 else cArith F7 d := by
      have hfin : Summable (fun d : ℕ => if d ∈ smoothNine N then cArith F7 d else 0) :=
        summable_of_ne_finset_zero (s := smoothNine N) fun d hd => if_neg hd
      have hsum_fin : ∑' d : ℕ,(if d ∈ smoothNine N then cArith F7 d else 0) =
          ∑ d ∈ smoothNine N,cArith F7 d := by
        rw [tsum_eq_sum (s := smoothNine N) fun d hd => if_neg hd]
        exact sum_congr rfl fun d hd => if_pos hd
      rw [← hsum_fin,← (summable_cArith F7).tsum_sub hfin]
      congr 1; ext d; split_ifs <;> ring
    rw [hdiff]
    have hrem_abs : Summable (fun d : ℕ => |if d ∈ smoothNine N then (0 : ℝ) else cArith F7 d|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_) (summable_abs_cArith F7)
      split_ifs <;> simp
    calc |∑' d : ℕ,if d ∈ smoothNine N then 0 else cArith F7 d|
        ≤ ∑' d : ℕ,|if d ∈ smoothNine N then (0 : ℝ) else cArith F7 d| := abs_tsum_le hrem_abs
      _ ≤ ∑' d : ℕ,(|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4))/(N : ℝ)^((1 : ℝ)/4) := by
          apply Summable.tsum_le_tsum _ hrem_abs ((summable_abs_cArith_rpow F7).div_const _)
          intro d
          split_ifs with hd
          · simp
            exact div_nonneg (mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))
              (rpow_nonneg hN_pos.le _)
          · by_cases hc0 : cArith F7 d=0
            · simp [hc0]
            have hd1 : 1≤ d := by
              by_contra hd0; push Not at hd0
              have : d=0 := by omega
              subst this; exact hc0 (by simp [cArith])
            have hgeN : N< d := by
              by_contra! hle
              have hex : ∃ p ∈ d.primeFactors,9≤ d.factorization p := by
                by_contra! hall
                apply hd
                rw [mem_smoothNine_iff]
                refine ⟨hd1,fun p hp => ⟨?_,by have := hall p hp; omega⟩⟩
                exact (Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)).trans hle
              obtain ⟨p,hp,h9⟩ := hex
              apply hc0
              rw [cArith_eq_prod_primeFactors F7 hd1]
              exact prod_eq_zero hp (cArith_prime_pow_eq_zero F7 (Nat.prime_of_mem_primeFactors hp) h9)
            rw [le_div_iff₀ (rpow_pos_of_pos hN_pos _)]
            exact mul_le_mul_of_nonneg_left
              (rpow_le_rpow hN_pos.le (by exact_mod_cast hgeN.le) (by norm_num)) (abs_nonneg _)
      _ = (∑' d : ℕ,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4))/(N : ℝ)^((1 : ℝ)/4) :=
          tsum_div_const
  let W := ∑' d : ℕ,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)
  have hW_nn : 0≤ W := tsum_nonneg fun d =>
    mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg d) _)
  have hsmall_eps : ∀ ε : ℝ,0< ε → ∃ N : ℕ,NS≤ N ∧ W/(N : ℝ)^((1 : ℝ)/4)≤ ε := by
    intro ε hε
    obtain ⟨N0,hN0⟩ := exists_nat_gt ((W/ε)^4)
    let N := max NS (max N0 1)
    have hNS : NS≤ N := le_max_left _ _
    have hN1 : 1≤ N := (le_max_right N0 1).trans (le_max_right _ _)
    have hN_pos : (0 : ℝ)< N := Nat.cast_pos.mpr hN1
    have hN_gt : (W/ε)^4< (N : ℝ) :=
      hN0.trans_le (by exact_mod_cast (le_max_left N0 1).trans (le_max_right NS _))
    refine ⟨N,hNS,?_⟩
    have hq_nn : 0≤ W/ε := div_nonneg hW_nn hε.le
    rw [div_le_iff₀ (rpow_pos_of_pos hN_pos _)]
    have hr : W/ε≤ (N : ℝ)^((1 : ℝ)/4) := by
      calc W/ε=((W/ε)^(4 : ℕ))^((1 : ℝ)/4) := by
            rw [← rpow_natCast,← rpow_mul hq_nn]; norm_num
        _ ≤ (N : ℝ)^((1 : ℝ)/4) := rpow_le_rpow (pow_nonneg hq_nn 4) hN_gt.le (by norm_num)
    have hmul : ε*(W/ε)=W := by field_simp [hε.ne']
    have hle := mul_le_mul_of_nonneg_left hr hε.le
    linarith only [hle,hmul]
  refine ⟨hcS_pos,?_,?_⟩
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N,hNS,hWε⟩ := hsmall_eps ε hε
    have hN1 : 1≤ N := le_trans (Nat.succ_pos _) hNS
    have h1 := (abs_le.mp (htail N hN1)).1
    have h2 := (hbounds_N N hNS).1
    linarith only [h1,h2,hWε]
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N,hNS,hWε⟩ := hsmall_eps ε hε
    have hN1 : 1≤ N := le_trans (Nat.succ_pos _) hNS
    have h1 := (abs_le.mp (htail N hN1)).2
    have h2 := (hbounds_N N hNS).2
    linarith only [h1,h2,hWε]
lemma log_pow_le_const_rpow (j : ℕ) :
    ∃ C : ℝ,0< C ∧ ∀ d : ℕ,1≤ d → (log (d : ℝ))^j≤ C*(d : ℝ)^((1 : ℝ)/4) := by
  by_cases hj : j=0
  · subst hj
    refine ⟨1,one_pos,fun d hd => ?_⟩
    simp only [pow_zero,one_mul]
    exact one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hj_pos : (0 : ℝ)< j := by positivity
  refine ⟨(4*(j : ℝ))^j,by positivity,fun d hd => ?_⟩
  have hd_pos : (0 : ℝ)< d := by positivity
  have h1 : log (d : ℝ)≤ (4*(j : ℝ))*(d : ℝ)^((1 : ℝ)/(4*(j : ℝ))) := by
    have hu := log_le_sub_one_of_pos (rpow_pos_of_pos hd_pos (1/(4*(j : ℝ))))
    rw [log_rpow hd_pos] at hu
    have hmul : log (d : ℝ)=(4*(j : ℝ))*(1/(4*(j : ℝ))*log (d : ℝ)) := by
      field_simp [hj_pos.ne']
    nlinarith
  calc (log (d : ℝ))^j
      ≤ ((4*(j : ℝ))*(d : ℝ)^((1 : ℝ)/(4*(j : ℝ))))^j :=
        pow_le_pow_left₀ (log_nonneg (by exact_mod_cast hd)) h1 j
    _ = (4*(j : ℝ))^j*((d : ℝ)^((1 : ℝ)/(4*(j : ℝ))))^j := mul_pow _ _ _
    _ = (4*(j : ℝ))^j*(d : ℝ)^((1 : ℝ)/4) := by
        congr 1
        rw [← rpow_natCast,← rpow_mul hd_pos.le]
        congr 1
        field_simp [hj_pos.ne']

lemma Hsum_asymp_explicit :
    ∃ K_H : ℝ,0< K_H ∧ ∀ (F7 : Form7) (Sbad : Finset ℕ),
      (∀ p ∈ Sbad,p.Prime) → Nat.primesLE 60 ⊆ Sbad →
      (∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP F7 p=7) →
      let CE := ∑' d : ℕ,cArith F7 d
      let CP := CE/((Nat.factorial 7 : ℕ) : ℝ)
      let W := ∑' d : ℕ,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)
      let M0 := K_H*W+1
      let cS := ∏ p ∈ Sbad,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7)
      let M_S := ∏ p ∈ Sbad,∑ k ∈ Finset.range 9,|cArith F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)
      0< CP ∧ 0< M0 ∧
      cS/((Nat.factorial 7 : ℕ) : ℝ)≤ CP ∧
      CP≤ cS*C_exp_tail/((Nat.factorial 7 : ℕ) : ℝ) ∧
      W≤ M_S*C_exp_tail ∧
      ∀ u : ℕ,2≤ u → |Hsum F7 u - CP*(log u)^7| ≤ M0*(log u+1)^6 := by
  obtain ⟨K7,hK7_pos,hK7⟩ := sum_tau_div_id 7 (by norm_num)
  obtain ⟨CL1,hCL1_pos,hCL1⟩ := log_pow_le_const_rpow 1
  obtain ⟨CL7,hCL7_pos,hCL7⟩ := log_pow_le_const_rpow 7
  have hfac7_pos : (0 : ℝ)< ((Nat.factorial 7 : ℕ) : ℝ) := by positivity
  let K_H : ℝ := K7+(7*(CL1+1)+CL7)/((Nat.factorial 7 : ℕ) : ℝ)
  refine ⟨K_H,by positivity,fun F7 Sbad hS_prime hS_60 hS_7 => ?_⟩
  dsimp only
  let CE := ∑' d : ℕ,cArith F7 d
  let CP := CE/((Nat.factorial 7 : ℕ) : ℝ)
  let W := ∑' d : ℕ,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)
  let M0 := K_H*W+1
  have hW_nn : 0≤ W := tsum_nonneg fun d => by positivity
  obtain ⟨hcS_pos,hcS_lo,hcS_hi⟩ := tsum_cArith_bounds_Sbad F7 Sbad hS_prime hS_60 hS_7
  have hCE_pos : 0< CE := lt_of_lt_of_le hcS_pos hcS_lo
  have hCP_pos : 0< CP := div_pos hCE_pos hfac7_pos
  have hW_le := (summable_abs_cArith_rpow_Sbad F7 Sbad hS_60 hS_7).2
  have hW0_le : ∑' d : ℕ,|cArith F7 d| ≤ W := by
    apply Summable.tsum_le_tsum _ (summable_abs_cArith F7) (summable_abs_cArith_rpow F7)
    intro d
    by_cases hd0 : d=0
    · subst hd0; simp
    have h1 : (1 : ℝ)≤ (d : ℝ)^((1 : ℝ)/4) :=
      one_le_rpow (by exact_mod_cast (show 1≤ d by omega)) (by norm_num)
    nlinarith [abs_nonneg (cArith F7 d)]
  refine ⟨hCP_pos,by positivity,
    div_le_div_of_nonneg_right hcS_lo hfac7_pos.le,
    div_le_div_of_nonneg_right hcS_hi hfac7_pos.le,
    hW_le,fun u hu => ?_⟩
  change |Hsum F7 u - CP*(log u)^7| ≤ M0*(log u+1)^6
  have hu1 : 1≤ u := by omega
  have hlu_pos : 0< log u := log_pos (by exact_mod_cast (show 1< u by omega))
  have hH_eq : Hsum F7 u=∑ d ∈ Icc 1 u,cArith F7 d *
      (∑ q ∈ Icc 1 (u/d),(tau 7 q : ℝ)/(q : ℝ)) := by
    have h1 : Hsum F7 u=∑ n ∈ Icc 1 u,aArith F7 n := by
      unfold Hsum sfLE
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      have hn1 : 1≤ n := (mem_Icc.mp hn).1
      simp [aArith,hn1]
    rw [h1,← cArith_mul_bArith F7]
    simp_rw [ArithmeticFunction.mul_apply,Finset.mul_sum]
    rw [sum_sigma',sum_sigma']
    symm
    apply sum_bij (fun dq _ => ⟨dq.1*dq.2,(dq.1,dq.2)⟩)
    · intro dq hdq
      rw [mem_sigma,mem_Icc,mem_Icc] at hdq
      rw [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal]
      have hmul_le : dq.1*dq.2≤ u := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hdq.1.1).mp hdq.2.2
      have hmul_pos : 0< dq.1*dq.2 := Nat.mul_pos hdq.1.1 hdq.2.1
      exact ⟨⟨hmul_pos,hmul_le⟩,rfl,hmul_pos.ne'⟩
    · intro a _ b _ heq
      have h2 : (a.1,a.2)=(b.1,b.2) := by
        have := Sigma.mk.inj_iff.mp heq
        exact eq_of_heq this.2
      cases a; cases b
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl,rfl⟩ := h2
      rfl
    · intro x hx
      rw [mem_sigma,mem_Icc,Nat.mem_divisorsAntidiagonal] at hx
      have hd_pos : 0< x.2.1 := Nat.pos_of_mul_pos_right (hx.2.1.symm ▸ hx.1.1)
      have hq_pos : 0< x.2.2 := Nat.pos_of_mul_pos_left (hx.2.1.symm ▸ hx.1.1)
      have hd_le : x.2.1≤ u := (Nat.le_mul_of_pos_right x.2.1 hq_pos).trans (hx.2.1 ▸ hx.1.2)
      have hq_le : x.2.2≤ u/x.2.1 :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm,hx.2.1]; exact hx.1.2)
      refine ⟨⟨x.2.1,x.2.2⟩,mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd_pos,hd_le⟩,
        mem_Icc.mpr ⟨hq_pos,hq_le⟩⟩,?_⟩
      exact Sigma.ext hx.2.1 (by simp)
    · intro dq _
      simp [bArith]
  rw [hH_eq]
  have hE1 : |∑ d ∈ Icc 1 u,cArith F7 d*(∑ q ∈ Icc 1 (u/d),(tau 7 q : ℝ)/(q : ℝ)) -
      ∑ d ∈ Icc 1 u,cArith F7 d*((log ((u/d : ℕ) : ℝ))^7/((Nat.factorial 7 : ℕ) : ℝ))| ≤
      K7*W*(log u+1)^6 := by
    rw [← sum_sub_distrib]
    calc |∑ d ∈ Icc 1 u,(cArith F7 d*(∑ q ∈ Icc 1 (u/d),(tau 7 q : ℝ)/(q : ℝ)) -
            cArith F7 d*((log ((u/d : ℕ) : ℝ))^7/((Nat.factorial 7 : ℕ) : ℝ)))|
        ≤ ∑ d ∈ Icc 1 u,|cArith F7 d*(∑ q ∈ Icc 1 (u/d),(tau 7 q : ℝ)/(q : ℝ)) -
            cArith F7 d*((log ((u/d : ℕ) : ℝ))^7/((Nat.factorial 7 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 u,|cArith F7 d| * (K7*(log u+1)^6) := by
          apply sum_le_sum
          intro d hd
          rw [mem_Icc] at hd
          rw [← mul_sub,abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have hud : 1≤ u/d := Nat.div_pos hd.2 hd.1
          have h1 := hK7 (u/d) hud
          have hlu_le : log ((u/d : ℕ) : ℝ)≤ log u :=
            log_le_log (by positivity) (by exact_mod_cast Nat.div_le_self u d)
          have hlu_nn : 0≤ log ((u/d : ℕ) : ℝ) := log_nonneg (by exact_mod_cast hud)
          exact h1.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) (by linarith) 6) hK7_pos.le)
      _ = (∑ d ∈ Icc 1 u,|cArith F7 d|)*(K7*(log u+1)^6) := (sum_mul _ _ _).symm
      _ ≤ W*(K7*(log u+1)^6) := by
          have hsum_le : ∑ d ∈ Icc 1 u,|cArith F7 d| ≤ W :=
            ((summable_abs_cArith F7).sum_le_tsum (Icc 1 u) fun _ _ => abs_nonneg _).trans hW0_le
          exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = K7*W*(log u+1)^6 := by ring
  have hE2 : |∑ d ∈ Icc 1 u,cArith F7 d*((log ((u/d : ℕ) : ℝ))^7/((Nat.factorial 7 : ℕ) : ℝ)) -
      (∑ d ∈ Icc 1 u,cArith F7 d)*((log u)^7/((Nat.factorial 7 : ℕ) : ℝ))| ≤
      (7*(CL1+1)*W/((Nat.factorial 7 : ℕ) : ℝ))*(log u+1)^6 := by
    rw [sum_mul,← sum_sub_distrib]
    calc |∑ d ∈ Icc 1 u,(cArith F7 d*((log ((u/d : ℕ) : ℝ))^7/((Nat.factorial 7 : ℕ) : ℝ)) -
            cArith F7 d*((log u)^7/((Nat.factorial 7 : ℕ) : ℝ)))|
        ≤ ∑ d ∈ Icc 1 u,|cArith F7 d*((log ((u/d : ℕ) : ℝ))^7/((Nat.factorial 7 : ℕ) : ℝ)) -
            cArith F7 d*((log u)^7/((Nat.factorial 7 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 u,(|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)) *
            (7*(CL1+1)/((Nat.factorial 7 : ℕ) : ℝ)*(log u+1)^6) := by
          apply sum_le_sum
          intro d hd
          rw [mem_Icc] at hd
          have hud : 1≤ u/d := Nat.div_pos hd.2 hd.1
          have hud_r : (0 : ℝ)< ((u/d : ℕ) : ℝ) := Nat.cast_pos.mpr hud
          have hd_pos : (0 : ℝ)< d := Nat.cast_pos.mpr hd.1
          have hu_pos : (0 : ℝ)< u := Nat.cast_pos.mpr hu1
          have hlog_ud_nn : 0≤ log ((u/d : ℕ) : ℝ) := log_nonneg (by exact_mod_cast hud)
          have hlog_ud_le : log ((u/d : ℕ) : ℝ)≤ log u :=
            log_le_log hud_r (by exact_mod_cast Nat.div_le_self u d)
          have hgap : log u - log ((u/d : ℕ) : ℝ)≤ log d+log 2 := by
            have h2 : (u : ℝ)≤ 2*((u/d : ℕ) : ℝ)*(d : ℝ) := by
              have hnat : u< (u/d+1)*d := by
                have := Nat.div_add_mod u d; have := Nat.mod_lt u hd.1; nlinarith
              have hnat2 : u/d+1≤ 2*(u/d) := by omega
              exact_mod_cast (show u≤ 2*(u/d)*d by nlinarith)
            have hlg := log_le_log hu_pos h2
            rw [log_mul (by positivity) hd_pos.ne',log_mul (by norm_num) hud_r.ne'] at hlg
            linarith
          have hpow := (pow_sub_pow_bounds hlog_ud_nn hlog_ud_le 6).2
          have hdiff7 : |(log ((u/d : ℕ) : ℝ))^7 - (log u)^7| ≤
              7*(log u+1)^6*(log d+log 2) := by
            have hle : (log ((u/d : ℕ) : ℝ))^7≤ (log u)^7 :=
              pow_le_pow_left₀ hlog_ud_nn hlog_ud_le 7
            rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle)]
            have hlu6 : (log u)^6≤ (log u+1)^6 :=
              pow_le_pow_left₀ hlu_pos.le (by linarith) 6
            have hgap_nn : 0≤ log u - log ((u/d : ℕ) : ℝ) := sub_nonneg.mpr hlog_ud_le
            calc (log u)^7 - (log ((u/d : ℕ) : ℝ))^7
                ≤ ((6+1 : ℕ) : ℝ)*(log u)^6*(log u - log ((u/d : ℕ) : ℝ)) := hpow
              _ ≤ 7*(log u+1)^6*(log d+log 2) := by
                  norm_num
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hlu6 (by norm_num)) hgap hgap_nn (by positivity)
          have hlog_d_bound : log d+log 2≤ (CL1+1)*(d : ℝ)^((1 : ℝ)/4) := by
            have h1 := hCL1 d hd.1
            have hlog2 : log 2≤ 1 := by
              have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ)< 2)
              linarith
            have hdr : 1≤ (d : ℝ)^((1 : ℝ)/4) :=
              one_le_rpow (by exact_mod_cast hd.1) (by norm_num)
            simp only [pow_one] at h1
            nlinarith
          rw [← mul_sub,← sub_div,abs_mul,abs_div,abs_of_pos hfac7_pos]
          have h1 : |(log ((u/d : ℕ) : ℝ))^7 - (log u)^7| ≤
              7*(log u+1)^6*((CL1+1)*(d : ℝ)^((1 : ℝ)/4)) :=
            hdiff7.trans (mul_le_mul_of_nonneg_left hlog_d_bound (by positivity))
          calc |cArith F7 d| * (|(log ((u/d : ℕ) : ℝ))^7 - (log u)^7| / ((Nat.factorial 7 : ℕ) : ℝ))
              ≤ |cArith F7 d| * ((7*(log u+1)^6*((CL1+1)*(d : ℝ)^((1 : ℝ)/4))) /
                  ((Nat.factorial 7 : ℕ) : ℝ)) := by gcongr
            _ = (|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)) *
                  (7*(CL1+1)/((Nat.factorial 7 : ℕ) : ℝ)*(log u+1)^6) := by ring
      _ = (∑ d ∈ Icc 1 u,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)) *
            (7*(CL1+1)/((Nat.factorial 7 : ℕ) : ℝ)*(log u+1)^6) := (sum_mul _ _ _).symm
      _ ≤ W*(7*(CL1+1)/((Nat.factorial 7 : ℕ) : ℝ)*(log u+1)^6) := by
          have hsum_le : ∑ d ∈ Icc 1 u,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)≤ W :=
            (summable_abs_cArith_rpow F7).sum_le_tsum (Icc 1 u) fun _ _ => by positivity
          exact mul_le_mul_of_nonneg_right hsum_le (by positivity)
      _ = (7*(CL1+1)*W/((Nat.factorial 7 : ℕ) : ℝ))*(log u+1)^6 := by ring
  have hE3 : |(∑ d ∈ Icc 1 u,cArith F7 d)*((log u)^7/((Nat.factorial 7 : ℕ) : ℝ)) -
      CP*(log u)^7| ≤
      (CL7*W/((Nat.factorial 7 : ℕ) : ℝ))*(log u+1)^6 := by
    have hrew : (∑ d ∈ Icc 1 u,cArith F7 d)*((log u)^7/((Nat.factorial 7 : ℕ) : ℝ)) -
        CP*(log u)^7 =
        ((∑ d ∈ Icc 1 u,cArith F7 d) - CE)*((log u)^7/((Nat.factorial 7 : ℕ) : ℝ)) := by
      dsimp only [CP]; ring
    rw [hrew,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ)≤ (log u)^7/((Nat.factorial 7 : ℕ) : ℝ))]
    have hu_pos : (0 : ℝ)< u := by positivity
    have htail_u : |(∑ d ∈ Icc 1 u,cArith F7 d) - CE| ≤ W/(u : ℝ)^((1 : ℝ)/4) := by
      rw [abs_sub_comm]
      have hfin : Summable (fun d : ℕ => if d ∈ Icc 1 u then cArith F7 d else 0) :=
        summable_of_ne_finset_zero (s := Icc 1 u) fun d hd => if_neg hd
      have hsum_fin : ∑' d : ℕ,(if d ∈ Icc 1 u then cArith F7 d else 0) =
          ∑ d ∈ Icc 1 u,cArith F7 d := by
        rw [tsum_eq_sum (s := Icc 1 u) fun d hd => if_neg hd]
        exact sum_congr rfl fun d hd => if_pos hd
      have hdiff : CE - ∑ d ∈ Icc 1 u,cArith F7 d =
          ∑' d : ℕ,if d ∈ Icc 1 u then 0 else cArith F7 d := by
        dsimp only [CE]
        rw [← hsum_fin,← (summable_cArith F7).tsum_sub hfin]
        congr 1; ext d; split_ifs <;> ring
      rw [hdiff]
      have hrem_abs : Summable (fun d : ℕ => |if d ∈ Icc 1 u then (0 : ℝ) else cArith F7 d|) := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun d => ?_) (summable_abs_cArith F7)
        split_ifs <;> simp
      calc |∑' d : ℕ,if d ∈ Icc 1 u then 0 else cArith F7 d|
          ≤ ∑' d : ℕ,|if d ∈ Icc 1 u then (0 : ℝ) else cArith F7 d| := abs_tsum_le hrem_abs
        _ ≤ ∑' d : ℕ,(|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4))/(u : ℝ)^((1 : ℝ)/4) := by
            apply Summable.tsum_le_tsum _ hrem_abs ((summable_abs_cArith_rpow F7).div_const _)
            intro d
            split_ifs with hd
            · simp; positivity
            · by_cases hd0 : d=0
              · subst hd0; simp [cArith]
              have hd_gt : u< d := by rw [mem_Icc] at hd; omega
              rw [le_div_iff₀ (rpow_pos_of_pos hu_pos _)]
              exact mul_le_mul_of_nonneg_left
                (rpow_le_rpow hu_pos.le (by exact_mod_cast hd_gt.le) (by norm_num)) (abs_nonneg _)
        _ = W/(u : ℝ)^((1 : ℝ)/4) := tsum_div_const
    have hlog7_u := hCL7 u hu1
    have hpow6_ge1 : (1 : ℝ)≤ (log u+1)^6 := one_le_pow₀ (by linarith)
    calc |(∑ d ∈ Icc 1 u,cArith F7 d) - CE| * ((log u)^7/((Nat.factorial 7 : ℕ) : ℝ))
        ≤ (W/(u : ℝ)^((1 : ℝ)/4))*(CL7*(u : ℝ)^((1 : ℝ)/4)/((Nat.factorial 7 : ℕ) : ℝ)) := by
          gcongr
      _ = CL7*W/((Nat.factorial 7 : ℕ) : ℝ) := by
          have hur : (u : ℝ)^((1 : ℝ)/4) ≠ 0 := (rpow_pos_of_pos hu_pos _).ne'
          field_simp
      _ = (CL7*W/((Nat.factorial 7 : ℕ) : ℝ))*1 := (mul_one _).symm
      _ ≤ (CL7*W/((Nat.factorial 7 : ℕ) : ℝ))*(log u+1)^6 :=
          mul_le_mul_of_nonneg_left hpow6_ge1 (by positivity)
  have htri1 := abs_sub_le
    (∑ d ∈ Icc 1 u,cArith F7 d*(∑ q ∈ Icc 1 (u/d),(tau 7 q : ℝ)/(q : ℝ)))
    (∑ d ∈ Icc 1 u,cArith F7 d*((log ((u/d : ℕ) : ℝ))^7/((Nat.factorial 7 : ℕ) : ℝ)))
    (CP*(log u)^7)
  have htri2 := abs_sub_le
    (∑ d ∈ Icc 1 u,cArith F7 d*((log ((u/d : ℕ) : ℝ))^7/((Nat.factorial 7 : ℕ) : ℝ)))
    ((∑ d ∈ Icc 1 u,cArith F7 d)*((log u)^7/((Nat.factorial 7 : ℕ) : ℝ)))
    (CP*(log u)^7)
  have hM0_expand : M0*(log u+1)^6 =
      K7*W*(log u+1)^6 +
      (7*(CL1+1)*W/((Nat.factorial 7 : ℕ) : ℝ))*(log u+1)^6 +
      (CL7*W/((Nat.factorial 7 : ℕ) : ℝ))*(log u+1)^6 +
      (log u+1)^6 := by dsimp only [M0,K_H]; ring
  have hnn6 : 0≤ (log u+1)^6 := by positivity
  linarith
end

def Dscale : ℕ := 10000

def stepInt (k : ℕ) : ℕ :=
  (Dscale/(2*k)+1)+(Dscale/(2*k+1)+1)

def logUbRec : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,b => stepInt (b+n)+logUbRec n b

def logUbInt (a b : ℕ) : ℕ :=
  ∑ k ∈ Ico b a,stepInt k

lemma logUbInt_eq_rec (a b : ℕ) : logUbInt a b=logUbRec (a - b) b := by
  unfold logUbInt
  rcases le_or_gt a b with hab | hab
  · have hsub : a - b=0 := Nat.sub_eq_zero_of_le hab
    rw [hsub,Ico_eq_empty_of_le hab,sum_empty]; rfl
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hab.le
    clear hab
    rw [Nat.add_sub_cancel_left]
    induction n with
    | zero => simp [logUbRec]
    | succ n ih =>
      have hIco : Ico b (b+(n+1))=insert (b+n) (Ico b (b+n)) := by
        ext x; simp only [mem_Ico,mem_insert]; omega
      rw [hIco,sum_insert (by simp),ih]
      rfl

def wInt (j : ℕ) : ℤ :=
  (j+1 : ℤ)^7 - (j : ℤ)^7

def I0LoRec : ℕ → ℤ
  | 0 => 0
  | n+1 => (99 - (n : ℤ))^2*wInt n+I0LoRec n

def I0LoInt : ℤ :=
  ∑ j ∈ Finset.range 100,(99 - (j : ℤ))^2*wInt j

lemma I0LoInt_eq_rec : I0LoInt=I0LoRec 100 := by
  unfold I0LoInt
  suffices h : ∀ n : ℕ,∑ j ∈ Finset.range n,(99 - (j : ℤ))^2*wInt j=I0LoRec n from h 100
  intro n
  induction n with
  | zero => simp [I0LoRec]
  | succ n ih => rw [sum_range_succ,ih,I0LoRec]; ring

def valRec (j : ℕ) : ℤ :=
  let s : ℤ := 100 - (j : ℤ)
  18900*s^2*(Dscale : ℤ) - 70*s^3*(Dscale : ℤ) +
    37800*s^2*(logUbRec (100 - (100 - j)) (100 - j) : ℤ) - 210*s^2*(100 - s)*(Dscale : ℤ)

def valInt (j : ℕ) : ℤ :=
  let s : ℤ := 100 - (j : ℤ)
  18900*s^2*(Dscale : ℤ) - 70*s^3*(Dscale : ℤ) +
    37800*s^2*(logUbInt 100 (100 - j) : ℤ) - 210*s^2*(100 - s)*(Dscale : ℤ)

lemma valInt_eq_rec (j : ℕ) : valInt j=valRec j := by
  unfold valInt valRec
  rw [logUbInt_eq_rec]

def J2CoeffRec : ℤ :=
  140*(Dscale : ℤ) - 63*(logUbRec 4 5 : ℤ)

def J2CoeffInt : ℤ :=
  140*(Dscale : ℤ) - 63*(logUbInt 9 5 : ℤ)

lemma J2CoeffInt_eq_rec : J2CoeffInt=J2CoeffRec := by
  unfold J2CoeffInt J2CoeffRec
  rw [logUbInt_eq_rec]

def Term1Int : ℤ :=
  600*J2CoeffInt*I0LoInt

def Term2Rec : ℕ → ℤ
  | 0 => 0
  | n+1 => wInt n*valRec n+Term2Rec n

def Term2Int : ℤ :=
  ∑ j ∈ Finset.range 100,wInt j*valInt j

lemma Term2Int_eq_rec : Term2Int=Term2Rec 100 := by
  unfold Term2Int
  suffices h : ∀ n : ℕ,∑ j ∈ Finset.range n,wInt j*valInt j=Term2Rec n from h 100
  intro n
  induction n with
  | zero => simp [Term2Rec]
  | succ n ih => rw [sum_range_succ,ih,valInt_eq_rec,Term2Rec]; ring

def Term3Int : ℤ :=
  54*98*(100 : ℤ)^8*(Dscale : ℤ)

def TargetInt : ℤ :=
  27*(100 : ℤ)^9*(Dscale : ℤ)

set_option maxHeartbeats 800000 in
lemma margin_rec_ge :
    TargetInt≤ 600*J2CoeffRec*I0LoRec 100 - Term2Rec 100 - Term3Int := by decide +kernel

lemma margin_int_ge : TargetInt≤ Term1Int - Term2Int - Term3Int := by
  unfold Term1Int
  rw [J2CoeffInt_eq_rec,I0LoInt_eq_rec,Term2Int_eq_rec]
  exact margin_rec_ge

lemma J2CoeffInt_pos : 0< J2CoeffInt := by
  rw [J2CoeffInt_eq_rec]; decide

set_option maxHeartbeats 800000 in
lemma valInt_nonneg : ∀ j : ℕ,j< 100 → (0 : ℤ)≤ valInt j := by
  have h : ∀ i : Fin 100,(0 : ℤ)≤ valRec i.val := by decide +kernel
  intro j hj
  rw [valInt_eq_rec]
  exact h ⟨j,hj⟩

noncomputable section

lemma real_log_div_le_logUbInt {a b : ℕ} (hb : 1≤ b) (hba : b≤ a) :
    log ((a : ℝ)/(b : ℝ))≤ (logUbInt a b : ℝ)/(Dscale : ℝ) := by
  induction a with
  | zero => omega
  | succ a ih =>
    rcases eq_or_lt_of_le hba with rfl | hlt
    · simp [logUbInt]
    · have hba' : b≤ a := Nat.lt_succ_iff.mp hlt
      have ha1 : 1≤ a := hb.trans hba'
      have ha_pos : (0 : ℝ)< a := by positivity
      have hb_pos : (0 : ℝ)< b := by positivity
      have hD_pos : (0 : ℝ)< Dscale := by norm_num [Dscale]
      have hIco : Ico b (a+1)=insert a (Ico b a) := by
        ext x; simp only [mem_Ico,mem_insert]; omega
      have hlog_step : log (((a+1 : ℕ) : ℝ)/(a : ℝ))≤ (stepInt a : ℝ)/(Dscale : ℝ) := by
        have h2a_pos : (0 : ℝ)< (2*a : ℕ) := by positivity
        have h2a1_pos : (0 : ℝ)< (2*a+1 : ℕ) := by positivity
        have h2a2_pos : (0 : ℝ)< (2*a+2 : ℕ) := by positivity
        have hprod : ((a+1 : ℕ) : ℝ)/(a : ℝ) =
            (((2*a+1 : ℕ) : ℝ)/((2*a : ℕ) : ℝ)) *
            (((2*a+2 : ℕ) : ℝ)/((2*a+1 : ℕ) : ℝ)) := by
          push_cast; field_simp
        rw [hprod,log_mul (div_pos h2a1_pos h2a_pos).ne' (div_pos h2a2_pos h2a1_pos).ne']
        have h1 := log_le_sub_one_of_pos (div_pos h2a1_pos h2a_pos)
        have h2 := log_le_sub_one_of_pos (div_pos h2a2_pos h2a1_pos)
        have hs1 : ((2*a+1 : ℕ) : ℝ)/((2*a : ℕ) : ℝ) - 1=1/((2*a : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hs2 : ((2*a+2 : ℕ) : ℝ)/((2*a+1 : ℕ) : ℝ) - 1=1/((2*a+1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have hnat_div : ∀ m : ℕ,0< m → (1 : ℝ)/(m : ℝ)≤ ((Dscale/m+1 : ℕ) : ℝ)/(Dscale : ℝ) := by
          intro m hm
          have hm_pos : (0 : ℝ)< m := Nat.cast_pos.mpr hm
          rw [div_le_div_iff₀ hm_pos hD_pos,one_mul]
          have hltm : Dscale< (Dscale/m+1)*m := by
            have := Nat.div_add_mod Dscale m; have := Nat.mod_lt Dscale hm; nlinarith
          have hcast : (Dscale : ℝ)< ((Dscale/m+1 : ℕ) : ℝ)*(m : ℝ) := by exact_mod_cast hltm
          linarith
        have hd1 := hnat_div (2*a) (by omega)
        have hd2 := hnat_div (2*a+1) (by omega)
        have hrhs : (stepInt a : ℝ)/(Dscale : ℝ) =
            ((Dscale/(2*a)+1 : ℕ) : ℝ)/(Dscale : ℝ) +
            ((Dscale/(2*a+1)+1 : ℕ) : ℝ)/(Dscale : ℝ) := by
          dsimp only [stepInt]; rw [Nat.cast_add,add_div]
        linarith
      have hsplit : log (((a+1 : ℕ) : ℝ)/(b : ℝ)) =
          log ((a : ℝ)/(b : ℝ))+log (((a+1 : ℕ) : ℝ)/(a : ℝ)) := by
        rw [← log_mul (div_pos ha_pos hb_pos).ne' (div_pos (by positivity) ha_pos).ne']
        congr 1; field_simp
      have hrhs_add : (logUbInt (a+1) b : ℝ)/(Dscale : ℝ) =
          (stepInt a : ℝ)/(Dscale : ℝ)+(logUbInt a b : ℝ)/(Dscale : ℝ) := by
        unfold logUbInt
        rw [hIco,sum_insert (by simp),Nat.cast_add,add_div]
      linarith [ih hba']

def Score (F7 : Form7) (B n : ℕ) : ℝ :=
  (28 : ℝ) - ((F F7 n).primeFactors.card : ℝ) -
    28*(((F F7 n).primeFactors.filter (· ≤ B)).card : ℝ)

lemma score_le_28 (F7 : Form7) (B n : ℕ) : Score F7 B n≤ 28 := by
  unfold Score
  have h1 : (0 : ℝ)≤ ((F F7 n).primeFactors.card : ℝ) := Nat.cast_nonneg _
  have h2 : (0 : ℝ)≤ (((F F7 n).primeFactors.filter (· ≤ B)).card : ℝ) := Nat.cast_nonneg _
  linarith

lemma mem_U_of_score_pos (F7 : Form7) {B n : ℕ} (hB : P0 F7≤ B) (hn : 0< n)
    (hpos : 0< Score F7 B n) :
    (∀ p ∈ (F F7 n).primeFactors,B< p) ∧
    (F F7 n).primeFactors.card≤ 27 ∧
    (∀ i : Fin 7,∀ p ∈ (F7.s i*n+F7.c i).primeFactors,B< p) ∧
    (∑ i : Fin 7,(F7.s i*n+F7.c i).primeFactors.card)≤ 27 := by
  unfold Score at hpos
  have hfilt0 : ((F F7 n).primeFactors.filter (· ≤ B)).card=0 := by
    by_contra hne
    have hge1 : 1≤ ((F F7 n).primeFactors.filter (· ≤ B)).card := Nat.pos_of_ne_zero hne
    have hge1r : (1 : ℝ)≤ (((F F7 n).primeFactors.filter (· ≤ B)).card : ℝ) := by exact_mod_cast hge1
    have hnn : (0 : ℝ)≤ ((F F7 n).primeFactors.card : ℝ) := Nat.cast_nonneg _
    linarith
  have hrough : ∀ p ∈ (F F7 n).primeFactors,B< p := by
    intro p hp
    by_contra! hle
    have hmem : p ∈ (F F7 n).primeFactors.filter (· ≤ B) := mem_filter.mpr ⟨hp,hle⟩
    have := card_pos.mpr ⟨p,hmem⟩
    omega
  rw [hfilt0,Nat.cast_zero,mul_zero,sub_zero] at hpos
  have hlt28 : ((F F7 n).primeFactors.card : ℝ)< 28 := by linarith
  have hlt28n : (F F7 n).primeFactors.card< 28 := by exact_mod_cast hlt28
  have hF27 : (F F7 n).primeFactors.card≤ 27 := by omega
  refine ⟨hrough,hF27,?_,?_⟩
  · intro i p hp
    rw [Nat.mem_primeFactors] at hp
    exact hrough p (Nat.mem_primeFactors.mpr
      ⟨hp.1,(prime_dvd_F_iff F7 hp.1).mpr ⟨i,hp.2.1⟩,(F_pos F7 hn).ne'⟩)
  · rw [sum_primeFactors_card_eq_F F7 hB hn hrough]
    exact hF27

lemma score_ge_richert (F7 : Form7) {B X y n : ℕ} (hy : 2≤ y) (hX : 1≤ X)
    (hn0 : 0< n) (hn : n≤ 2*X) :
    28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/log (y : ℝ) -
      ∑ p ∈ (Nat.primesLE y).filter (fun p => p ∣ F F7 n),(1 - log (p : ℝ)/log (y : ℝ)) -
      28*∑ _p ∈ (Nat.primesLE B).filter (fun p => p ∣ F F7 n),(1 : ℝ)≤ Score F7 B n := by
  have hlogy : 0< log (y : ℝ) := log_pos (by exact_mod_cast (show 1< y by omega))
  have hBset : (F F7 n).primeFactors.filter (· ≤ B)=(Nat.primesLE B).filter (fun p => p ∣ F F7 n) := by
    ext p
    simp only [mem_filter,Nat.mem_primeFactors,Nat.mem_primesLE,(F_pos F7 hn0).ne',
      ne_eq,not_false_eq_true,and_true]
    tauto
  have hBcard : (((F F7 n).primeFactors.filter (· ≤ B)).card : ℝ) =
      ∑ _p ∈ (Nat.primesLE B).filter (fun p => p ∣ F F7 n),(1 : ℝ) := by
    rw [hBset,sum_const,nsmul_eq_mul,mul_one]
  have hprod_dvd : (∏ p ∈ (F F7 n).primeFactors,p) ∣ F F7 n := Nat.prod_primeFactors_dvd (F F7 n)
  have hprod_le : (∏ p ∈ (F F7 n).primeFactors,(p : ℝ))≤ (F F7 n : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (F_pos F7 hn0) hprod_dvd
  have hsum_log : ∑ p ∈ (F F7 n).primeFactors,log (p : ℝ)≤ log (F F7 n : ℝ) := by
    rw [← log_prod (fun p hp => (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos).ne')]
    exact log_le_log
      (prod_pos fun _p hp => Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos) hprod_le
  have hlogF_le : log (F F7 n : ℝ)≤ 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ)) := by
    have hFle : (F F7 n : ℝ)≤ (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))^7 := by
      exact_mod_cast F_le_of_le F7 hX hn
    have hlg := log_le_log (Nat.cast_pos.mpr (F_pos F7 hn0)) hFle
    rwa [log_pow] at hlg
  have hcard_le : ((F F7 n).primeFactors.card : ℝ) ≤
      7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/log (y : ℝ) +
      ∑ p ∈ (Nat.primesLE y).filter (fun p => p ∣ F F7 n),(1 - log (p : ℝ)/log (y : ℝ)) := by
    have hsplit : ((F F7 n).primeFactors.card : ℝ) =
        (∑ p ∈ (F F7 n).primeFactors,log (p : ℝ))/log (y : ℝ) +
        ∑ p ∈ (F F7 n).primeFactors,(1 - log (p : ℝ)/log (y : ℝ)) := by
      rw [sum_div,← sum_add_distrib]
      simp [sum_const]
    rw [hsplit]
    have h1 : (∑ p ∈ (F F7 n).primeFactors,log (p : ℝ))/log (y : ℝ) ≤
        7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/log (y : ℝ) :=
      div_le_div_of_nonneg_right (hsum_log.trans hlogF_le) hlogy.le
    have h2 : ∑ p ∈ (F F7 n).primeFactors,(1 - log (p : ℝ)/log (y : ℝ)) ≤
        ∑ p ∈ (Nat.primesLE y).filter (fun p => p ∣ F F7 n),(1 - log (p : ℝ)/log (y : ℝ)) := by
      have hpf_y : (F F7 n).primeFactors.filter (· ≤ y)=(Nat.primesLE y).filter (fun p => p ∣ F F7 n) := by
        ext p
        simp only [mem_filter,Nat.mem_primeFactors,Nat.mem_primesLE,(F_pos F7 hn0).ne',
          ne_eq,not_false_eq_true,and_true]
        tauto
      rw [← sum_filter_add_sum_filter_not (F F7 n).primeFactors (· ≤ y),hpf_y]
      have hneg : ∑ p ∈ (F F7 n).primeFactors.filter (fun p => ¬ p≤ y),
          (1 - log (p : ℝ)/log (y : ℝ))≤ 0 := by
        apply sum_nonpos
        intro p hp
        have hgt : y< p := by have := (mem_filter.mp hp).2; omega
        have hle : log (y : ℝ)≤ log (p : ℝ) :=
          log_le_log (by positivity) (by exact_mod_cast hgt.le)
        have : 1≤ log (p : ℝ)/log (y : ℝ) := (one_le_div hlogy).mpr hle
        linarith
      linarith
    linarith
  unfold Score
  rw [hBcard]
  linarith

lemma selbergW_nonneg (F7 : Form7) (R n : ℕ) : 0≤ selbergW F7 R n :=
  sq_nonneg _

lemma selbergW_expand (F7 : Form7) (R n : ℕ) :
    selbergW F7 R n=∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
      if Nat.lcm d1 d2 ∣ F F7 n then lam F7 R d1*lam F7 R d2 else 0 := by
  unfold selbergW
  rw [sq,sum_mul]
  trans ∑ d1 ∈ (sfLE F7 R).filter (fun d => d ∣ F F7 n),
      ∑ d2 ∈ (sfLE F7 R).filter (fun d => d ∣ F F7 n),lam F7 R d1*lam F7 R d2
  · refine sum_congr rfl fun d1 _ => Finset.mul_sum _ _ _
  · rw [sum_filter (s := sfLE F7 R)]
    refine sum_congr rfl fun d1 _ => ?_
    by_cases h1 : d1 ∣ F F7 n
    · rw [if_pos h1,sum_filter (s := sfLE F7 R)]
      refine sum_congr rfl fun d2 _ => ?_
      by_cases h2 : d2 ∣ F F7 n
      · rw [if_pos h2,if_pos (Nat.lcm_dvd h1 h2)]
      · rw [if_neg h2,if_neg (fun h => h2 ((Nat.dvd_lcm_right d1 d2).trans h))]
    · rw [if_neg h1]
      symm
      refine sum_eq_zero fun d2 _ => ?_
      rw [if_neg (fun h => h1 ((Nat.dvd_lcm_left d1 d2).trans h))]

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have h1 : p*p ∣ a*b := by
    have : Nat.lcm a b ∣ a*b := Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)
    exact hpp.trans this
  have hdvd_pow : p^2 ∣ Nat.lcm a b := by simpa [sq] using hpp
  have hlcm_ne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have hfac : 2≤ (Nat.lcm a b).factorization p := (hp.pow_dvd_iff_le_factorization hlcm_ne).mp hdvd_pow
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero,Finsupp.sup_apply] at hfac
  rcases le_max_iff.mp hfac with hfa | hfb
  · have : p*p ∣ a := by
      simpa [sq] using (hp.pow_dvd_iff_le_factorization ha.ne_zero).mpr hfa
    exact hp.not_isUnit (ha p this)
  · have : p*p ∣ b := by
      simpa [sq] using (hp.pow_dvd_iff_le_factorization hb.ne_zero).mpr hfb
    exact hp.not_isUnit (hb p this)

lemma sum_selbergW_approx (F7 : Form7) {C_om : ℝ} (hCom_pos : 0< C_om)
    (hCom : ∀ d : ℕ,Squarefree d → (omegaD F7 d : ℝ)≤ C_om*(d : ℝ)^((1 : ℝ)/100))
    {X R : ℕ} (hR : 2≤ R) :
    |∑ n ∈ Ioc X (2*X),selbergW F7 R n -
      (X : ℝ)*∑ r ∈ sfLE F7 R,(zW F7 R r)^2/phiG F7 r| ≤
      C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by
  have hswap : ∑ n ∈ Ioc X (2*X),selbergW F7 R n =
      ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,lam F7 R d1*lam F7 R d2 *
        (((Ioc X (2*X)).filter (fun n => Nat.lcm d1 d2 ∣ F F7 n)).card : ℝ) := by
    simp_rw [selbergW_expand]
    rw [sum_comm]
    refine sum_congr rfl fun d1 _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d2 _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [hswap,← selberg_diag_main F7 R,Finset.mul_sum]
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  calc |∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
          (lam F7 R d1*lam F7 R d2 *
            (((Ioc X (2*X)).filter (fun n => Nat.lcm d1 d2 ∣ F F7 n)).card : ℝ) -
           (X : ℝ)*(lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm d1 d2)))|
      ≤ ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
          |lam F7 R d1*lam F7 R d2 *
            (((Ioc X (2*X)).filter (fun n => Nat.lcm d1 d2 ∣ F F7 n)).card : ℝ) -
           (X : ℝ)*(lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm d1 d2))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _d1 ∈ sfLE F7 R,∑ _d2 ∈ sfLE F7 R,
          C_om*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by
        apply sum_le_sum; intro d1 hd1
        apply sum_le_sum; intro d2 hd2
        have hsf1 := (mem_filter.mp hd1).2.1
        have hsf2 := (mem_filter.mp hd2).2.1
        have hI1 := mem_Icc.mp (mem_filter.mp hd1).1
        have hI2 := mem_Icc.mp (mem_filter.mp hd2).1
        have hsf_lcm := squarefree_lcm hsf1 hsf2
        have hrew : lam F7 R d1*lam F7 R d2 *
              (((Ioc X (2*X)).filter (fun n => Nat.lcm d1 d2 ∣ F F7 n)).card : ℝ) -
            (X : ℝ)*(lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm d1 d2)) =
            lam F7 R d1*lam F7 R d2 *
              ((((Ioc X (2*X)).filter (fun n => Nat.lcm d1 d2 ∣ F F7 n)).card : ℝ) -
                (X : ℝ)*((omegaD F7 (Nat.lcm d1 d2) : ℝ)/((Nat.lcm d1 d2 : ℕ) : ℝ))) := by
          unfold gF; ring
        rw [hrew,abs_mul,abs_mul]
        have hl1 := abs_lam_le_Hsum_sq F7 (d := d1) hR
        have hl2 := abs_lam_le_Hsum_sq F7 (d := d2) hR
        have hcnt := count_dvd_F_Ioc F7 X (Nat.lcm d1 d2) hsf_lcm
        have hom := hCom (Nat.lcm d1 d2) hsf_lcm
        have hlcm_le : (Nat.lcm d1 d2 : ℝ)≤ (R : ℝ)^2 := by
          have hnat : Nat.lcm d1 d2≤ d1*d2 := Nat.le_of_dvd (Nat.mul_pos hI1.1 hI2.1)
            (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
          have hnat2 : d1*d2≤ R*R := Nat.mul_le_mul hI1.2 hI2.2
          have : (Nat.lcm d1 d2 : ℝ)≤ (R : ℝ)*(R : ℝ) := by exact_mod_cast (hnat.trans hnat2)
          linarith [sq (R : ℝ)]
        have hrpow_le : ((Nat.lcm d1 d2 : ℕ) : ℝ)^((1 : ℝ)/100)≤ ((R : ℝ)^2)^((1 : ℝ)/100) :=
          rpow_le_rpow (Nat.cast_nonneg _) hlcm_le (by norm_num)
        have hprod_lam : |lam F7 R d1| * |lam F7 R d2| ≤ (Hsum F7 R)^4 := by
          calc |lam F7 R d1| * |lam F7 R d2| ≤ (Hsum F7 R)^2*(Hsum F7 R)^2 :=
                mul_le_mul hl1 hl2 (abs_nonneg _) (sq_nonneg _)
            _ = (Hsum F7 R)^4 := by ring
        have hcnt_le : |(((Ioc X (2*X)).filter (fun n => Nat.lcm d1 d2 ∣ F F7 n)).card : ℝ) -
            (X : ℝ)*((omegaD F7 (Nat.lcm d1 d2) : ℝ)/((Nat.lcm d1 d2 : ℕ) : ℝ))| ≤
            C_om*((R : ℝ)^2)^((1 : ℝ)/100) :=
          hcnt.trans (hom.trans (mul_le_mul_of_nonneg_left hrpow_le hCom_pos.le))
        calc |lam F7 R d1| * |lam F7 R d2| *
              |(((Ioc X (2*X)).filter (fun n => Nat.lcm d1 d2 ∣ F F7 n)).card : ℝ) -
                (X : ℝ)*((omegaD F7 (Nat.lcm d1 d2) : ℝ)/((Nat.lcm d1 d2 : ℕ) : ℝ))|
            ≤ (Hsum F7 R)^4*(C_om*((R : ℝ)^2)^((1 : ℝ)/100)) :=
              mul_le_mul hprod_lam hcnt_le (abs_nonneg _) (by positivity)
          _ = C_om*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by ring
    _ ≤ C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by
        have hcard : ((sfLE F7 R).card : ℝ)≤ (R : ℝ) := by
          have hsub : sfLE F7 R ⊆ Icc 1 R := filter_subset _ _
          have h1 : (sfLE F7 R).card≤ (Icc 1 R).card := card_le_card hsub
          rw [Nat.card_Icc] at h1
          exact_mod_cast (show (sfLE F7 R).card≤ R by omega)
        simp only [sum_const,nsmul_eq_mul]
        have hnn : 0≤ C_om*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by positivity
        have hsq : ((sfLE F7 R).card : ℝ)*((sfLE F7 R).card : ℝ)≤ (R : ℝ)^2 := by
          rw [sq]; exact mul_le_mul hcard hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc ((sfLE F7 R).card : ℝ)*(((sfLE F7 R).card : ℝ)*(C_om*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4))
            = (((sfLE F7 R).card : ℝ)*((sfLE F7 R).card : ℝ))*(C_om*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4) := by ring
          _ ≤ (R : ℝ)^2*(C_om*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4) :=
              mul_le_mul_of_nonneg_right hsq hnn
          _ = C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by ring

lemma sum_selbergW_prime_approx (F7 : Form7) {C_om : ℝ} (hCom_pos : 0< C_om)
    (hCom : ∀ d : ℕ,Squarefree d → (omegaD F7 d : ℝ)≤ C_om*(d : ℝ)^((1 : ℝ)/100))
    {X R p : ℕ} (hR : 2≤ R) (hp : p.Prime) :
    |∑ n ∈ (Ioc X (2*X)).filter (fun n => p ∣ F F7 n),selbergW F7 R n -
      (X : ℝ)*gF F7 p*∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),
        (zW F7 R r+zW F7 R (p*r))^2/phiG F7 r| ≤
      C_om*(R : ℝ)^2*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by
  have hswap : ∑ n ∈ (Ioc X (2*X)).filter (fun n => p ∣ F F7 n),selbergW F7 R n =
      ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,lam F7 R d1*lam F7 R d2 *
        (((Ioc X (2*X)).filter (fun n => Nat.lcm p (Nat.lcm d1 d2) ∣ F F7 n)).card : ℝ) := by
    simp_rw [selbergW_expand]
    rw [sum_comm]
    refine sum_congr rfl fun d1 _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d2 _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    congr 3
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hn,hpn⟩,hln⟩
      exact ⟨hn,Nat.lcm_dvd hpn hln⟩
    · rintro ⟨hn,hpln⟩
      exact ⟨⟨hn,(Nat.dvd_lcm_left _ _).trans hpln⟩,(Nat.dvd_lcm_right _ _).trans hpln⟩
  rw [hswap]
  have hdiag := selberg_diag_prime F7 R p hp
  have hmain_eq : (X : ℝ)*gF F7 p *
      ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r =
      (X : ℝ)*∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
        lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2)) := by
    rw [hdiag]; ring
  rw [hmain_eq,Finset.mul_sum]
  simp_rw [Finset.mul_sum,← sum_sub_distrib]
  calc |∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
          (lam F7 R d1*lam F7 R d2 *
            (((Ioc X (2*X)).filter (fun n => Nat.lcm p (Nat.lcm d1 d2) ∣ F F7 n)).card : ℝ) -
           (X : ℝ)*(lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2))))|
      ≤ ∑ d1 ∈ sfLE F7 R,∑ d2 ∈ sfLE F7 R,
          |lam F7 R d1*lam F7 R d2 *
            (((Ioc X (2*X)).filter (fun n => Nat.lcm p (Nat.lcm d1 d2) ∣ F F7 n)).card : ℝ) -
           (X : ℝ)*(lam F7 R d1*lam F7 R d2*gF F7 (Nat.lcm p (Nat.lcm d1 d2)))| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _d1 ∈ sfLE F7 R,∑ _d2 ∈ sfLE F7 R,
          C_om*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by
        apply sum_le_sum; intro d1 hd1
        apply sum_le_sum; intro d2 hd2
        have hsf1 := (mem_filter.mp hd1).2.1
        have hsf2 := (mem_filter.mp hd2).2.1
        have hI1 := mem_Icc.mp (mem_filter.mp hd1).1
        have hI2 := mem_Icc.mp (mem_filter.mp hd2).1
        have hsf_lcm := squarefree_lcm hp.squarefree (squarefree_lcm hsf1 hsf2)
        let D := Nat.lcm p (Nat.lcm d1 d2)
        have hrew : lam F7 R d1*lam F7 R d2 *
              (((Ioc X (2*X)).filter (fun n => D ∣ F F7 n)).card : ℝ) -
            (X : ℝ)*(lam F7 R d1*lam F7 R d2*gF F7 D) =
            lam F7 R d1*lam F7 R d2 *
              ((((Ioc X (2*X)).filter (fun n => D ∣ F F7 n)).card : ℝ) -
                (X : ℝ)*((omegaD F7 D : ℝ)/(D : ℝ))) := by
          unfold gF; ring
        rw [hrew,abs_mul,abs_mul]
        have hl1 := abs_lam_le_Hsum_sq F7 (d := d1) hR
        have hl2 := abs_lam_le_Hsum_sq F7 (d := d2) hR
        have hcnt := count_dvd_F_Ioc F7 X D hsf_lcm
        have hom := hCom D hsf_lcm
        have hD_le : (D : ℝ)≤ (p : ℝ)*(R : ℝ)^2 := by
          have h1 : Nat.lcm d1 d2≤ d1*d2 := Nat.le_of_dvd (Nat.mul_pos hI1.1 hI2.1)
            (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
          have h2 : D≤ p*Nat.lcm d1 d2 := Nat.le_of_dvd
            (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero (Nat.lcm_ne_zero hsf1.ne_zero hsf2.ne_zero)))
            (Nat.lcm_dvd (dvd_mul_right p _) (dvd_mul_left _ p))
          have h3 : d1*d2≤ R*R := Nat.mul_le_mul hI1.2 hI2.2
          have hnat : D≤ p*(R*R) := h2.trans (Nat.mul_le_mul_left p (h1.trans h3))
          have hcast : (D : ℝ)≤ (p : ℝ)*((R : ℝ)*(R : ℝ)) := by exact_mod_cast hnat
          linarith [sq (R : ℝ)]
        have hrpow_le : (D : ℝ)^((1 : ℝ)/100)≤ ((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100) :=
          rpow_le_rpow (Nat.cast_nonneg _) hD_le (by norm_num)
        have hprod_lam : |lam F7 R d1| * |lam F7 R d2| ≤ (Hsum F7 R)^4 := by
          calc |lam F7 R d1| * |lam F7 R d2| ≤ (Hsum F7 R)^2*(Hsum F7 R)^2 :=
                mul_le_mul hl1 hl2 (abs_nonneg _) (sq_nonneg _)
            _ = (Hsum F7 R)^4 := by ring
        have hcnt_le : |(((Ioc X (2*X)).filter (fun n => D ∣ F F7 n)).card : ℝ) -
            (X : ℝ)*((omegaD F7 D : ℝ)/(D : ℝ))| ≤
            C_om*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100) :=
          hcnt.trans (hom.trans (mul_le_mul_of_nonneg_left hrpow_le hCom_pos.le))
        calc |lam F7 R d1| * |lam F7 R d2| *
              |(((Ioc X (2*X)).filter (fun n => D ∣ F F7 n)).card : ℝ) -
                (X : ℝ)*((omegaD F7 D : ℝ)/(D : ℝ))|
            ≤ (Hsum F7 R)^4*(C_om*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)) :=
              mul_le_mul hprod_lam hcnt_le (abs_nonneg _) (by positivity)
          _ = C_om*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by ring
    _ ≤ C_om*(R : ℝ)^2*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by
        have hcard : ((sfLE F7 R).card : ℝ)≤ (R : ℝ) := by
          have hsub : sfLE F7 R ⊆ Icc 1 R := filter_subset _ _
          have h1 : (sfLE F7 R).card≤ (Icc 1 R).card := card_le_card hsub
          rw [Nat.card_Icc] at h1
          exact_mod_cast (show (sfLE F7 R).card≤ R by omega)
        simp only [sum_const,nsmul_eq_mul]
        have hnn : 0≤ C_om*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by positivity
        have hsq : ((sfLE F7 R).card : ℝ)*((sfLE F7 R).card : ℝ)≤ (R : ℝ)^2 := by
          rw [sq]; exact mul_le_mul hcard hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        calc ((sfLE F7 R).card : ℝ)*(((sfLE F7 R).card : ℝ)*(C_om*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4))
            = (((sfLE F7 R).card : ℝ)*((sfLE F7 R).card : ℝ))*(C_om*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4) := by ring
          _ ≤ (R : ℝ)^2*(C_om*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4) :=
              mul_le_mul_of_nonneg_right hsq hnn
          _ = C_om*(R : ℝ)^2*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 := by ring

lemma selbergW_le_of_rough_primeFactors_le_27 (F7 : Form7) {R B n : ℕ}
    (hR : 2≤ R) (hB : 6000≤ B) (hn : 0< n)
    (hrough : ∀ p ∈ (F F7 n).primeFactors,B< p)
    (hcard : (F F7 n).primeFactors.card≤ 27) :
    selbergW F7 R n≤ ((2 : ℝ)^28*Hsum F7 R)^2 := by
  have hcnt : ((sfLE F7 R).filter (fun d => d ∣ F F7 n)).card≤ 2^27 := by
    have hinj : Set.InjOn Nat.primeFactors ↑((sfLE F7 R).filter (fun d => d ∣ F F7 n)) := by
      intro d1 hd1 d2 hd2 heq
      have hsf1 := (mem_filter.mp (mem_filter.mp hd1).1).2.1
      have hsf2 := (mem_filter.mp (mem_filter.mp hd2).1).2.1
      rw [← Nat.prod_primeFactors_of_squarefree hsf1,← Nat.prod_primeFactors_of_squarefree hsf2,heq]
    have himg : ((sfLE F7 R).filter (fun d => d ∣ F F7 n)).image Nat.primeFactors ⊆
        (F F7 n).primeFactors.powerset := by
      intro s hs
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
      rw [mem_powerset]
      exact Nat.primeFactors_mono (mem_filter.mp hd).2 (F_pos F7 hn).ne'
    calc ((sfLE F7 R).filter (fun d => d ∣ F F7 n)).card
        = (((sfLE F7 R).filter (fun d => d ∣ F F7 n)).image Nat.primeFactors).card :=
          (card_image_of_injOn hinj).symm
      _ ≤ (F F7 n).primeFactors.powerset.card := card_le_card himg
      _ = 2^(F F7 n).primeFactors.card := card_powerset _
      _ ≤ 2^27 := Nat.pow_le_pow_right (by norm_num) hcard
  have habs : |∑ d ∈ (sfLE F7 R).filter (fun d => d ∣ F F7 n),lam F7 R d| ≤
      (2 : ℝ)^28*Hsum F7 R := by
    calc |∑ d ∈ (sfLE F7 R).filter (fun d => d ∣ F F7 n),lam F7 R d|
        ≤ ∑ d ∈ (sfLE F7 R).filter (fun d => d ∣ F F7 n),|lam F7 R d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ (sfLE F7 R).filter (fun d => d ∣ F F7 n),(2*Hsum F7 R) := by
          apply sum_le_sum; intro d hd
          obtain ⟨hd_sf,hdF⟩ := mem_filter.mp hd
          have hsub : d.primeFactors ⊆ (F F7 n).primeFactors :=
            Nat.primeFactors_mono hdF (F_pos F7 hn).ne'
          exact abs_lam_le_two_Hsum F7 hR hB hd_sf (fun p hp => hrough p (hsub hp))
            ((card_le_card hsub).trans hcard)
      _ = (((sfLE F7 R).filter (fun d => d ∣ F F7 n)).card : ℝ)*(2*Hsum F7 R) := by
          rw [sum_const,nsmul_eq_mul]
      _ ≤ (2 : ℝ)^27*(2*Hsum F7 R) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (mul_nonneg (by norm_num) (Hsum_nonneg F7 R))
      _ = (2 : ℝ)^28*Hsum F7 R := by ring
  unfold selbergW
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

def sfBin (F7 : Form7) (B j : ℕ) : Finset ℕ :=
  if j=0 then sfLE F7 B else sfLE F7 (B^(j+1)) \ sfLE F7 (B^j)

lemma sum_sfLE_eq_sum_sfBin (F7 : Form7) {B : ℕ} (hB : 2≤ B) (f : ℕ → ℝ) :
    ∑ r ∈ sfLE F7 (B^100),f r=∑ j ∈ Finset.range 100,∑ r ∈ sfBin F7 B j,f r := by
  suffices h : ∀ m : ℕ,1≤ m →
      ∑ r ∈ sfLE F7 (B^m),f r=∑ j ∈ Finset.range m,∑ r ∈ sfBin F7 B j,f r by
    exact h 100 (by norm_num)
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp [sfBin]
    · rw [sum_range_succ,← ih (by omega)]
      have hsub : sfLE F7 (B^(m+1)) ⊆ sfLE F7 (B^(m+2)) := by
        intro r hr
        rw [sfLE,mem_filter,mem_Icc] at hr ⊢
        exact ⟨⟨hr.1.1,hr.1.2.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩,hr.2⟩
      simp only [sfBin,Nat.succ_ne_zero,↓reduceIte]
      rw [sum_sdiff_eq_sub hsub]
      ring

lemma Hsum_sfBin_bound (F7 : Form7) {C_P M0 : ℝ} (_hCP : 0< C_P) (hM0 : 0< M0)
    (hH : ∀ u : ℕ,2≤ u → |Hsum F7 u - C_P*(log u)^7| ≤ M0*(log u+1)^6)
    {B j : ℕ} (hB : 2≤ B) (hj : j< 100) :
    |∑ r ∈ sfBin F7 B j,(1 : ℝ)/phiG F7 r -
      C_P*((wInt j : ℝ)/(100 : ℝ)^7)*(log ((B^100 : ℕ) : ℝ))^7| ≤
      2*M0*(log ((B^100 : ℕ) : ℝ)+1)^6 := by
  have hlogR : log ((B^100 : ℕ) : ℝ)=100*log (B : ℝ) := by
    rw [Nat.cast_pow,log_pow]; norm_num
  have hlogB_pos : 0< log (B : ℝ) := log_pos (by exact_mod_cast (show 1< B by omega))
  have hlog_pow : ∀ t : ℕ,log ((B^t : ℕ) : ℝ) =
      ((t : ℝ)/100)*log ((B^100 : ℕ) : ℝ) := by
    intro t
    rw [Nat.cast_pow,log_pow,hlogR]
    ring
  have hw_cast : (wInt j : ℝ)=((j+1 : ℕ) : ℝ)^7 - (j : ℝ)^7 := by
    unfold wInt; push_cast; ring
  by_cases hj0 : j=0
  · subst hj0
    simp only [sfBin,↓reduceIte]
    have hsum_eq : ∑ r ∈ sfLE F7 B,(1 : ℝ)/phiG F7 r=Hsum F7 B := rfl
    rw [hsum_eq]
    have hb := hH B hB
    have hlog1 : log (B : ℝ)=((1 : ℝ)/100)*log ((B^100 : ℕ) : ℝ) := by
      rw [Nat.cast_pow,log_pow]; ring
    have hmain : C_P*(log (B : ℝ))^7 =
        C_P*((wInt 0 : ℝ)/(100 : ℝ)^7)*(log ((B^100 : ℕ) : ℝ))^7 := by
      rw [hlog1,hw_cast]; simp; ring
    rw [← hmain]
    have hleR : log (B : ℝ)≤ log ((B^100 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast Nat.le_self_pow (by norm_num) B)
    have hpow6 : (log (B : ℝ)+1)^6≤ (log ((B^100 : ℕ) : ℝ)+1)^6 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 6
    have h1 := hb.trans (mul_le_mul_of_nonneg_left hpow6 hM0.le)
    have hnn : 0≤ M0*(log ((B^100 : ℕ) : ℝ)+1)^6 := by positivity
    linarith
  · simp only [sfBin,hj0,↓reduceIte]
    have hsub : sfLE F7 (B^j) ⊆ sfLE F7 (B^(j+1)) := by
      intro r hr
      rw [sfLE,mem_filter,mem_Icc] at hr ⊢
      exact ⟨⟨hr.1.1,hr.1.2.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩,hr.2⟩
    have hsum_eq : ∑ r ∈ sfLE F7 (B^(j+1)) \ sfLE F7 (B^j),(1 : ℝ)/phiG F7 r =
        Hsum F7 (B^(j+1)) - Hsum F7 (B^j) :=
      sum_sdiff_eq_sub hsub
    rw [hsum_eq]
    have hge2_a : 2≤ B^j := le_trans hB (Nat.le_self_pow (by omega) B)
    have hge2_b : 2≤ B^(j+1) := le_trans hB (Nat.le_self_pow (by omega) B)
    have ha := hH (B^j) hge2_a
    have hb := hH (B^(j+1)) hge2_b
    have hmain : C_P*(log ((B^(j+1) : ℕ) : ℝ))^7 -
        C_P*(log ((B^j : ℕ) : ℝ))^7 =
        C_P*((wInt j : ℝ)/(100 : ℝ)^7)*(log ((B^100 : ℕ) : ℝ))^7 := by
      rw [hlog_pow (j+1),hlog_pow j,hw_cast]
      ring
    rw [← hmain]
    have hrew : (Hsum F7 (B^(j+1)) - Hsum F7 (B^j)) -
        (C_P*(log ((B^(j+1) : ℕ) : ℝ))^7 -
          C_P*(log ((B^j : ℕ) : ℝ))^7) =
        (Hsum F7 (B^(j+1)) - C_P*(log ((B^(j+1) : ℕ) : ℝ))^7) -
        (Hsum F7 (B^j) - C_P*(log ((B^j : ℕ) : ℝ))^7) := by ring
    rw [hrew]
    have htri := abs_sub
      (Hsum F7 (B^(j+1)) - C_P*(log ((B^(j+1) : ℕ) : ℝ))^7)
      (Hsum F7 (B^j) - C_P*(log ((B^j : ℕ) : ℝ))^7)
    have hle_b : log ((B^(j+1) : ℕ) : ℝ)≤ log ((B^100 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega))
    have hle_a : log ((B^j : ℕ) : ℝ)≤ log ((B^100 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega))
    have hpb6 : (log ((B^(j+1) : ℕ) : ℝ)+1)^6 ≤
        (log ((B^100 : ℕ) : ℝ)+1)^6 :=
      pow_le_pow_left₀ (by rw [hlog_pow]; positivity) (by linarith) 6
    have hpa6 : (log ((B^j : ℕ) : ℝ)+1)^6 ≤
        (log ((B^100 : ℕ) : ℝ)+1)^6 :=
      pow_le_pow_left₀ (by rw [hlog_pow]; positivity) (by linarith) 6
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hpb6 hM0.le)
    have ha' := ha.trans (mul_le_mul_of_nonneg_left hpa6 hM0.le)
    linarith

lemma sfBin_log_bounds (F7 : Form7) {B j r : ℕ} (hB : 2≤ B) (hj : j< 100)
    (hr : r ∈ sfBin F7 B j) :
    ((99 - (j : ℝ))/100)≤ 1 - log (r : ℝ)/log ((B^100 : ℕ) : ℝ) ∧
    1 - log (r : ℝ)/log ((B^100 : ℕ) : ℝ)≤ ((100 - (j : ℝ))/100) := by
  have hlogR : log ((B^100 : ℕ) : ℝ)=100*log (B : ℝ) := by
    rw [Nat.cast_pow,log_pow]; norm_num
  have hlogB_pos : 0< log (B : ℝ) := log_pos (by exact_mod_cast (show 1< B by omega))
  have hlogR_pos : 0< log ((B^100 : ℕ) : ℝ) := by rw [hlogR]; positivity
  by_cases hj0 : j=0
  · subst hj0
    simp only [sfBin,↓reduceIte,sfLE,mem_filter,mem_Icc] at hr
    have hr_pos : (0 : ℝ)< r := Nat.cast_pos.mpr hr.1.1
    have hlo : 0≤ log (r : ℝ) := log_nonneg (by exact_mod_cast hr.1.1)
    have hhi : log (r : ℝ)≤ log (B : ℝ) :=
      log_le_log hr_pos (by exact_mod_cast hr.1.2)
    constructor
    · rw [hlogR]
      have : log (r : ℝ)/(100*log (B : ℝ))≤ 1/100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      push_cast; linarith
    · have : 0≤ log (r : ℝ)/log ((B^100 : ℕ) : ℝ) := div_nonneg hlo hlogR_pos.le
      simp only [Nat.cast_zero,sub_zero]; linarith
  · simp only [sfBin,hj0,↓reduceIte,Finset.mem_sdiff,sfLE,mem_filter,mem_Icc] at hr
    obtain ⟨⟨⟨hr1,hr_hi⟩,hsf⟩,hnot⟩ := hr
    have hr_gt : B^j< r := by
      by_contra! hle
      exact hnot ⟨⟨hr1,hle⟩,hsf⟩
    have hr_pos : (0 : ℝ)< r := Nat.cast_pos.mpr hr1
    have hlo : (j : ℝ)*log (B : ℝ)≤ log (r : ℝ) := by
      have h := log_le_log (by positivity : (0 : ℝ)< ((B^j : ℕ) : ℝ))
        (by exact_mod_cast hr_gt.le : ((B^j : ℕ) : ℝ)≤ (r : ℝ))
      rwa [Nat.cast_pow,log_pow] at h
    have hhi : log (r : ℝ)≤ ((j+1 : ℕ) : ℝ)*log (B : ℝ) := by
      have h := log_le_log hr_pos (by exact_mod_cast hr_hi : (r : ℝ)≤ ((B^(j+1) : ℕ) : ℝ))
      rwa [Nat.cast_pow,log_pow] at h
    constructor
    · rw [hlogR]
      have : log (r : ℝ)/(100*log (B : ℝ))≤ ((j+1 : ℕ) : ℝ)/100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        push_cast at hhi ⊢; linarith
      push_cast at this ⊢; linarith
    · rw [hlogR]
      have : (j : ℝ)/100≤ log (r : ℝ)/(100*log (B : ℝ)) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith

def I0LoR : ℝ := (I0LoInt : ℝ)/(100 : ℝ)^9
def J2UbR : ℝ := 7*((logUbInt 9 5 : ℝ)/(Dscale : ℝ) - 4/9)
def numHiR : ℝ := (Term2Int : ℝ)/(54*(100 : ℝ)^10*(Dscale : ℝ))
def KP0constSbad (Sbad : Finset ℕ) : ℝ :=
  ∑ p ∈ Sbad,(7 : ℝ)*(log (p : ℝ))^3/(p : ℝ)

lemma KP0constSbad_nonneg (Sbad : Finset ℕ) (hS_prime : ∀ p ∈ Sbad,p.Prime) :
    0≤ KP0constSbad Sbad := by
  unfold KP0constSbad
  apply sum_nonneg; intro p hp
  have hpp := hS_prime p hp
  have := log_nonneg (by exact_mod_cast hpp.one_le : (1 : ℝ)≤ (p : ℝ))
  positivity
lemma margin_real_ge :
    (1/200 : ℝ)≤ (28 - 140/9 - J2UbR)*I0LoR - numHiR - 98/10000 := by
  have hD_pos : (0 : ℝ)< (Dscale : ℝ) := by norm_num [Dscale]
  have hZ : (TargetInt : ℝ)≤ (Term1Int : ℝ) - (Term2Int : ℝ) - (Term3Int : ℝ) := by
    exact_mod_cast margin_int_ge
  have hden_pos : (0 : ℝ)< 54*(100 : ℝ)^10*(Dscale : ℝ) := by positivity
  have hdiv := div_le_div_of_nonneg_right hZ hden_pos.le
  have h1 : (TargetInt : ℝ)/(54*(100 : ℝ)^10*(Dscale : ℝ))=1/200 := by
    unfold TargetInt; push_cast; field_simp; ring
  have h2 : (Term1Int : ℝ)/(54*(100 : ℝ)^10*(Dscale : ℝ)) =
      (28 - 140/9 - J2UbR)*I0LoR := by
    unfold Term1Int J2CoeffInt I0LoR J2UbR; push_cast; field_simp; ring
  have h3 : (Term3Int : ℝ)/(54*(100 : ℝ)^10*(Dscale : ℝ))=98/10000 := by
    unfold Term3Int; push_cast; field_simp; ring
  rw [sub_div,sub_div,h1,h2,h3] at hdiv
  exact hdiv

lemma J2coeff_pos : 0< 28 - 140/9 - J2UbR := by
  have hD_pos : (0 : ℝ)< (Dscale : ℝ) := by norm_num [Dscale]
  have hZ : (0 : ℝ)< (J2CoeffInt : ℝ) := by exact_mod_cast J2CoeffInt_pos
  have heq : 28 - 140/9 - J2UbR=(J2CoeffInt : ℝ)/(9*(Dscale : ℝ)) := by
    unfold J2CoeffInt J2UbR; push_cast; field_simp; ring
  rw [heq]; positivity

lemma sfBin_subset_sfLE (F7 : Form7) {B j : ℕ} (hB : 2≤ B) (hj : j< 100) :
    sfBin F7 B j ⊆ sfLE F7 (B^100) := by
  intro r hr
  by_cases hj0 : j=0
  · subst hj0
    simp only [sfBin,↓reduceIte,sfLE,mem_filter,mem_Icc] at hr ⊢
    exact ⟨⟨hr.1.1,hr.1.2.trans (Nat.le_self_pow (by norm_num) B)⟩,hr.2⟩
  · simp only [sfBin,hj0,↓reduceIte,Finset.mem_sdiff,sfLE,mem_filter,mem_Icc] at hr ⊢
    exact ⟨⟨hr.1.1.1,hr.1.1.2.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩,hr.1.2⟩

lemma Isf_lower_bound (F7 : Form7) {C_P M0 : ℝ} (hCP : 0< C_P) (hM0 : 0< M0)
    (hH : ∀ u : ℕ,2≤ u → |Hsum F7 u - C_P*(log u)^7| ≤ M0*(log u+1)^6)
    {B : ℕ} (hB : 2≤ B) :
    C_P*I0LoR*(log ((B^100 : ℕ) : ℝ))^7 -
      100*(2*M0)*(log ((B^100 : ℕ) : ℝ)+1)^6 ≤
    ∑ r ∈ sfLE F7 (B^100),(zW F7 (B^100) r)^2/phiG F7 r := by
  let R := B^100
  let logR := log (R : ℝ)
  rw [sum_sfLE_eq_sum_sfBin F7 hB]
  have hbin_lo : ∀ j ∈ Finset.range 100,
      ((99 - (j : ℝ))/100)^2*(C_P*((wInt j : ℝ)/(100 : ℝ)^7)*logR^7 -
        2*M0*(logR+1)^6) ≤
      ∑ r ∈ sfBin F7 B j,(zW F7 R r)^2/phiG F7 r := by
    intro j hj
    have hj100 : j< 100 := mem_range.mp hj
    have hsum_ge : ((99 - (j : ℝ))/100)^2*∑ r ∈ sfBin F7 B j,(1 : ℝ)/phiG F7 r ≤
        ∑ r ∈ sfBin F7 B j,(zW F7 R r)^2/phiG F7 r := by
      rw [Finset.mul_sum]
      apply sum_le_sum; intro r hr
      rw [zW_sq_eq F7 (sfBin_subset_sfLE F7 hB hj100 hr)]
      have hb := (sfBin_log_bounds F7 hB hj100 hr).1
      have hnn : 0≤ (99 - (j : ℝ))/100 := by
        have : (j : ℝ)≤ 99 := by exact_mod_cast (show j≤ 99 by omega)
        linarith
      have hsq := pow_le_pow_left₀ hnn hb 2
      calc ((99 - (j : ℝ))/100)^2*(1/phiG F7 r)
          = ((99 - (j : ℝ))/100)^2/phiG F7 r := by ring
        _ ≤ (1 - log (r : ℝ)/logR)^2/phiG F7 r :=
            div_le_div_of_nonneg_right hsq (phiG_pos F7 r).le
    have hHbin := (abs_le.mp (Hsum_sfBin_bound F7 hCP hM0 hH hB hj100)).1
    exact (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)).trans hsum_ge
  have htot := sum_le_sum hbin_lo
  have hrew : ∑ j ∈ Finset.range 100,
      ((99 - (j : ℝ))/100)^2*(C_P*((wInt j : ℝ)/(100 : ℝ)^7)*logR^7 -
        2*M0*(logR+1)^6) =
      C_P*I0LoR*logR^7 -
      (∑ j ∈ Finset.range 100,((99 - (j : ℝ))/100)^2)*(2*M0*(logR+1)^6) := by
    simp_rw [mul_sub,sum_sub_distrib,← sum_mul]
    congr 1
    unfold I0LoR I0LoInt; push_cast
    rw [sum_div,Finset.mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => by ring
  rw [hrew] at htot
  have hsq100 : ∑ j ∈ Finset.range 100,((99 - (j : ℝ))/100)^2≤ 100 := by
    calc ∑ j ∈ Finset.range 100,((99 - (j : ℝ))/100)^2
        ≤ ∑ _j ∈ Finset.range 100,(1 : ℝ) := by
          apply sum_le_sum; intro j hj
          have hj99 : (j : ℝ)≤ 99 := by exact_mod_cast (show j≤ 99 by have := mem_range.mp hj; omega)
          have hj0 : (0 : ℝ)≤ j := Nat.cast_nonneg j
          nlinarith
      _ = 100 := by simp
  have hlogR_nn : 0≤ logR := log_nonneg (by exact_mod_cast (one_le_pow₀ (by omega : 1≤ B)))
  have hnn6 : 0≤ 2*M0*(logR+1)^6 := by positivity
  nlinarith only [htot,hsq100,hnn6]

lemma small_primes_upper_bound (F7 : Form7) {C_P M0 C2 : ℝ}
    (hCP : 0< C_P) (hM0 : 0< M0) (hC2_pos : 0< C2)
    (hH : ∀ u : ℕ,2≤ u → |Hsum F7 u - C_P*(log u)^7| ≤ M0*(log u+1)^6)
    (hC2 : ∀ n : ℕ,2≤ n → ∑ p ∈ Nat.primesLE n,(log p)^2/(p : ℝ) ≤
      (1/2)*(log n)^2+C2*(log n+1))
    {B : ℕ} (hB : Bmin F7≤ B)
    (hH_R_le : Hsum F7 (B^100)≤ (2*C_P)*(log ((B^100 : ℕ) : ℝ))^7) :
    28*∑ p ∈ Nat.primesLE B,gF F7 p *
      ∑ r ∈ (sfLE F7 (B^100)).filter (fun r => ¬ p ∣ r),
        (zW F7 (B^100) r+zW F7 (B^100) (p*r))^2/phiG F7 r ≤
    (98/10000)*C_P*(log ((B^100 : ℕ) : ℝ))^7 +
    (28*7*C2*(2*C_P)+28*4*(2*M0))*(log ((B^100 : ℕ) : ℝ)+1)^6 := by
  have hB6000 : 6000≤ B := (le_max_left _ _).trans hB
  let R := B^100
  let logR := log (R : ℝ)
  let logB := log (B : ℝ)
  have hB2 : 2≤ B := by omega
  have hR2 : 2≤ R := le_trans hB2 (Nat.le_self_pow (by norm_num) B)
  have hlogB_pos : 0< logB := log_pos (by exact_mod_cast (show 1< B by omega))
  have hlogR_eq : logR=100*logB := by dsimp only [logR,R,logB]; rw [Nat.cast_pow,log_pow]; norm_num
  have hlogB_ge1 : 1≤ logB := by
    have h3 : exp 1< 3 := exp_one_lt_d9.trans (by norm_num)
    have hB3 : (3 : ℝ)≤ B := by exact_mod_cast (show 3≤ B by omega)
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith)
  have hlogR_pos : 0< logR := by rw [hlogR_eq]; positivity
  have hstep1 : ∑ p ∈ Nat.primesLE B,gF F7 p *
      ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r ≤
      (7/logR^2*∑ p ∈ Nat.primesLE B,(log (p : ℝ))^2/(p : ℝ))*Hsum F7 R := by
    rw [Finset.mul_sum,sum_mul]
    apply sum_le_sum; intro p hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    by_cases hom : 0< omegaP F7 p
    · have hgp_le : gF F7 p≤ 7/(p : ℝ) := by
        rw [gF_prime F7 hprime]
        exact div_le_div_of_nonneg_right (by exact_mod_cast omegaP_le_seven F7 hprime) (Nat.cast_nonneg p)
      have hinner_le : ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),
          (zW F7 R r+zW F7 R (p*r))^2/phiG F7 r≤ (log (p : ℝ)/logR)^2*Hsum F7 R := by
        unfold Hsum; rw [Finset.mul_sum]
        calc ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r
            ≤ ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(log (p : ℝ)/logR)^2*(1/phiG F7 r) := by
              apply sum_le_sum; intro r hr
              have hr_mem := (mem_filter.mp hr).1
              have hr_nd := (mem_filter.mp hr).2
              rw [zW_add_sq_eq F7 hR2 hprime hom hr_mem hr_nd]
              have hr_Icc := mem_Icc.mp (mem_filter.mp hr_mem).1
              have hmin_nn : 0≤ min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR) := by
                have h1 : 0≤ log (p : ℝ)/logR :=
                  div_nonneg (log_nonneg (by exact_mod_cast hprime.one_le)) hlogR_pos.le
                have h2 : log (r : ℝ)/logR≤ 1 := (div_le_one hlogR_pos).mpr
                  (log_le_log (by exact_mod_cast hr_Icc.1) (by exact_mod_cast hr_Icc.2))
                exact le_min h1 (by linarith)
              have hsq := pow_le_pow_left₀ hmin_nn (min_le_left _ _) 2
              calc (min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR))^2/phiG F7 r
                  ≤ (log (p : ℝ)/logR)^2/phiG F7 r := div_le_div_of_nonneg_right hsq (phiG_pos F7 r).le
                _ = (log (p : ℝ)/logR)^2*(1/phiG F7 r) := by ring
          _ ≤ ∑ r ∈ sfLE F7 R,(log (p : ℝ)/logR)^2*(1/phiG F7 r) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                fun r _ _ => mul_nonneg (sq_nonneg _) (div_nonneg zero_le_one (phiG_pos F7 r).le)
      calc gF F7 p*∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r
          ≤ (7/(p : ℝ))*((log (p : ℝ)/logR)^2*Hsum F7 R) :=
            mul_le_mul hgp_le hinner_le
              (sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (phiG_pos F7 r).le) (by positivity)
        _ = 7/logR^2*(log (p : ℝ)^2/(p : ℝ))*Hsum F7 R := by ring
    · have hom0 : omegaP F7 p=0 := by omega
      rw [gF_prime F7 hprime,hom0]
      simp only [Nat.cast_zero,zero_div,zero_mul]
      have hHnn := Hsum_nonneg F7 R
      positivity
  have hsqB := hC2 B hB2
  have hH_R_ub : Hsum F7 R≤ C_P*logR^7+M0*(logR+1)^6 := by
    have := (abs_le.mp (hH R hR2)).2; linarith
  have hsumB_le : 7/logR^2*∑ p ∈ Nat.primesLE B,(log (p : ℝ))^2/(p : ℝ) ≤
      7/20000+7*C2/logR := by
    have h1 : 7/logR^2*((1/2)*logB^2+C2*(logB+1)) =
        7/20000+7*C2*(logB+1)/logR^2 := by
      rw [hlogR_eq]; field_simp [hlogB_pos.ne']; ring
    have h2 : logB+1≤ logR := by linarith only [hlogR_eq,hlogB_ge1]
    have h3 : 7*C2*(logB+1)/logR^2≤ 7*C2/logR := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlogR_pos) hlogR_pos]
      have h2' : (logB+1)*logR≤ logR^2 := by nlinarith only [h2,hlogR_pos]
      nlinarith only [hC2_pos,h2']
    have h4 : 7/logR^2*∑ p ∈ Nat.primesLE B,(log (p : ℝ))^2/(p : ℝ) ≤
        7/logR^2*((1/2)*logB^2+C2*(logB+1)) :=
      mul_le_mul_of_nonneg_left hsqB (by positivity)
    linarith only [h1,h3,h4]
  have hprod_le : (7/20000+7*C2/logR)*Hsum F7 R ≤
      (7/20000)*C_P*logR^7+(7*C2*(2*C_P)+4*(2*M0))*(logR+1)^6 := by
    have h1 : (7/20000)*Hsum F7 R≤ (7/20000)*C_P*logR^7 +
        (7/20000)*M0*(logR+1)^6 := by linarith only [hH_R_ub]
    have h2 : (7*C2/logR)*Hsum F7 R≤ 7*C2*(2*C_P)*logR^6 := by
      calc (7*C2/logR)*Hsum F7 R≤ (7*C2/logR)*((2*C_P)*logR^7) :=
            mul_le_mul_of_nonneg_left hH_R_le (by positivity)
        _ = 7*C2*(2*C_P)*logR^6 := by field_simp [hlogR_pos.ne']
    have h6 : logR^6≤ (logR+1)^6 := pow_le_pow_left₀ hlogR_pos.le (by linarith) 6
    have hCH_nn : 0≤ 7*C2*(2*C_P) := by positivity
    have hnn6 : 0≤ (logR+1)^6 := by positivity
    nlinarith only [h1,h2,h6,hCH_nn,hnn6,hM0]
  have hcomb := hstep1.trans (mul_le_mul_of_nonneg_right hsumB_le (Hsum_nonneg F7 R)) |>.trans hprod_le
  linarith only [hcomb]

lemma upper_primes_upper_bound (F7 : Form7) {C4 C5 : ℝ} (_hC4_pos : 0< C4) (hC5_pos : 0< C5)
    (hC4 : ∀ a b : ℕ,2≤ a → a≤ b →
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) ≤
        log (log b/log a)+C4/log a)
    (hC5 : ∀ a b : ℕ,2≤ a → a≤ b →
      log b - log a - C5 ≤
        ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,log p/(p : ℝ))
    {B : ℕ} (hB : Bmin F7≤ B) :
    ∑ p ∈ Nat.primesLE (B^180) \ Nat.primesLE (B^100),
      (1 - log (p : ℝ)/log ((B^180 : ℕ) : ℝ))*(gF F7 p *
        ∑ r ∈ (sfLE F7 (B^100)).filter (fun r => ¬ p ∣ r),
          (zW F7 (B^100) r+zW F7 (B^100) (p*r))^2/phiG F7 r) ≤
    (J2UbR+(7*C4+7*C5)/log ((B^100 : ℕ) : ℝ)) *
      (∑ r ∈ sfLE F7 (B^100),(zW F7 (B^100) r)^2/phiG F7 r) := by
  have hB6000 : 6000≤ B := (le_max_left _ _).trans hB
  have hBP0 : P0 F7< B := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans ((le_max_right _ _).trans hB))
  let R := B^100
  let y := B^180
  let logR := log (R : ℝ)
  let logy := log (y : ℝ)
  let logB := log (B : ℝ)
  let Isf := ∑ r ∈ sfLE F7 R,(zW F7 R r)^2/phiG F7 r
  have hB2 : 2≤ B := by omega
  have hR2 : 2≤ R := le_trans hB2 (Nat.le_self_pow (by norm_num) B)
  have hRy : R≤ y := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hlogB_pos : 0< logB := log_pos (by exact_mod_cast (show 1< B by omega))
  have hlogR_eq : logR=100*logB := by dsimp only [logR,R,logB]; rw [Nat.cast_pow,log_pow]; norm_num
  have hlogy_eq : logy=180*logB := by dsimp only [logy,y,logB]; rw [Nat.cast_pow,log_pow]; norm_num
  have hlogR_pos : 0< logR := by rw [hlogR_eq]; positivity
  have hlogy_pos : 0< logy := by rw [hlogy_eq]; positivity
  have hIsf_nn : 0≤ Isf := sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (phiG_pos F7 r).le
  have hstep1 : ∑ p ∈ Nat.primesLE y \ Nat.primesLE R,
      (1 - log (p : ℝ)/logy)*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) ≤
      (∑ p ∈ Nat.primesLE y \ Nat.primesLE R,(1 - log (p : ℝ)/logy)*(7/(p : ℝ)))*Isf := by
    rw [sum_mul]
    apply sum_le_sum; intro p hp
    obtain ⟨hpy,hnotR⟩ := Finset.mem_sdiff.mp hp
    have hprime := (Nat.mem_primesLE.mp hpy).2
    have hp_le_y := (Nat.mem_primesLE.mp hpy).1
    have hp_gt_R : R< p := by by_contra! hle; exact hnotR (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
    have hpP0 : P0 F7< p := lt_of_lt_of_le (lt_of_lt_of_le hBP0 (Nat.le_self_pow (by norm_num) B)) hp_gt_R.le
    have hgp : gF F7 p=7/(p : ℝ) := by rw [gF_prime F7 hprime,omegaP_eq_seven F7 hprime hpP0]; norm_num
    have hwt_nn : 0≤ 1 - log (p : ℝ)/logy := by
      have : log (p : ℝ)/logy≤ 1 := (div_le_one hlogy_pos).mpr
        (log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hp_le_y))
      linarith
    have hinner_le : ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),
        (zW F7 R r+zW F7 R (p*r))^2/phiG F7 r≤ Isf := by
      dsimp only [Isf]
      calc ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r
          = ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r)^2/phiG F7 r := by
            refine sum_congr rfl fun r hr => ?_
            have hr_Icc := mem_Icc.mp (mem_filter.mp (mem_filter.mp hr).1).1
            have hgt : ¬ p*r≤ R := by nlinarith
            simp [zW,hgt]
        _ ≤ ∑ r ∈ sfLE F7 R,(zW F7 R r)^2/phiG F7 r :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              fun r _ _ => div_nonneg (sq_nonneg _) (phiG_pos F7 r).le
    rw [hgp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinner_le (by positivity)) hwt_nn
  have hsum_coeff : ∑ p ∈ Nat.primesLE y \ Nat.primesLE R,
      (1 - log (p : ℝ)/logy)*(7/(p : ℝ))≤ J2UbR+(7*C4+7*C5)/logR := by
    have hrew : ∑ p ∈ Nat.primesLE y \ Nat.primesLE R,
        (1 - log (p : ℝ)/logy)*(7/(p : ℝ)) =
        7*(∑ p ∈ Nat.primesLE y \ Nat.primesLE R,(1 : ℝ)/(p : ℝ)) -
        (7/logy)*(∑ p ∈ Nat.primesLE y \ Nat.primesLE R,log (p : ℝ)/(p : ℝ)) := by
      rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun p _ => by ring
    rw [hrew]
    have hinv := hC4 R y hR2 hRy
    have hlogp := hC5 R y hR2 hRy
    have hrat : logy/logR=(9 : ℝ)/(5 : ℝ) := by
      rw [hlogy_eq,hlogR_eq]; field_simp [hlogB_pos.ne']; ring
    have hlog95 : log (logy/logR)≤ (logUbInt 9 5 : ℝ)/(Dscale : ℝ) := by
      rw [hrat]; exact real_log_div_le_logUbInt (by norm_num) (by norm_num)
    have hratio2 : (logy - logR)/logy=4/9 := by
      rw [hlogy_eq,hlogR_eq]; field_simp [hlogB_pos.ne']; ring
    have hC5_le : 7*C5/logy≤ 7*C5/logR :=
      div_le_div_of_nonneg_left (by positivity) hlogR_pos (by linarith only [hlogy_eq,hlogR_eq,hlogB_pos])
    have h2 : (7/logy)*(logy - logR - C5) ≤
        (7/logy)*∑ p ∈ Nat.primesLE y \ Nat.primesLE R,log (p : ℝ)/(p : ℝ) :=
      mul_le_mul_of_nonneg_left hlogp (by positivity)
    have h2rew : (7/logy)*(logy - logR - C5)=7*(4/9 : ℝ) - 7*C5/logy := by
      calc (7/logy)*(logy - logR - C5)=7*((logy - logR)/logy) - 7*C5/logy := by ring
        _ = 7*(4/9 : ℝ) - 7*C5/logy := by rw [hratio2]
    have hsplit7 : (7*C4+7*C5)/logR=7*(C4/logR)+7*C5/logR := by ring
    unfold J2UbR
    linarith only [hinv,hlog95,h2,h2rew,hC5_le,hsplit7]
  exact hstep1.trans (mul_le_mul_of_nonneg_right hsum_coeff hIsf_nn)

lemma lower_primes_bin_p_bound (F7 : Form7) (Sbad : Finset ℕ)
    (hS_prime : ∀ p ∈ Sbad,p.Prime) (hS_7 : ∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP F7 p=7)
    {C2 C3 C4 C5 : ℝ}
    (hC2_pos : 0< C2) (hC3_pos : 0< C3) (hC4_pos : 0< C4) (hC5_pos : 0< C5)
    (hC2 : ∀ n : ℕ,2≤ n → ∑ p ∈ Nat.primesLE n,(log p)^2/(p : ℝ) ≤
      (1/2)*(log n)^2+C2*(log n+1))
    (hC3 : ∀ n : ℕ,2≤ n → (1/3)*(log n)^3 - C3*(log n+1)^2 ≤
      ∑ p ∈ Nat.primesLE n,(log p)^3/(p : ℝ))
    (hC4 : ∀ a b : ℕ,2≤ a → a≤ b →
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) ≤
        log (log b/log a)+C4/log a)
    (hC5 : ∀ a b : ℕ,2≤ a → a≤ b →
      log b - log a - C5 ≤
        ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,log p/(p : ℝ))
    {B j : ℕ} (hB : Bmin F7≤ B) (hj100 : j< 100) :
    let R := B^100
    let y := B^180
    let s : ℝ := (100 - (j : ℝ))/100
    ∑ p ∈ Nat.primesLE R,(1 - log (p : ℝ)/log (y : ℝ))*gF F7 p *
      (min (log (p : ℝ)/log (R : ℝ)) s)^2 ≤
    (valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) +
    (14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14)/log (R : ℝ) := by
  dsimp only
  have hB6000 : 6000≤ B := (le_max_left _ _).trans hB
  have hBP0 : P0 F7< B := lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans ((le_max_right _ _).trans hB))
  let R := B^100
  let y := B^180
  let logR := log (R : ℝ)
  let logy := log (y : ℝ)
  let logB := log (B : ℝ)
  let s : ℝ := (100 - (j : ℝ))/100
  let Q := B^(100 - j)
  have hB2 : 2≤ B := by omega
  have hQ2 : 2≤ Q := le_trans hB2 (Nat.le_self_pow (by omega) B)
  have hQR : Q≤ R := Nat.pow_le_pow_right (by omega) (by omega)
  have hD_pos : (0 : ℝ)< (Dscale : ℝ) := by norm_num [Dscale]
  have hlogB_pos : 0< logB := log_pos (by exact_mod_cast (show 1< B by omega))
  have hlogB_ge1 : 1≤ logB := by
    have h3 : exp 1< 3 := exp_one_lt_d9.trans (by norm_num)
    have hB3 : (3 : ℝ)≤ B := by exact_mod_cast (show 3≤ B by omega)
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith)
  have hlogR_eq : logR=100*logB := by dsimp only [logR,R,logB]; rw [Nat.cast_pow,log_pow]; norm_num
  have hlogy_eq : logy=180*logB := by dsimp only [logy,y,logB]; rw [Nat.cast_pow,log_pow]; norm_num
  have hlogR_ge1 : 1≤ logR := by linarith only [hlogR_eq,hlogB_ge1]
  have hlogR_pos : 0< logR := by linarith only [hlogR_ge1]
  have hlogy_pos : 0< logy := by rw [hlogy_eq]; positivity
  have hs_pos : 0< s := by dsimp only [s]; have : (j : ℝ)< 100 := Nat.cast_lt.mpr hj100; linarith
  have hs_le1 : s≤ 1 := by dsimp only [s]; have : (0 : ℝ)≤ j := Nat.cast_nonneg j; linarith
  have hlogQ_eq : log (Q : ℝ)=s*logR := by
    dsimp only [Q,s]; rw [Nat.cast_pow,log_pow,hlogR_eq]
    rw [Nat.cast_sub (by omega : j≤ 100)]; push_cast; ring
  have hsubQ : Nat.primesLE Q ⊆ Nat.primesLE R := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hQR,hp.2⟩
  rw [← sum_sdiff hsubQ]
  have hpart1 : ∑ p ∈ Nat.primesLE Q,(1 - log (p : ℝ)/logy)*gF F7 p *
      (min (log (p : ℝ)/logR) s)^2 ≤
      7*(s^2/2 - (5/9 : ℝ)*s^3/3) +
      (14*C2+28*C3+KP0constSbad Sbad+14)/logR := by
    have h1 : ∑ p ∈ Nat.primesLE Q,(1 - log (p : ℝ)/logy)*gF F7 p *
        (min (log (p : ℝ)/logR) s)^2 ≤
        ∑ p ∈ Nat.primesLE Q,(1 - log (p : ℝ)/logy)*gF F7 p *
          (log (p : ℝ)/logR)^2 := by
      apply sum_le_sum; intro p hp
      have hprime := (Nat.mem_primesLE.mp hp).2
      have hple := (Nat.mem_primesLE.mp hp).1
      have hwt_nn : 0≤ 1 - log (p : ℝ)/logy := by
        have : log (p : ℝ)/logy≤ 1 := (div_le_one hlogy_pos).mpr
          (log_le_log (by exact_mod_cast hprime.pos)
            (by exact_mod_cast hple.trans (hQR.trans (Nat.pow_le_pow_right (by omega) (by norm_num)))))
        linarith
      have hmin_nn : 0≤ min (log (p : ℝ)/logR) s :=
        le_min (div_nonneg (log_nonneg (by exact_mod_cast hprime.one_le)) hlogR_pos.le) hs_pos.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_nn (min_le_left _ _) 2)
        (mul_nonneg hwt_nn (gF_nonneg F7 p))
    have h2 : ∑ p ∈ Nat.primesLE Q,(1 - log (p : ℝ)/logy)*gF F7 p *
        (log (p : ℝ)/logR)^2 ≤
        (7/logR^2)*(∑ p ∈ Nat.primesLE Q,(log (p : ℝ))^2/(p : ℝ)) -
        (7/(logy*logR^2))*(∑ p ∈ Nat.primesLE Q,(log (p : ℝ))^3/(p : ℝ)) +
        KP0constSbad Sbad/logR := by
      have hrew : (7/logR^2)*(∑ p ∈ Nat.primesLE Q,(log (p : ℝ))^2/(p : ℝ)) -
          (7/(logy*logR^2))*(∑ p ∈ Nat.primesLE Q,(log (p : ℝ))^3/(p : ℝ)) =
          ∑ p ∈ Nat.primesLE Q,(1 - log (p : ℝ)/logy)*(7/(p : ℝ)) *
            (log (p : ℝ)/logR)^2 := by
        rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
        refine sum_congr rfl fun p _ => by ring
      rw [hrew]
      have hdiff : ∑ p ∈ Nat.primesLE Q,
          ((1 - log (p : ℝ)/logy)*gF F7 p*(log (p : ℝ)/logR)^2 -
           (1 - log (p : ℝ)/logy)*(7/(p : ℝ))*(log (p : ℝ)/logR)^2) ≤
          KP0constSbad Sbad/logR := by
        calc ∑ p ∈ Nat.primesLE Q,
              ((1 - log (p : ℝ)/logy)*gF F7 p*(log (p : ℝ)/logR)^2 -
               (1 - log (p : ℝ)/logy)*(7/(p : ℝ))*(log (p : ℝ)/logR)^2)
            ≤ ∑ p ∈ Nat.primesLE Q,
                if p ∈ Sbad then (7*(log (p : ℝ))^3/(p : ℝ))/logR else 0 := by
              apply sum_le_sum; intro p hp
              have hprime := (Nat.mem_primesLE.mp hp).2
              by_cases hpS : p ∈ Sbad
              · rw [if_pos hpS]
                have hgp_nn : 0≤ gF F7 p := gF_nonneg F7 p
                have hgp_le : gF F7 p≤ 7/(p : ℝ) := by
                  rw [gF_prime F7 hprime]
                  exact div_le_div_of_nonneg_right (by exact_mod_cast omegaP_le_seven F7 hprime) (Nat.cast_nonneg p)
                have h1_le : gF F7 p*(log (p : ℝ)/logR)^2 ≤
                    (7/(p : ℝ))*(log (p : ℝ)/logR)^2 :=
                  mul_le_mul_of_nonneg_right hgp_le (sq_nonneg _)
                have hneg_le : (log (p : ℝ)/logy)*(7/(p : ℝ) - gF F7 p) *
                    (log (p : ℝ)/logR)^2 ≤
                    (7*(log (p : ℝ))^3/(p : ℝ))/logR := by
                  have hlogp_nn : 0≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hprime.one_le)
                  have h1_ge : 1≤ logR^2 := one_le_pow₀ hlogR_ge1
                  have hlogy_ge : logR≤ logy := by linarith only [hlogy_eq,hlogR_eq,hlogB_pos]
                  have ha : log (p : ℝ)/logy≤ log (p : ℝ)/logR :=
                    div_le_div_of_nonneg_left hlogp_nn hlogR_pos hlogy_ge
                  have hb : 7/(p : ℝ) - gF F7 p≤ 7/(p : ℝ) := by linarith only [hgp_nn]
                  have hc : (log (p : ℝ)/logR)^2≤ (log (p : ℝ))^2 := by
                    rw [div_pow]; exact div_le_self (sq_nonneg _) h1_ge
                  have h3 := mul_le_mul (mul_le_mul ha hb (by linarith only [hgp_le]) (by positivity))
                    hc (sq_nonneg _) (by positivity)
                  have heq : (log (p : ℝ)/logR)*(7/(p : ℝ))*(log (p : ℝ))^2 =
                      (7*(log (p : ℝ))^3/(p : ℝ))/logR := by ring
                  linarith only [h3,heq]
                have hrew2 : (1 - log (p : ℝ)/logy)*gF F7 p*(log (p : ℝ)/logR)^2 -
                    (1 - log (p : ℝ)/logy)*(7/(p : ℝ))*(log (p : ℝ)/logR)^2 =
                    (gF F7 p - 7/(p : ℝ))*(log (p : ℝ)/logR)^2 +
                    (log (p : ℝ)/logy)*(7/(p : ℝ) - gF F7 p)*(log (p : ℝ)/logR)^2 := by ring
                linarith only [h1_le,hneg_le,hrew2]
              · rw [if_neg hpS]
                have hgp : gF F7 p=7/(p : ℝ) := by
                  rw [gF_prime F7 hprime,hS_7 p hprime hpS]; norm_num
                rw [hgp,sub_self]
          _ = (∑ p ∈ (Nat.primesLE Q).filter (· ∈ Sbad),(7*(log (p : ℝ))^3/(p : ℝ)))/logR := by
              rw [← sum_filter,sum_div]
          _ ≤ KP0constSbad Sbad/logR := by
              apply div_le_div_of_nonneg_right _ hlogR_pos.le
              unfold KP0constSbad
              apply sum_le_sum_of_subset_of_nonneg
              · intro p hp; exact (mem_filter.mp hp).2
              · intro p hp _
                have hpp := hS_prime p hp
                have := log_nonneg (by exact_mod_cast hpp.one_le : (1 : ℝ)≤ (p : ℝ))
                positivity
      rw [sum_sub_distrib] at hdiff
      linarith only [hdiff]
    have hsqQ := hC2 Q hQ2
    have hcubQ := hC3 Q hQ2
    have hlogQ_le_R : log (Q : ℝ)≤ logR := by nlinarith only [hlogQ_eq,hs_le1,hlogR_pos]
    have hlogQ1 : log (Q : ℝ)+1≤ 2*logR := by linarith only [hlogQ_le_R,hlogR_ge1]
    have hA : (7/logR^2)*∑ p ∈ Nat.primesLE Q,(log (p : ℝ))^2/(p : ℝ) ≤
        7*(s^2/2)+14*C2/logR := by
      have hmul := mul_le_mul_of_nonneg_left hsqQ (by positivity : (0 : ℝ)≤ 7/logR^2)
      have hrew : (7/logR^2)*((1/2)*(log (Q : ℝ))^2+C2*(log (Q : ℝ)+1)) =
          7*(s^2/2)+7*C2*(log (Q : ℝ)+1)/logR^2 := by
        rw [hlogQ_eq]; field_simp [hlogR_pos.ne']
      have herr : 7*C2*(log (Q : ℝ)+1)/logR^2≤ 14*C2/logR := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogR_pos) hlogR_pos]
        have hq1' : (log (Q : ℝ)+1)*logR≤ 2*logR^2 := by nlinarith only [hlogQ1,hlogR_pos]
        nlinarith only [hC2_pos,hq1']
      linarith only [hmul,hrew,herr]
    have hB_cub : 7*((5/9 : ℝ)*s^3/3) - 28*C3/logR ≤
        (7/(logy*logR^2))*∑ p ∈ Nat.primesLE Q,(log (p : ℝ))^3/(p : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hcubQ (by positivity : (0 : ℝ)≤ 7/(logy*logR^2))
      have hrew : (7/(logy*logR^2))*((1/3)*(log (Q : ℝ))^3 - C3*(log (Q : ℝ)+1)^2) =
          7*((5/9 : ℝ)*s^3/3) - 7*C3*(log (Q : ℝ)+1)^2/(logy*logR^2) := by
        rw [hlogQ_eq,hlogy_eq,hlogR_eq]; field_simp [hlogB_pos.ne']; ring
      have herr : 7*C3*(log (Q : ℝ)+1)^2/(logy*logR^2)≤ 28*C3/logR := by
        have hlogQ_nn : 0≤ log (Q : ℝ) := by rw [hlogQ_eq]; positivity
        have hsq2 : (log (Q : ℝ)+1)^2≤ 4*logR^2 := by nlinarith only [hlogQ1,hlogQ_nn]
        have hlogy_ge : logR≤ logy := by linarith only [hlogy_eq,hlogR_eq,hlogB_pos]
        calc 7*C3*(log (Q : ℝ)+1)^2/(logy*logR^2)
            ≤ 7*C3*(4*logR^2)/(logR*logR^2) := by
              apply div_le_div₀ (by positivity) (by nlinarith only [hC3_pos,hsq2]) (by positivity)
              exact mul_le_mul_of_nonneg_right hlogy_ge (sq_nonneg logR)
          _ = 28*C3/logR := by field_simp [hlogR_pos.ne']; ring
      linarith only [hmul,hrew,herr]
    have hcomb_err : 14*C2/logR+28*C3/logR+KP0constSbad Sbad/logR ≤
        (14*C2+28*C3+KP0constSbad Sbad+14)/logR := by
      have h14 : 0≤ 14/logR := by positivity
      have heq : (14*C2+28*C3+KP0constSbad Sbad+14)/logR =
          14*C2/logR+28*C3/logR+KP0constSbad Sbad/logR+14/logR := by ring
      linarith only [h14,heq]
    linarith only [h1,h2,hA,hB_cub,hcomb_err]
  have hpart2 : ∑ p ∈ Nat.primesLE R \ Nat.primesLE Q,
      (1 - log (p : ℝ)/logy)*gF F7 p *
      (min (log (p : ℝ)/logR) s)^2 ≤
      7*s^2*((logUbInt 100 (100 - j) : ℝ)/(Dscale : ℝ) - (5/9 : ℝ)*(1 - s)) +
      (7*C4+7*C5)/logR := by
    have h1 : ∑ p ∈ Nat.primesLE R \ Nat.primesLE Q,
        (1 - log (p : ℝ)/logy)*gF F7 p *
        (min (log (p : ℝ)/logR) s)^2 ≤
        s^2*∑ p ∈ Nat.primesLE R \ Nat.primesLE Q,
          (1 - log (p : ℝ)/logy)*(7/(p : ℝ)) := by
      rw [Finset.mul_sum]
      apply sum_le_sum; intro p hp
      obtain ⟨hpR,hnotQ⟩ := Finset.mem_sdiff.mp hp
      have hprime := (Nat.mem_primesLE.mp hpR).2
      have hp_le_R := (Nat.mem_primesLE.mp hpR).1
      have hp_gt_Q : Q< p := by by_contra! hle; exact hnotQ (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
      have hpP0 : P0 F7< p := lt_of_lt_of_le (lt_of_lt_of_le hBP0 (Nat.le_self_pow (by omega) B)) hp_gt_Q.le
      have hgp : gF F7 p=7/(p : ℝ) := by rw [gF_prime F7 hprime,omegaP_eq_seven F7 hprime hpP0]; norm_num
      have hwt_nn : 0≤ 1 - log (p : ℝ)/logy := by
        have : log (p : ℝ)/logy≤ 1 := (div_le_one hlogy_pos).mpr
          (log_le_log (by exact_mod_cast hprime.pos)
            (by exact_mod_cast hp_le_R.trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
        linarith
      have hmin_nn : 0≤ min (log (p : ℝ)/logR) s :=
        le_min (div_nonneg (log_nonneg (by exact_mod_cast hprime.one_le)) hlogR_pos.le) hs_pos.le
      have hsq := pow_le_pow_left₀ hmin_nn (min_le_right _ _) 2
      rw [hgp]
      calc (1 - log (p : ℝ)/logy)*(7/(p : ℝ))*(min (log (p : ℝ)/logR) s)^2
          ≤ (1 - log (p : ℝ)/logy)*(7/(p : ℝ))*s^2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = s^2*((1 - log (p : ℝ)/logy)*(7/(p : ℝ))) := by ring
    have hrew : ∑ p ∈ Nat.primesLE R \ Nat.primesLE Q,
        (1 - log (p : ℝ)/logy)*(7/(p : ℝ)) =
        7*(∑ p ∈ Nat.primesLE R \ Nat.primesLE Q,(1 : ℝ)/(p : ℝ)) -
        (7/logy)*(∑ p ∈ Nat.primesLE R \ Nat.primesLE Q,log (p : ℝ)/(p : ℝ)) := by
      rw [Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
      refine sum_congr rfl fun p _ => by ring
    have hinv := hC4 Q R hQ2 hQR
    have hlogp := hC5 Q R hQ2 hQR
    have hrat : logR/log (Q : ℝ)=((100 : ℕ) : ℝ)/((100 - j : ℕ) : ℝ) := by
      rw [hlogQ_eq]; dsimp only [s]; rw [Nat.cast_sub (by omega : j≤ 100)]
      push_cast; field_simp [hlogR_pos.ne']
    have hlog_ub : log (logR/log (Q : ℝ))≤ (logUbInt 100 (100 - j) : ℝ)/(Dscale : ℝ) := by
      rw [hrat]; exact real_log_div_le_logUbInt (by omega) (by omega)
    have hsub_rat : (logR - log (Q : ℝ))/logy=(5/9 : ℝ)*(1 - s) := by
      rw [hlogQ_eq,hlogy_eq,hlogR_eq]; field_simp [hlogB_pos.ne']; ring
    have h2 : (7/logy)*(logR - log (Q : ℝ) - C5) ≤
        (7/logy)*∑ p ∈ Nat.primesLE R \ Nat.primesLE Q,log (p : ℝ)/(p : ℝ) :=
      mul_le_mul_of_nonneg_left hlogp (by positivity)
    have h2rew : (7/logy)*(logR - log (Q : ℝ) - C5) =
        7*((5/9 : ℝ)*(1 - s)) - 7*C5/logy := by
      calc (7/logy)*(logR - log (Q : ℝ) - C5)
          = 7*((logR - log (Q : ℝ))/logy) - 7*C5/logy := by ring
        _ = 7*((5/9 : ℝ)*(1 - s)) - 7*C5/logy := by rw [hsub_rat]
    have hC4_s : s^2*(7*(C4/log (Q : ℝ)))≤ 7*C4/logR := by
      rw [hlogQ_eq]
      have heq : s^2*(7*(C4/(s*logR)))=s*(7*C4/logR) := by
        field_simp [hs_pos.ne',hlogR_pos.ne']
      rw [heq]; nlinarith only [hs_le1,show (0 : ℝ)≤ 7*C4/logR by positivity]
    have hC5_s : s^2*(7*C5/logy)≤ 7*C5/logR := by
      have hs2 : s^2≤ 1 := by nlinarith only [hs_pos,hs_le1]
      have hlogy_ge : logR≤ logy := by linarith only [hlogy_eq,hlogR_eq,hlogB_pos]
      have h1' : 7*C5/logy≤ 7*C5/logR := div_le_div_of_nonneg_left (by positivity) hlogR_pos hlogy_ge
      nlinarith only [hs2,h1',show (0 : ℝ)≤ 7*C5/logR by positivity,show (0 : ℝ)≤ s^2 by positivity]
    have hinner2 : ∑ p ∈ Nat.primesLE R \ Nat.primesLE Q,
        (1 - log (p : ℝ)/logy)*(7/(p : ℝ)) ≤
        7*((logUbInt 100 (100 - j) : ℝ)/(Dscale : ℝ) - (5/9 : ℝ)*(1 - s)) +
        7*(C4/log (Q : ℝ))+7*C5/logy := by
      rw [hrew]; linarith only [hinv,hlog_ub,h2,h2rew]
    have hmul2 := mul_le_mul_of_nonneg_left hinner2 (sq_nonneg s)
    have hsplit7 : (7*C4+7*C5)/logR=7*C4/logR+7*C5/logR := by ring
    linarith only [h1,hmul2,hC4_s,hC5_s,hsplit7]
  have hval_eq : 7*(s^2/2 - (5/9 : ℝ)*s^3/3) +
      7*s^2*((logUbInt 100 (100 - j) : ℝ)/(Dscale : ℝ) - (5/9 : ℝ)*(1 - s)) =
      (valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) := by
    unfold valInt; dsimp only [s]; push_cast; field_simp [hD_pos.ne']; ring
  have herr_split : (14*C2+28*C3+KP0constSbad Sbad+14)/logR+(7*C4+7*C5)/logR =
      (14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14)/logR := by ring
  linarith only [hpart1,hpart2,hval_eq,herr_split]

lemma lower_primes_upper_bound (F7 : Form7) (Sbad : Finset ℕ)
    (hS_prime : ∀ p ∈ Sbad,p.Prime) (hS_7 : ∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP F7 p=7)
    {C_P M0 C2 C3 C4 C5 : ℝ}
    (hCP_pos : 0< C_P) (hM0_pos : 0< M0) (hC2_pos : 0< C2) (hC3_pos : 0< C3)
    (hC4_pos : 0< C4) (hC5_pos : 0< C5)
    (hH : ∀ u : ℕ,2≤ u → |Hsum F7 u - C_P*(log u)^7| ≤ M0*(log u+1)^6)
    (hC2 : ∀ n : ℕ,2≤ n → ∑ p ∈ Nat.primesLE n,(log p)^2/(p : ℝ) ≤
      (1/2)*(log n)^2+C2*(log n+1))
    (hC3 : ∀ n : ℕ,2≤ n → (1/3)*(log n)^3 - C3*(log n+1)^2 ≤
      ∑ p ∈ Nat.primesLE n,(log p)^3/(p : ℝ))
    (hC4 : ∀ a b : ℕ,2≤ a → a≤ b →
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) ≤
        log (log b/log a)+C4/log a)
    (hC5 : ∀ a b : ℕ,2≤ a → a≤ b →
      log b - log a - C5 ≤
        ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,log p/(p : ℝ))
    {B : ℕ} (hB : Bmin F7≤ B)
    (hH_R_le : Hsum F7 (B^100)≤ (2*C_P)*(log ((B^100 : ℕ) : ℝ))^7) :
    let R := B^100
    let y := B^180
    let logR := log (R : ℝ)
    ∑ p ∈ Nat.primesLE R,
      (1 - log (p : ℝ)/log (y : ℝ))*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) ≤
    C_P*numHiR*logR^7 +
    (100*(2*M0)*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
      100*(2*C_P)*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14))*(logR+1)^6 := by
  dsimp only
  have hB6000 : 6000≤ B := (le_max_left _ _).trans hB
  let R := B^100
  let y := B^180
  let logR := log (R : ℝ)
  let logy := log (y : ℝ)
  let C_Hsum := 2*C_P
  have hB2 : 2≤ B := by omega
  have hR2 : 2≤ R := le_trans hB2 (Nat.le_self_pow (by norm_num) B)
  have hD_pos : (0 : ℝ)< (Dscale : ℝ) := by norm_num [Dscale]
  have hlogR_pos : 0< logR := log_pos (by exact_mod_cast (show 1< R by omega))
  have hlogy_pos : 0< logy := log_pos (by exact_mod_cast (show 1< y by
    have := le_trans hB2 (Nat.le_self_pow (by norm_num) B : B≤ y); omega))
  have hswap_pr : ∑ p ∈ Nat.primesLE R,
      (1 - log (p : ℝ)/logy)*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) ≤
      ∑ r ∈ sfLE F7 R,(1/phiG F7 r) *
        ∑ p ∈ Nat.primesLE R,(1 - log (p : ℝ)/logy)*gF F7 p *
          (min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR))^2 := by
    have hlhs_eq : ∑ p ∈ Nat.primesLE R,
        (1 - log (p : ℝ)/logy)*(gF F7 p *
          ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) =
        ∑ p ∈ Nat.primesLE R,∑ r ∈ sfLE F7 R,
          if ¬ p ∣ r then (1/phiG F7 r)*((1 - log (p : ℝ)/logy)*gF F7 p *
            (min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR))^2) else 0 := by
      refine sum_congr rfl fun p hp => ?_
      have hprime := (Nat.mem_primesLE.mp hp).2
      rw [Finset.mul_sum,Finset.mul_sum,sum_filter]
      refine sum_congr rfl fun r hr => ?_
      by_cases hnd : ¬ p ∣ r
      · by_cases hom : 0< omegaP F7 p
        · rw [if_pos hnd,if_pos hnd,zW_add_sq_eq F7 hR2 hprime hom hr hnd]; ring
        · have hom0 : omegaP F7 p=0 := by omega
          rw [if_pos hnd,if_pos hnd,gF_prime F7 hprime,hom0]
          simp
      · simp [hnd]
    rw [hlhs_eq,sum_comm]
    apply sum_le_sum; intro r _
    rw [Finset.mul_sum]
    apply sum_le_sum; intro p hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hple := (Nat.mem_primesLE.mp hp).1
    have hwt_nn : 0≤ 1 - log (p : ℝ)/logy := by
      have : log (p : ℝ)/logy≤ 1 := (div_le_one hlogy_pos).mpr
        (log_le_log (by exact_mod_cast hprime.pos)
          (by exact_mod_cast hple.trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
      linarith
    split_ifs
    · exact mul_nonneg (div_nonneg zero_le_one (phiG_pos F7 r).le)
        (mul_nonneg (mul_nonneg hwt_nn (gF_nonneg F7 p)) (sq_nonneg _))
    · exact le_rfl
  refine hswap_pr.trans ?_
  rw [sum_sfLE_eq_sum_sfBin F7 hB2]
  have hterm_ub : ∀ j ∈ Finset.range 100,
      ∑ r ∈ sfBin F7 B j,(1/phiG F7 r) *
        ∑ p ∈ Nat.primesLE R,(1 - log (p : ℝ)/logy)*gF F7 p *
          (min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR))^2 ≤
      C_P*(((wInt j : ℝ)*(valInt j : ℝ))/(54*(100 : ℝ)^10*(Dscale : ℝ)))*logR^7 +
      (2*M0*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
        C_Hsum*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14))*(logR+1)^6 := by
    intro j hj
    have hj100 : j< 100 := mem_range.mp hj
    have hp_bound := lower_primes_bin_p_bound F7 Sbad hS_prime hS_7 hC2_pos hC3_pos hC4_pos hC5_pos hC2 hC3 hC4 hC5 hB hj100
    have hbin1 : ∑ r ∈ sfBin F7 B j,(1/phiG F7 r) *
        ∑ p ∈ Nat.primesLE R,(1 - log (p : ℝ)/logy)*gF F7 p *
          (min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR))^2 ≤
        ((valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) +
          (14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14)/logR) *
        (∑ r ∈ sfBin F7 B j,(1 : ℝ)/phiG F7 r) := by
      rw [Finset.mul_sum]
      apply sum_le_sum; intro r hr
      have hsr := (sfBin_log_bounds F7 hB2 hj100 hr).2
      have hr_sfLE := sfBin_subset_sfLE F7 hB2 hj100 hr
      have hr_Icc := mem_Icc.mp (mem_filter.mp hr_sfLE).1
      have hr_nn : 0≤ 1 - log (r : ℝ)/logR := by
        have : log (r : ℝ)/logR≤ 1 := (div_le_one hlogR_pos).mpr
          (log_le_log (by exact_mod_cast hr_Icc.1) (by exact_mod_cast hr_Icc.2))
        linarith
      have hr_sum_le : ∑ p ∈ Nat.primesLE R,(1 - log (p : ℝ)/logy)*gF F7 p *
          (min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR))^2 ≤
          ∑ p ∈ Nat.primesLE R,(1 - log (p : ℝ)/logy)*gF F7 p *
            (min (log (p : ℝ)/logR) ((100 - (j : ℝ))/100))^2 := by
        apply sum_le_sum; intro p hp
        have hprime := (Nat.mem_primesLE.mp hp).2
        have hple := (Nat.mem_primesLE.mp hp).1
        have hwt_nn : 0≤ 1 - log (p : ℝ)/logy := by
          have : log (p : ℝ)/logy≤ 1 := (div_le_one hlogy_pos).mpr
            (log_le_log (by exact_mod_cast hprime.pos)
              (by exact_mod_cast hple.trans (Nat.pow_le_pow_right (by omega) (by norm_num))))
          linarith
        have hmin_nn : 0≤ min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR) :=
          le_min (div_nonneg (log_nonneg (by exact_mod_cast hprime.one_le)) hlogR_pos.le) hr_nn
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmin_nn (min_le_min_left _ hsr) 2)
          (mul_nonneg hwt_nn (gF_nonneg F7 p))
      calc (1/phiG F7 r)*∑ p ∈ Nat.primesLE R,(1 - log (p : ℝ)/logy)*gF F7 p *
            (min (log (p : ℝ)/logR) (1 - log (r : ℝ)/logR))^2
          ≤ (1/phiG F7 r)*((valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) +
            (14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14)/logR) :=
            mul_le_mul_of_nonneg_left (hr_sum_le.trans hp_bound) (div_nonneg zero_le_one (phiG_pos F7 r).le)
        _ = _ := by ring
    refine hbin1.trans ?_
    have hHbin := (abs_le.mp (Hsum_sfBin_bound F7 hCP_pos hM0_pos hH hB2 hj100)).2
    have hbin_le_H : ∑ r ∈ sfBin F7 B j,(1 : ℝ)/phiG F7 r≤ C_Hsum*logR^7 :=
      (sum_le_sum_of_subset_of_nonneg (sfBin_subset_sfLE F7 hB2 hj100)
        fun r _ _ => div_nonneg zero_le_one (phiG_pos F7 r).le).trans hH_R_le
    have hval_le : (valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) ≤
        7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ)) := by
      have hlog_mono : (logUbInt 100 (100 - j) : ℝ)≤ (logUbInt 100 1 : ℝ) := by
        exact_mod_cast sum_le_sum_of_subset_of_nonneg
          (fun k hk => by rw [mem_Ico] at hk ⊢; omega) (fun _ _ _ => Nat.zero_le _)
      have hs_nn : (0 : ℝ)≤ (100 - (j : ℝ))/100 := by
        have : (j : ℝ)≤ 100 := Nat.cast_le.mpr hj100.le; linarith
      have hs_le1 : (100 - (j : ℝ))/100≤ 1 := by
        have : (0 : ℝ)≤ j := Nat.cast_nonneg j; linarith
      have heq : (valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) =
          7*(((100 - (j : ℝ))/100)^2/2 - (5/9 : ℝ)*((100 - (j : ℝ))/100)^3/3) +
          7*((100 - (j : ℝ))/100)^2 *
            ((logUbInt 100 (100 - j) : ℝ)/(Dscale : ℝ) - (5/9 : ℝ)*(1 - (100 - (j : ℝ))/100)) := by
        unfold valInt; push_cast; field_simp [hD_pos.ne']; ring
      rw [heq]
      have hs2_le1 : ((100 - (j : ℝ))/100)^2≤ 1 := by nlinarith only [hs_nn,hs_le1]
      have hs3_nn : 0≤ ((100 - (j : ℝ))/100)^3 := pow_nonneg hs_nn 3
      have h1s_nn : 0≤ 1 - (100 - (j : ℝ))/100 := by linarith only [hs_le1]
      have hlog_div : (logUbInt 100 (100 - j) : ℝ)/(Dscale : ℝ)≤ (logUbInt 100 1 : ℝ)/(Dscale : ℝ) :=
        div_le_div_of_nonneg_right hlog_mono hD_pos.le
      have hlog_nn : 0≤ (logUbInt 100 1 : ℝ)/(Dscale : ℝ) := by positivity
      have hs2_nn : 0≤ ((100 - (j : ℝ))/100)^2 := sq_nonneg _
      nlinarith only [hs2_le1,hs2_nn,hs3_nn,h1s_nn,hlog_div,hlog_nn]
    have hval_nn : 0≤ (valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) :=
      div_nonneg (by exact_mod_cast valInt_nonneg j hj100) (by positivity)
    have h1 : (valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) *
        (∑ r ∈ sfBin F7 B j,(1 : ℝ)/phiG F7 r) ≤
        C_P*(((wInt j : ℝ)*(valInt j : ℝ))/(54*(100 : ℝ)^10*(Dscale : ℝ)))*logR^7 +
        2*M0*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ)))*(logR+1)^6 := by
      have ha := mul_le_mul_of_nonneg_left
        (by linarith only [hHbin] : ∑ r ∈ sfBin F7 B j,(1 : ℝ)/phiG F7 r ≤
          C_P*((wInt j : ℝ)/(100 : ℝ)^7)*logR^7+2*M0*(logR+1)^6) hval_nn
      have hnn : 0≤ 2*M0*(logR+1)^6 := by positivity
      have hb : (valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ))*(2*M0*(logR+1)^6) ≤
          2*M0*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ)))*(logR+1)^6 := by
        nlinarith only [hval_le,hnn]
      have hrew : (valInt j : ℝ)/(54*(100 : ℝ)^3*(Dscale : ℝ)) *
          (C_P*((wInt j : ℝ)/(100 : ℝ)^7)*logR^7) =
          C_P*(((wInt j : ℝ)*(valInt j : ℝ))/(54*(100 : ℝ)^10*(Dscale : ℝ)))*logR^7 := by ring
      linarith only [ha,hb,hrew]
    have h2 : ((14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14)/logR) *
        (∑ r ∈ sfBin F7 B j,(1 : ℝ)/phiG F7 r) ≤
        C_Hsum*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14)*(logR+1)^6 := by
      have hK_nn : 0≤ 14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14 := by
        linarith only [hC2_pos,hC3_pos,hC4_pos,hC5_pos,KP0constSbad_nonneg Sbad hS_prime]
      have ha := mul_le_mul_of_nonneg_left hbin_le_H (div_nonneg hK_nn hlogR_pos.le)
      have heq : ((14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14)/logR)*(C_Hsum*logR^7) =
          C_Hsum*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14)*logR^6 := by
        field_simp [hlogR_pos.ne']
      have h6 : logR^6≤ (logR+1)^6 := pow_le_pow_left₀ hlogR_pos.le (by linarith) 6
      have hCH_nn : 0≤ C_Hsum := by dsimp only [C_Hsum]; positivity
      have hCH_K : 0≤ C_Hsum*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14) := mul_nonneg hCH_nn hK_nn
      nlinarith only [ha,heq,h6,hCH_K]
    linarith only [h1,h2]
  have htot := sum_le_sum hterm_ub
  rw [sum_add_distrib] at htot
  have hmain_sum : ∑ j ∈ Finset.range 100,
      C_P*(((wInt j : ℝ)*(valInt j : ℝ))/(54*(100 : ℝ)^10*(Dscale : ℝ)))*logR^7 =
      C_P*numHiR*logR^7 := by
    unfold numHiR Term2Int; push_cast
    rw [sum_div,Finset.mul_sum,sum_mul]
  rw [hmain_sum,sum_const,card_range,nsmul_eq_mul] at htot
  linarith only [htot]

lemma hb_rem_y_gen (F7 : Form7) {C_om M : ℝ} (hCom_pos : 0< C_om) (hM_nn : 0≤ M)
    (hCom : ∀ d : ℕ,Squarefree d → (omegaD F7 d : ℝ)≤ C_om*(d : ℝ)^((1 : ℝ)/100))
    {X R y : ℕ} (hR2 : 2≤ R) (hy2 : 2≤ y)
    (hrem_scale : C_om*(R : ℝ)^2*((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4≤ M/(y : ℝ)) :
    ∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/log (y : ℝ)) *
      (∑ n ∈ (Ioc X (2*X)).filter (fun n => p ∣ F F7 n),selbergW F7 R n) ≤
    (X : ℝ)*∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/log (y : ℝ))*(gF F7 p *
      ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r)+M := by
  have hy_pos : (0 : ℝ)< (y : ℝ) := by exact_mod_cast (show 0< y by omega)
  have hlogy_pos : 0< log (y : ℝ) := log_pos (by exact_mod_cast (show 1< y by omega))
  have hterm_y : ∀ p ∈ Nat.primesLE y,
      (1 - log (p : ℝ)/log (y : ℝ)) *
        (∑ n ∈ (Ioc X (2*X)).filter (fun n => p ∣ F F7 n),selbergW F7 R n) ≤
      (1 - log (p : ℝ)/log (y : ℝ))*((X : ℝ)*gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) +
      M/(y : ℝ) := by
    intro p hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hple := (Nat.mem_primesLE.mp hp).1
    have hwt_nn : 0≤ 1 - log (p : ℝ)/log (y : ℝ) := by
      have : log (p : ℝ)/log (y : ℝ)≤ 1 := (div_le_one hlogy_pos).mpr
        (log_le_log (by exact_mod_cast hprime.pos) (Nat.cast_le.mpr hple))
      linarith
    have hwt_le1 : 1 - log (p : ℝ)/log (y : ℝ)≤ 1 := by
      have : 0≤ log (p : ℝ)/log (y : ℝ) :=
        div_nonneg (log_nonneg (Nat.one_le_cast.mpr hprime.one_le)) hlogy_pos.le
      linarith
    have hp_app := (abs_le.mp (sum_selbergW_prime_approx F7 hCom_pos hCom (X := X) hR2 hprime)).2
    have hpr_le : ((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100) ≤
        ((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100) :=
      rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hple) (sq_nonneg _)) (by norm_num)
    have herr_p : C_om*(R : ℝ)^2*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 ≤
        M/(y : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr_le (by positivity))
        (pow_nonneg (Hsum_nonneg F7 R) 4)).trans hrem_scale
    have hnn_err : 0≤ M/(y : ℝ) := div_nonneg hM_nn hy_pos.le
    have h1 : ∑ n ∈ (Ioc X (2*X)).filter (fun n => p ∣ F F7 n),selbergW F7 R n ≤
        (X : ℝ)*gF F7 p*∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),
          (zW F7 R r+zW F7 R (p*r))^2/phiG F7 r+M/(y : ℝ) := by linarith only [hp_app,herr_p]
    have h2 := mul_le_mul_of_nonneg_left h1 hwt_nn
    have h3 : (1 - log (p : ℝ)/log (y : ℝ))*(M/(y : ℝ))≤ M/(y : ℝ) := by
      nlinarith only [hwt_le1,hnn_err]
    linarith only [h2,h3]
  have hsum_y := sum_le_sum hterm_y
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum_y
  have hcard_y : ((Nat.primesLE y).card : ℝ)≤ (y : ℝ) := by
    have hsub : Nat.primesLE y ⊆ Icc 1 y := fun p hp => by
      rw [Nat.mem_primesLE] at hp; exact mem_Icc.mpr ⟨hp.2.one_le,hp.1⟩
    have h1 := card_le_card hsub; rw [Nat.card_Icc] at h1
    exact Nat.cast_le.mpr (by omega)
  have hmul_y : ((Nat.primesLE y).card : ℝ)*(M/(y : ℝ))≤ M := by
    calc ((Nat.primesLE y).card : ℝ)*(M/(y : ℝ))
        ≤ (y : ℝ)*(M/(y : ℝ)) := mul_le_mul_of_nonneg_right hcard_y (div_nonneg hM_nn hy_pos.le)
      _ = M := mul_div_cancel₀ M hy_pos.ne'
  have hfact_X : ∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/log (y : ℝ))*((X : ℝ)*gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) =
      (X : ℝ)*∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/log (y : ℝ))*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) := by
    rw [Finset.mul_sum]; refine sum_congr rfl fun p _ => by ring
  linarith only [hsum_y,hmul_y,hfact_X]

lemma hb_rem_B_gen (F7 : Form7) {C_om M : ℝ} (hCom_pos : 0< C_om) (hM_nn : 0≤ M)
    (hCom : ∀ d : ℕ,Squarefree d → (omegaD F7 d : ℝ)≤ C_om*(d : ℝ)^((1 : ℝ)/100))
    {B X R y : ℕ} (hR2 : 2≤ R) (hy2 : 2≤ y) (hBy : B≤ y)
    (hrem_scale : C_om*(R : ℝ)^2*((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4≤ M/(y : ℝ)) :
    28*∑ p ∈ Nat.primesLE B,(∑ n ∈ (Ioc X (2*X)).filter (fun n => p ∣ F F7 n),selbergW F7 R n) ≤
    (X : ℝ)*(28*∑ p ∈ Nat.primesLE B,gF F7 p *
      ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r)+28*M := by
  have hy_pos : (0 : ℝ)< (y : ℝ) := by exact_mod_cast (show 0< y by omega)
  have hterm_B : ∀ p ∈ Nat.primesLE B,
      ∑ n ∈ (Ioc X (2*X)).filter (fun n => p ∣ F F7 n),selbergW F7 R n ≤
      (X : ℝ)*gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r +
      M/(y : ℝ) := by
    intro p hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hple := (Nat.mem_primesLE.mp hp).1.trans hBy
    have hp_app := (abs_le.mp (sum_selbergW_prime_approx F7 hCom_pos hCom (X := X) hR2 hprime)).2
    have hpr_le : ((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100) ≤
        ((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100) :=
      rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hple) (sq_nonneg _)) (by norm_num)
    have herr_p : C_om*(R : ℝ)^2*((p : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 ≤
        M/(y : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpr_le (by positivity))
        (pow_nonneg (Hsum_nonneg F7 R) 4)).trans hrem_scale
    linarith only [hp_app,herr_p]
  have hsum_B := sum_le_sum hterm_B
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum_B
  have hcard_B : ((Nat.primesLE B).card : ℝ)≤ (y : ℝ) := by
    have hsub : Nat.primesLE B ⊆ Icc 1 B := fun p hp => by
      rw [Nat.mem_primesLE] at hp; exact mem_Icc.mpr ⟨hp.2.one_le,hp.1⟩
    have h1 := card_le_card hsub; rw [Nat.card_Icc] at h1
    exact Nat.cast_le.mpr (by omega)
  have hmul_B : ((Nat.primesLE B).card : ℝ)*(M/(y : ℝ))≤ M := by
    calc ((Nat.primesLE B).card : ℝ)*(M/(y : ℝ))
        ≤ (y : ℝ)*(M/(y : ℝ)) := mul_le_mul_of_nonneg_right hcard_B (div_nonneg hM_nn hy_pos.le)
      _ = M := mul_div_cancel₀ M hy_pos.ne'
  have hfact_X : 28*∑ p ∈ Nat.primesLE B,(X : ℝ)*gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r =
      (X : ℝ)*(28*∑ p ∈ Nat.primesLE B,gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) := by
    rw [← mul_assoc,mul_comm (X : ℝ) 28,mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine sum_congr rfl fun p _ => by ring
  linarith only [hsum_B,hmul_B,hfact_X]

lemma hb_rem_bounds (F7 : Form7) {C_om C_P M0 : ℝ}
    (hCom_pos : 0< C_om) (hCP_pos : 0< C_P) (_hM0_pos : 0< M0)
    (hCom : ∀ d : ℕ,Squarefree d → (omegaD F7 d : ℝ)≤ C_om*(d : ℝ)^((1 : ℝ)/100))
    {B : ℕ} (hB : Bmin F7≤ B)
    (hH_R_le_cap : Hsum F7 (B^100)≤ (2*C_P+1)*(log ((B^100 : ℕ) : ℝ)+1)^7) :
    let X := B^400
    let R := B^100
    let y := B^180
    let logR := log (R : ℝ)
    let logy := log (y : ℝ)
    let I := Ioc X (2*X)
    let C_Hsum := 2*C_P
    (∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy) *
        (∑ n ∈ I.filter (fun n => p ∣ F F7 n),selbergW F7 R n) ≤
      (X : ℝ)*∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy)*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) +
      C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ)) ∧
    (28*∑ p ∈ Nat.primesLE B,(∑ n ∈ I.filter (fun n => p ∣ F F7 n),selbergW F7 R n) ≤
      (X : ℝ)*(28*∑ p ∈ Nat.primesLE B,gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) +
      28*C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ)) ∧
    (C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 ≤
      C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ)) := by
  dsimp only
  have hB6000 : 6000≤ B := (le_max_left _ _).trans hB
  let X := B^400
  let R := B^100
  let y := B^180
  let logR := log (R : ℝ)
  let C_Hsum := 2*C_P
  let M := C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ)
  have hB2 : 2≤ B := by omega
  have hR2 : 2≤ R := le_trans hB2 (Nat.le_self_pow (by norm_num) B)
  have hy2 : 2≤ y := le_trans hB2 (Nat.le_self_pow (by norm_num) B)
  have hBy : B≤ y := Nat.le_self_pow (by norm_num) B
  have hlogR_pos : 0< logR := log_pos (Nat.one_lt_cast.mpr (by omega : 1< R))
  have hM_nn : 0≤ M := by dsimp only [M,C_Hsum]; positivity
  have hrem_scale : C_om*(R : ℝ)^2*((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4≤ M/(y : ℝ) := by
    dsimp only [M]
    have hy_pos : (0 : ℝ)< (y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_pos : (0 : ℝ)< (B : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_le : ((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)≤ (B : ℝ)^4 := by
      have h380 : (y : ℝ)*(R : ℝ)^2≤ (B : ℝ)^400 := by
        dsimp only [y,R]; rw [Nat.cast_pow,Nat.cast_pow]
        have h1 : (B : ℝ)^380≤ (B : ℝ)^400 :=
          pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega)) (by norm_num)
        have h2 : (B : ℝ)^180*((B : ℝ)^100)^2=(B : ℝ)^380 := by rw [← pow_mul,← pow_add]
        linarith only [h1,h2]
      calc ((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)
          ≤ ((B : ℝ)^(400 : ℕ))^((1 : ℝ)/100) := rpow_le_rpow (by positivity) h380 (by norm_num)
        _ = (B : ℝ)^(4 : ℕ) := by rw [← rpow_natCast,← rpow_mul hB_pos.le]; norm_num
    have hH4 : (Hsum F7 R)^4≤ (C_Hsum+1)^4*(logR+1)^28 := by
      calc (Hsum F7 R)^4≤ ((C_Hsum+1)*(logR+1)^7)^4 :=
            pow_le_pow_left₀ (Hsum_nonneg F7 R) hH_R_le_cap 4
        _ = (C_Hsum+1)^4*(logR+1)^28 := by rw [mul_pow,← pow_mul]
    have hB_id : (y : ℝ)*(R : ℝ)^2*(B : ℝ)^4=(X : ℝ)/(B : ℝ)^16 := by
      dsimp only [y,R,X]
      rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,eq_div_iff (pow_ne_zero 16 hB_pos.ne')]
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
    rw [le_div_iff₀ hy_pos]
    calc C_om*(R : ℝ)^2*((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4*(y : ℝ)
        = C_om*((y : ℝ)*(R : ℝ)^2*((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100))*(Hsum F7 R)^4 := by ring
      _ ≤ C_om*((y : ℝ)*(R : ℝ)^2*(B : ℝ)^4)*((C_Hsum+1)^4*(logR+1)^28) := by gcongr
      _ = C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ) := by
          rw [hB_id]
          generalize (logR+1)^28=L28
          generalize (C_Hsum+1)^4=CH4
          generalize (B : ℝ)^16=B16
          ring
  have hrem_y := hb_rem_y_gen F7 hCom_pos hM_nn hCom (X := X) hR2 hy2 hrem_scale
  have hrem_B := hb_rem_B_gen F7 hCom_pos hM_nn hCom (X := X) hR2 hy2 hBy hrem_scale
  have hrem0_le : C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4≤ M := by
    have h1 : ((R : ℝ)^2)^((1 : ℝ)/100)≤ ((y : ℝ)*(R : ℝ)^2)^((1 : ℝ)/100) :=
      rpow_le_rpow (by positivity)
        (le_mul_of_one_le_left (sq_nonneg _) (Nat.one_le_cast.mpr (by omega))) (by norm_num)
    have h2 := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
      (pow_nonneg (Hsum_nonneg F7 R) 4)).trans hrem_scale
    exact h2.trans (div_le_self hM_nn (Nat.one_le_cast.mpr (by omega)))
  refine ⟨hrem_y,?_,hrem0_le⟩
  have hassoc : 28*M=28*C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ) := by
    dsimp only [M]; simp only [mul_assoc]
  rwa [hassoc] at hrem_B

def EbinVal (F7 : Form7) (Sbad : Finset ℕ) (C_P M0 C2 C3 C4 C5 : ℝ) : ℝ :=
  let C_Hsum : ℝ := 2*C_P
  let logM2 : ℝ := log ((2*Msc F7 : ℕ) : ℝ)
  100*(2*M0)*(28 - 140/9 - J2UbR) +
    100*(2*M0)*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
    100*C_Hsum*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14) +
    C_Hsum*(7*logM2+7*C4+7*C5+1) +
    28*7*C2*C_Hsum+28*4*(2*M0)+100

def EremVal (C_om C_P : ℝ) : ℝ :=
  58*C_om*(2*C_P+1)^4+1

set_option maxHeartbeats 900000 in
lemma hb_main_ineq_uniform (F7 : Form7) (Sbad : Finset ℕ)
    (hS_prime : ∀ p ∈ Sbad,p.Prime) (hS_7 : ∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP F7 p=7)
    {C_om C_P M0 C2 C3 C4 C5 : ℝ}
    (hCom_pos : 0< C_om) (hCP_pos : 0< C_P) (hM0_pos : 0< M0)
    (hC2_pos : 0< C2) (hC3_pos : 0< C3) (hC4_pos : 0< C4) (hC5_pos : 0< C5)
    (hCom : ∀ d : ℕ,Squarefree d → (omegaD F7 d : ℝ)≤ C_om*(d : ℝ)^((1 : ℝ)/100))
    (hH : ∀ u : ℕ,2≤ u → |Hsum F7 u - C_P*(log u)^7| ≤ M0*(log u+1)^6)
    (hC2 : ∀ n : ℕ,2≤ n → ∑ p ∈ Nat.primesLE n,(log p)^2/(p : ℝ) ≤
      (1/2)*(log n)^2+C2*(log n+1))
    (hC3 : ∀ n : ℕ,2≤ n → (1/3)*(log n)^3 - C3*(log n+1)^2 ≤
      ∑ p ∈ Nat.primesLE n,(log p)^3/(p : ℝ))
    (hC4 : ∀ a b : ℕ,2≤ a → a≤ b →
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) ≤
        log (log b/log a)+C4/log a)
    (hC5 : ∀ a b : ℕ,2≤ a → a≤ b →
      log b - log a - C5 ≤
        ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,log p/(p : ℝ))
    {B : ℕ} (hB : Bmin F7≤ B)
    (hM0_le : 64*M0≤ C_P*log ((B^100 : ℕ) : ℝ)) :
    let X := B^400
    let R := B^100
    let logR := log (R : ℝ)
    ((1/200 : ℝ)*C_P - (EbinVal F7 Sbad C_P M0 C2 C3 C4 C5*2^6+1)/logR -
      (EremVal C_om C_P+1)*(logR+1)^28/(B : ℝ)^16)*(X : ℝ)*logR^7 ≤
      ∑ n ∈ Ioc X (2*X),selbergW F7 R n*Score F7 B n := by
  let C_Hsum : ℝ := 2*C_P
  let logM2 : ℝ := log ((2*Msc F7 : ℕ) : ℝ)
  have hM2_ge1 : (1 : ℝ)≤ ((2*Msc F7 : ℕ) : ℝ) := by
    have := Msc_pos F7; exact_mod_cast (show 1≤ 2*Msc F7 by omega)
  have hlogM2_nn : 0≤ logM2 := log_nonneg hM2_ge1
  let E_bin : ℝ := EbinVal F7 Sbad C_P M0 C2 C3 C4 C5
  let E_rem : ℝ := EremVal C_om C_P
  have hEbin_pos : 0< E_bin := by
    dsimp only [E_bin,EbinVal]
    have h1 : 0≤ 28 - 140/9 - J2UbR := J2coeff_pos.le
    have h2 : 0≤ KP0constSbad Sbad := KP0constSbad_nonneg Sbad hS_prime
    have h3 : 0≤ (logUbInt 100 1 : ℝ)/(Dscale : ℝ) :=
      div_nonneg (Nat.cast_nonneg _) (by norm_num [Dscale])
    have hCH_nn : 0≤ 2*C_P := by linarith only [hCP_pos]
    have ht1 : 0≤ 100*(2*M0)*(28 - 140/9 - J2UbR) := by nlinarith only [hM0_pos,h1]
    have ht2 : 0≤ 100*(2*M0)*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) := by
      nlinarith only [hM0_pos,h3]
    have ht3 : 0≤ 100*(2*C_P)*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14) :=
      mul_nonneg (by linarith only [hCH_nn]) (by linarith only [hC2_pos,hC3_pos,hC4_pos,hC5_pos,h2])
    have ht4 : 0≤ (2*C_P)*(7*logM2+7*C4+7*C5+1) :=
      mul_nonneg hCH_nn (by linarith only [hlogM2_nn,hC4_pos,hC5_pos])
    have ht5 : 0≤ 28*7*C2*(2*C_P) := by nlinarith only [hC2_pos,hCH_nn]
    have ht6 : 0≤ 28*4*(2*M0) := by linarith only [hM0_pos]
    linarith only [ht1,ht2,ht3,ht4,ht5,ht6]
  change ((1/200 : ℝ)*C_P - (E_bin*2^6+1)/log ((B^100 : ℕ) : ℝ) -
      (E_rem+1)*(log ((B^100 : ℕ) : ℝ)+1)^28/(B : ℝ)^16) *
      ((B^400 : ℕ) : ℝ)*log ((B^100 : ℕ) : ℝ)^7 ≤
      ∑ n ∈ Ioc (B^400) (2*B^400),selbergW F7 (B^100) n*Score F7 B n
  have hB6000 : 6000≤ B := (le_max_left _ _).trans hB
  have hBM2 : 2*Msc F7≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hB)
  let X := B^400
  let R := B^100
  let y := B^180
  let logR := log (R : ℝ)
  let logy := log (y : ℝ)
  let logB := log (B : ℝ)
  let I := Ioc X (2*X)
  let Isf := ∑ r ∈ sfLE F7 R,(zW F7 R r)^2/phiG F7 r
  have hB2 : 2≤ B := by omega
  have hX1 : 1≤ X := one_le_pow₀ (by omega)
  have hR2 : 2≤ R := le_trans hB2 (Nat.le_self_pow (by norm_num) B)
  have hy2 : 2≤ y := le_trans hB2 (Nat.le_self_pow (by norm_num) B)
  have hlogB_pos : 0< logB := log_pos (by exact_mod_cast (show 1< B by omega))
  have hlogB_ge1 : 1≤ logB := by
    have h3 : exp 1< 3 := exp_one_lt_d9.trans (by norm_num)
    have hB3 : (3 : ℝ)≤ B := by exact_mod_cast (show 3≤ B by omega)
    rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith)
  have hlogR_eq : logR=100*logB := by dsimp only [logR,R,logB]; rw [Nat.cast_pow,log_pow]; norm_num
  have hlogy_eq : logy=180*logB := by dsimp only [logy,y,logB]; rw [Nat.cast_pow,log_pow]; norm_num
  have hlogR_ge64 : 64≤ logR := by linarith only [hlogR_eq,hlogB_ge1]
  have hlogR_ge1 : 1≤ logR := by linarith only [hlogR_ge64]
  have hlogR_pos : 0< logR := by linarith only [hlogR_ge1]
  have hlogy_pos : 0< logy := by rw [hlogy_eq]; positivity
  have hpow6_le : (logR+1)^6≤ 2^6*logR^6 := by
    calc (logR+1)^6≤ (2*logR)^6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
      _ = 2^6*logR^6 := mul_pow _ _ _
  have hH_R_le : Hsum F7 R≤ C_Hsum*logR^7 := by
    have hb := (abs_le.mp (hH R hR2)).2
    have hM6 : M0*(logR+1)^6≤ C_P*logR^7 := by
      calc M0*(logR+1)^6≤ M0*(2^6*logR^6) :=
            mul_le_mul_of_nonneg_left hpow6_le hM0_pos.le
        _ = (64*M0)*logR^6 := by ring
        _ ≤ (C_P*logR)*logR^6 := mul_le_mul_of_nonneg_right hM0_le (pow_nonneg hlogR_pos.le 6)
        _ = C_P*logR^7 := by ring
    dsimp only [C_Hsum]
    linarith only [hb,hM6]
  have hH_R_le_cap : Hsum F7 R≤ (C_Hsum+1)*(logR+1)^7 := by
    have h1 : logR^7≤ (logR+1)^7 := pow_le_pow_left₀ hlogR_pos.le (by linarith) 7
    have hCH_nn : 0≤ C_Hsum := by dsimp only [C_Hsum]; positivity
    nlinarith only [hH_R_le,h1,hCH_nn,pow_nonneg hlogR_pos.le 7]
  have hIsf_nn : 0≤ Isf := sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (phiG_pos F7 r).le
  have hIsf_le_H : Isf≤ Hsum F7 R := by
    apply sum_le_sum; intro r hr
    rw [zW_sq_eq F7 hr]
    have hr_Icc := mem_Icc.mp (mem_filter.mp hr).1
    have h1 : 0≤ log (r : ℝ)/logR := div_nonneg (log_nonneg (by exact_mod_cast hr_Icc.1)) hlogR_pos.le
    have h2 : log (r : ℝ)/logR≤ 1 := (div_le_one hlogR_pos).mpr
      (log_le_log (by exact_mod_cast hr_Icc.1) (by exact_mod_cast hr_Icc.2))
    exact div_le_div_of_nonneg_right (by nlinarith only [h1,h2]) (phiG_pos F7 r).le
  have hIsf_lo := Isf_lower_bound F7 hCP_pos hM0_pos hH hB2
  have hsmall_main := small_primes_upper_bound F7 hCP_pos hM0_pos hC2_pos hH hC2 hB hH_R_le
  have hupper_main := upper_primes_upper_bound F7 hC4_pos hC5_pos hC4 hC5 hB
  have hlower_main := lower_primes_upper_bound F7 Sbad hS_prime hS_7 hCP_pos hM0_pos hC2_pos hC3_pos hC4_pos hC5_pos
    hH hC2 hC3 hC4 hC5 hB hH_R_le
  have hscore_sum :
      (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*(∑ n ∈ I,selbergW F7 R n) -
      ∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy) *
        (∑ n ∈ I.filter (fun n => p ∣ F F7 n),selbergW F7 R n) -
      28*∑ p ∈ Nat.primesLE B,(∑ n ∈ I.filter (fun n => p ∣ F F7 n),selbergW F7 R n) ≤
      ∑ n ∈ I,selbergW F7 R n*Score F7 B n := by
    have h1 : ∑ n ∈ I,selbergW F7 R n *
        (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy -
          ∑ p ∈ (Nat.primesLE y).filter (fun p => p ∣ F F7 n),(1 - log (p : ℝ)/logy) -
          28*∑ _p ∈ (Nat.primesLE B).filter (fun p => p ∣ F F7 n),(1 : ℝ)) ≤
        ∑ n ∈ I,selbergW F7 R n*Score F7 B n := by
      apply sum_le_sum; intro n hn
      have hnI := mem_Ioc.mp hn
      have hn0 : 0< n := lt_of_le_of_lt (Nat.zero_le X) hnI.1
      exact mul_le_mul_of_nonneg_left
        (score_ge_richert F7 hy2 hX1 hn0 hnI.2) (selbergW_nonneg F7 R n)
    refine le_trans ?_ h1
    have hA : ∑ n ∈ I,selbergW F7 R n*(28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy) =
        (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*(∑ n ∈ I,selbergW F7 R n) := by
      rw [Finset.mul_sum]; refine sum_congr rfl fun n _ => mul_comm _ _
    have hB_swap : ∑ n ∈ I,selbergW F7 R n *
        ∑ p ∈ (Nat.primesLE y).filter (fun p => p ∣ F F7 n),(1 - log (p : ℝ)/logy) =
        ∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy) *
          ∑ n ∈ I.filter (fun n => p ∣ F F7 n),selbergW F7 R n := by
      trans ∑ n ∈ I,∑ p ∈ Nat.primesLE y,
        if p ∣ F F7 n then selbergW F7 R n*(1 - log (p : ℝ)/logy) else 0
      · refine sum_congr rfl fun n _ => by rw [Finset.mul_sum,sum_filter]
      · rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum,sum_filter]
        refine sum_congr rfl fun n _ => by split_ifs <;> ring
    have hC_swap : ∑ n ∈ I,selbergW F7 R n *
        (28*∑ _p ∈ (Nat.primesLE B).filter (fun p => p ∣ F F7 n),(1 : ℝ)) =
        28*∑ p ∈ Nat.primesLE B,∑ n ∈ I.filter (fun n => p ∣ F F7 n),selbergW F7 R n := by
      trans 28*∑ n ∈ I,∑ p ∈ Nat.primesLE B,if p ∣ F F7 n then selbergW F7 R n else 0
      · rw [Finset.mul_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum,Finset.mul_sum,sum_filter,Finset.mul_sum]
        refine sum_congr rfl fun p _ => by split_ifs <;> ring
      · rw [sum_comm]; congr 1
        refine sum_congr rfl fun p _ => by rw [sum_filter]
    have hexp : ∑ n ∈ I,selbergW F7 R n *
        (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy -
          ∑ p ∈ (Nat.primesLE y).filter (fun p => p ∣ F F7 n),(1 - log (p : ℝ)/logy) -
          28*∑ _p ∈ (Nat.primesLE B).filter (fun p => p ∣ F F7 n),(1 : ℝ)) =
        (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*(∑ n ∈ I,selbergW F7 R n) -
        ∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy) *
          (∑ n ∈ I.filter (fun n => p ∣ F F7 n),selbergW F7 R n) -
        28*∑ p ∈ Nat.primesLE B,(∑ n ∈ I.filter (fun n => p ∣ F F7 n),selbergW F7 R n) := by
      calc _ = ∑ n ∈ I,(selbergW F7 R n*(28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy) -
              selbergW F7 R n*∑ p ∈ (Nat.primesLE y).filter (fun p => p ∣ F F7 n),(1 - log (p : ℝ)/logy) -
              selbergW F7 R n*(28*∑ _p ∈ (Nat.primesLE B).filter (fun p => p ∣ F F7 n),(1 : ℝ))) :=
            sum_congr rfl fun n _ => by ring
        _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,hA,hB_swap,hC_swap]
    exact hexp.ge
  obtain ⟨hrem_y,hrem_B,hrem0_le⟩ := hb_rem_bounds F7 hCom_pos hCP_pos hM0_pos hCom hB hH_R_le_cap
  have h140_bound : 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy ≤
      140/9+7*logM2/logR := by
    have hM2_pos : (0 : ℝ)< ((2*Msc F7 : ℕ) : ℝ) := by linarith only [hM2_ge1]
    have hlogX : log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))=logM2+400*logB := by
      rw [log_mul hM2_pos.ne' (by positivity)]
      dsimp only [X,logB,logM2]; rw [Nat.cast_pow,log_pow]; norm_num
    rw [hlogX,hlogy_eq,hlogR_eq]
    have heq : 7*(logM2+400*logB)/(180*logB) =
        140/9+7*logM2/(180*logB) := by field_simp [hlogB_pos.ne']; ring
    rw [heq]
    have hle : 7*logM2/(180*logB)≤ 7*logM2/(100*logB) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hlogB_pos])
    linarith only [hle]
  have hcoeff0_pos : 0≤ 28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy := by
    have hlogM2_le : logM2≤ logB :=
      log_le_log (by linarith only [hM2_ge1]) (by exact_mod_cast hBM2)
    have : 7*logM2/logR≤ 1 := by
      rw [div_le_one hlogR_pos]; linarith only [hlogM2_le,hlogR_eq,hlogB_pos]
    linarith only [h140_bound,this]
  have hcoeff0_le28 : 28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy≤ 28 := by
    have : 0≤ 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy := by
      have : 0≤ log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ)) := log_nonneg (by
        have hX1' : (1 : ℝ)≤ X := Nat.one_le_cast.mpr hX1
        nlinarith only [hM2_ge1,hX1'])
      positivity
    linarith only [this]
  have hrem1 := (abs_le.mp (sum_selbergW_approx F7 hCom_pos hCom (X := X) hR2)).1
  have hsubRY : Nat.primesLE R ⊆ Nat.primesLE y := fun p hp => by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.pow_le_pow_right (by omega) (by norm_num)),hp.2⟩
  have hy_split : ∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy)*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) =
      (∑ p ∈ Nat.primesLE R,(1 - log (p : ℝ)/logy)*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r)) +
      (∑ p ∈ Nat.primesLE y \ Nat.primesLE R,(1 - log (p : ℝ)/logy)*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r)) :=
    (sum_sdiff hsubRY).symm.trans (add_comm _ _)
  have hmain_comb : ((1/200 : ℝ)*C_P - (E_bin*2^6+1)/logR)*logR^7 ≤
      (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*Isf -
      (∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy)*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r)) -
      28*∑ p ∈ Nat.primesLE B,gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r := by
    rw [hy_split]
    have hcoeff_main : (28 - 140/9 - J2UbR)*Isf -
        ((7*logM2+7*C4+7*C5)/logR)*Isf ≤
        (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*Isf -
        (J2UbR+(7*C4+7*C5)/logR)*Isf := by
      have h1 : (28 - 140/9 - 7*logM2/logR)*Isf ≤
          (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*Isf :=
        mul_le_mul_of_nonneg_right (by linarith only [h140_bound]) hIsf_nn
      have h2 : (28 - 140/9 - J2UbR)*Isf - ((7*logM2+7*C4+7*C5)/logR)*Isf =
          (28 - 140/9 - 7*logM2/logR)*Isf - (J2UbR+(7*C4+7*C5)/logR)*Isf := by ring
      linarith only [h1,h2]
    have hIsf_err : ((7*logM2+7*C4+7*C5)/logR)*Isf ≤
        C_Hsum*(7*logM2+7*C4+7*C5+1)*(logR+1)^6 := by
      have h1 : ((7*logM2+7*C4+7*C5)/logR)*Isf ≤
          ((7*logM2+7*C4+7*C5)/logR)*(C_Hsum*logR^7) :=
        mul_le_mul_of_nonneg_left (hIsf_le_H.trans hH_R_le) (by positivity)
      have h2 : ((7*logM2+7*C4+7*C5)/logR)*(C_Hsum*logR^7) =
          C_Hsum*(7*logM2+7*C4+7*C5)*logR^6 := by
        field_simp [hlogR_pos.ne']
      have h6 : logR^6≤ (logR+1)^6 := pow_le_pow_left₀ hlogR_pos.le (by linarith) 6
      have hCH_nn : 0≤ C_Hsum := by dsimp only [C_Hsum]; positivity
      have hK_nn : 0≤ C_Hsum*(7*logM2+7*C4+7*C5) :=
        mul_nonneg hCH_nn (by linarith only [hlogM2_nn,hC4_pos,hC5_pos])
      have h3 : C_Hsum*(7*logM2+7*C4+7*C5)*logR^6 ≤
          C_Hsum*(7*logM2+7*C4+7*C5)*(logR+1)^6 :=
        mul_le_mul_of_nonneg_left h6 hK_nn
      have h4 : 0≤ C_Hsum*(logR+1)^6 :=
        mul_nonneg hCH_nn (pow_nonneg (by linarith only [hlogR_pos]) 6)
      linarith only [h1,h2,h3,h4]
    have hpos_Isf := mul_le_mul_of_nonneg_left hIsf_lo J2coeff_pos.le
    have hlead : (1/200 : ℝ)*C_P*logR^7 ≤
        ((28 - 140/9 - J2UbR)*I0LoR - numHiR - 98/10000)*C_P*logR^7 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right margin_real_ge hCP_pos.le)
        (pow_nonneg hlogR_pos.le 7)
    have hEbin_bound : E_bin*(logR+1)^6≤ ((E_bin*2^6+1)/logR)*logR^7 := by
      have heq : ((E_bin*2^6+1)/logR)*logR^7=(E_bin*2^6+1)*logR^6 := by
        field_simp [hlogR_pos.ne']
      rw [heq]
      nlinarith only [hEbin_pos,hpow6_le,pow_nonneg hlogR_pos.le 6]
    have hEbin_expand : E_bin*(logR+1)^6 =
        (100*(2*M0)*(28 - 140/9 - J2UbR))*(logR+1)^6 +
        (100*(2*M0)*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
          100*C_Hsum*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14))*(logR+1)^6 +
        C_Hsum*(7*logM2+7*C4+7*C5+1)*(logR+1)^6 +
        (28*7*C2*C_Hsum+28*4*(2*M0))*(logR+1)^6 +
        100*(logR+1)^6 := by generalize (logR+1)^6=L6; dsimp only [E_bin,EbinVal,C_Hsum,logM2]; ring
    have hnn6 : 0≤ (logR+1)^6 := by positivity
    have hlead_exp : ((28 - 140/9 - J2UbR)*I0LoR - numHiR - 98/10000)*C_P*logR^7 =
        (28 - 140/9 - J2UbR)*(C_P*I0LoR*logR^7) -
        C_P*numHiR*logR^7 - (98/10000)*C_P*logR^7 := by generalize logR^7=L7; ring
    have hpos_exp : (28 - 140/9 - J2UbR)*(C_P*I0LoR*logR^7 - 100*(2*M0)*(logR+1)^6) =
        (28 - 140/9 - J2UbR)*(C_P*I0LoR*logR^7) -
        100*(2*M0)*(28 - 140/9 - J2UbR)*(logR+1)^6 := by
      generalize (logR+1)^6=L6; generalize logR^7=L7; ring
    have hlhs_exp : ((1/200 : ℝ)*C_P - (E_bin*2^6+1)/logR)*logR^7 =
        (1/200 : ℝ)*C_P*logR^7 - ((E_bin*2^6+1)/logR)*logR^7 := by
      generalize logR^7=L7; ring
    linarith only [hupper_main,hlower_main,hsmall_main,hcoeff_main,hIsf_err,
      hpos_Isf,hlead,hEbin_bound,hEbin_expand,hnn6,hlead_exp,hpos_exp,hlhs_exp]
  have hX_nn : (0 : ℝ)≤ (X : ℝ) := Nat.cast_nonneg X
  have hmain_X := mul_le_mul_of_nonneg_left hmain_comb hX_nn
  have hrem_tot : (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy) *
        (C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4) +
      C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ) +
      28*C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ) ≤
      (E_rem+1)*(logR+1)^28/(B : ℝ)^16*(X : ℝ)*logR^7 := by
    have h28 : (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy) *
        (C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4) ≤
        28*(C_om*(C_Hsum+1)^4*((logR+1)^28/(B : ℝ)^16)*(X : ℝ)) :=
      mul_le_mul hcoeff0_le28 hrem0_le (by positivity) (by norm_num)
    have hlog7_ge1 : (1 : ℝ)≤ logR^7 := one_le_pow₀ hlogR_ge1
    have h57 : 57*C_om*(C_Hsum+1)^4≤ E_rem+1 := by
      dsimp only [E_rem,EremVal,C_Hsum]
      have hCH4_nn : 0≤ C_om*(C_Hsum+1)^4 := by dsimp only [C_Hsum]; positivity
      linarith only [hCH4_nn]
    have hfrac_nn : 0≤ ((logR+1)^28/(B : ℝ)^16)*(X : ℝ) := by positivity
    calc _ ≤ (57*C_om*(C_Hsum+1)^4)*(((logR+1)^28/(B : ℝ)^16)*(X : ℝ)) := by
            linarith only [h28]
      _ ≤ (E_rem+1)*(((logR+1)^28/(B : ℝ)^16)*(X : ℝ)) :=
          mul_le_mul_of_nonneg_right h57 hfrac_nn
      _ ≤ (E_rem+1)*(((logR+1)^28/(B : ℝ)^16)*(X : ℝ))*logR^7 :=
          le_mul_of_one_le_right (by dsimp only [E_rem,EremVal,C_Hsum]; positivity) hlog7_ge1
      _ = (E_rem+1)*(logR+1)^28/(B : ℝ)^16*(X : ℝ)*logR^7 := by
          generalize (logR+1)^28=L28; generalize (B : ℝ)^16=B16; generalize logR^7=L7; ring
  have hstep0 : (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*((X : ℝ)*Isf) -
      (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy) *
        (C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4) ≤
      (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*(∑ n ∈ I,selbergW F7 R n) := by
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith only [hrem1] : (X : ℝ)*Isf -
        C_om*(R : ℝ)^2*((R : ℝ)^2)^((1 : ℝ)/100)*(Hsum F7 R)^4 ≤
        ∑ n ∈ I,selbergW F7 R n) hcoeff0_pos
    linarith only [hmul]
  have hlhs_rew : ((1/200 : ℝ)*C_P - (E_bin*2^6+1)/logR -
        (E_rem+1)*(logR+1)^28/(B : ℝ)^16)*(X : ℝ)*logR^7 =
      (X : ℝ)*(((1/200 : ℝ)*C_P - (E_bin*2^6+1)/logR)*logR^7) -
      (E_rem+1)*(logR+1)^28/(B : ℝ)^16*(X : ℝ)*logR^7 := by
    generalize (logR+1)^28=L28; generalize (B : ℝ)^16=B16; generalize logR^7=L7; ring
  have hX_dist : (X : ℝ)*((28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*Isf -
        (∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy)*(gF F7 p *
          ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r)) -
        28*∑ p ∈ Nat.primesLE B,gF F7 p *
          ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) =
      (28 - 7*log (((2*Msc F7 : ℕ) : ℝ)*(X : ℝ))/logy)*((X : ℝ)*Isf) -
      (X : ℝ)*(∑ p ∈ Nat.primesLE y,(1 - log (p : ℝ)/logy)*(gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r)) -
      (X : ℝ)*(28*∑ p ∈ Nat.primesLE B,gF F7 p *
        ∑ r ∈ (sfLE F7 R).filter (fun r => ¬ p ∣ r),(zW F7 R r+zW F7 R (p*r))^2/phiG F7 r) := by ring
  rw [hlhs_rew]
  linarith only [hscore_sum,hstep0,hrem_y,hrem_B,hrem_tot,hmain_X,hX_dist]

set_option maxHeartbeats 800000 in
lemma quantitative_sieve_pow_uniform (F7 : Form7) (Sbad : Finset ℕ)
    (hS_prime : ∀ p ∈ Sbad,p.Prime) (hS_7 : ∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP F7 p=7)
    {C_om C_P M0 C2 C3 C4 C5 : ℝ}
    (hCom_pos : 0< C_om) (hCP_pos : 0< C_P) (hM0_pos : 0< M0)
    (hC2_pos : 0< C2) (hC3_pos : 0< C3) (hC4_pos : 0< C4) (hC5_pos : 0< C5)
    (hCom : ∀ d : ℕ,Squarefree d → (omegaD F7 d : ℝ)≤ C_om*(d : ℝ)^((1 : ℝ)/100))
    (hH : ∀ u : ℕ,2≤ u → |Hsum F7 u - C_P*(log u)^7| ≤ M0*(log u+1)^6)
    (hC2 : ∀ n : ℕ,2≤ n → ∑ p ∈ Nat.primesLE n,(log p)^2/(p : ℝ) ≤
      (1/2)*(log n)^2+C2*(log n+1))
    (hC3 : ∀ n : ℕ,2≤ n → (1/3)*(log n)^3 - C3*(log n+1)^2 ≤
      ∑ p ∈ Nat.primesLE n,(log p)^3/(p : ℝ))
    (hC4 : ∀ a b : ℕ,2≤ a → a≤ b →
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) ≤
        log (log b/log a)+C4/log a)
    (hC5 : ∀ a b : ℕ,2≤ a → a≤ b →
      log b - log a - C5 ≤
        ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,log p/(p : ℝ))
    {B : ℕ} (hBmin : Bmin F7≤ B)
    (hM0_le : 64*M0≤ C_P*log ((B^100 : ℕ) : ℝ))
    (hE1_small : (EbinVal F7 Sbad C_P M0 C2 C3 C4 C5*2^6+1)/log ((B^100 : ℕ) : ℝ) ≤
      (1/800 : ℝ)*C_P)
    (hE2_small : (EremVal C_om C_P+1)*(log ((B^100 : ℕ) : ℝ)+1)^28/(B : ℝ)^16 ≤
      (1/800 : ℝ)*C_P) :
    ∃ U : Finset ℕ,
      ((B^400 : ℕ) : ℝ)/(log ((B^400 : ℕ) : ℝ))^7 ≤
        (400*28*(2 : ℝ)^58*C_P)*(U.card : ℝ) ∧
      ∀ n ∈ U,B^400< n ∧ n≤ 2*B^400 ∧
        (∀ i : Fin 7,∀ p ∈ (F7.s i*n+F7.c i).primeFactors,B< p) ∧
        (∑ i : Fin 7,(F7.s i*n+F7.c i).primeFactors.card)≤ 27 := by
  have hB6000 : 6000≤ B := (le_max_left _ _).trans hBmin
  have hBP0 : P0 F7≤ B := le_trans (Nat.le_succ _) ((le_max_left _ _).trans ((le_max_right _ _).trans hBmin))
  let X := B^400
  let R := B^100
  let logR := log (R : ℝ)
  have hB2_nat : 2≤ B := by omega
  have hR2 : 2≤ R := le_trans hB2_nat (Nat.le_self_pow (by norm_num) B)
  have hlogB_pos : 0< log (B : ℝ) := log_pos (by exact_mod_cast (show 1< B by omega))
  have hlogR_eq : logR=100*log (B : ℝ) := by dsimp only [logR,R]; rw [Nat.cast_pow,log_pow]; norm_num
  have hlogX_eq : log (X : ℝ)=4*logR := by
    dsimp only [X,logR,R]; rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]; ring
  have hlogR_ge1 : 1≤ logR := by
    have h3 : exp 1< 3 := exp_one_lt_d9.trans (by norm_num)
    have hB3 : (3 : ℝ)≤ B := by exact_mod_cast (show 3≤ B by omega)
    have h1 : 1≤ log (B : ℝ) := by rw [← log_exp 1]; exact log_le_log (exp_pos 1) (by linarith)
    linarith only [h1,hlogR_eq]
  have hlogR_pos : 0< logR := by linarith only [hlogR_ge1]
  have hpow6_le : (logR+1)^6≤ 2^6*logR^6 := by
    calc (logR+1)^6≤ (2*logR)^6 := pow_le_pow_left₀ (by linarith) (by linarith) 6
      _ = 2^6*logR^6 := mul_pow _ _ _
  have hH_R_le : Hsum F7 R≤ (2*C_P)*logR^7 := by
    have hb := (abs_le.mp (hH R hR2)).2
    have hM6 : M0*(logR+1)^6≤ C_P*logR^7 := by
      calc M0*(logR+1)^6≤ M0*(2^6*logR^6) :=
            mul_le_mul_of_nonneg_left hpow6_le hM0_pos.le
        _ = (64*M0)*logR^6 := by ring
        _ ≤ (C_P*logR)*logR^6 := mul_le_mul_of_nonneg_right hM0_le (pow_nonneg hlogR_pos.le 6)
        _ = C_P*logR^7 := by ring
    linarith only [hb,hM6]
  have hm := hb_main_ineq_uniform F7 Sbad hS_prime hS_7 hCom_pos hCP_pos hM0_pos
    hC2_pos hC3_pos hC4_pos hC5_pos hCom hH hC2 hC3 hC4 hC5 hBmin hM0_le
  have hsum_pos : ((1/400 : ℝ)*C_P)*(X : ℝ)*logR^7 ≤
      ∑ n ∈ Ioc X (2*X),selbergW F7 R n*Score F7 B n := by
    have hcoeff : (1/400 : ℝ)*C_P ≤
        (1/200 : ℝ)*C_P - (EbinVal F7 Sbad C_P M0 C2 C3 C4 C5*2^6+1)/logR -
          (EremVal C_om C_P+1)*(logR+1)^28/(B : ℝ)^16 := by
      linarith only [hE1_small,hE2_small]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg X))
      (pow_nonneg hlogR_pos.le 7)).trans hm
  let U := (Ioc X (2*X)).filter (fun n => 0< Score F7 B n)
  let K_W : ℝ := 28*((2 : ℝ)^29*C_P)^2
  refine ⟨U,?_,?_⟩
  · have hupper_U : ∑ n ∈ Ioc X (2*X),selbergW F7 R n*Score F7 B n ≤
        (U.card : ℝ)*(K_W*logR^14) := by
      rw [← sum_filter_add_sum_filter_not (Ioc X (2*X)) (fun n => 0< Score F7 B n)]
      have hneg : ∑ n ∈ (Ioc X (2*X)).filter (fun n => ¬ 0< Score F7 B n),
          selbergW F7 R n*Score F7 B n≤ 0 := by
        apply sum_nonpos; intro n hn
        exact mul_nonpos_of_nonneg_of_nonpos (selbergW_nonneg F7 R n)
          (not_lt.mp (mem_filter.mp hn).2)
      have hpos_U : ∑ n ∈ U,selbergW F7 R n*Score F7 B n ≤
          (U.card : ℝ)*(K_W*logR^14) := by
        calc ∑ n ∈ U,selbergW F7 R n*Score F7 B n
            ≤ ∑ _n ∈ U,(K_W*logR^14) := by
              apply sum_le_sum; intro n hn
              have hnI := mem_Ioc.mp (mem_filter.mp hn).1
              have hn0 : 0< n := lt_of_le_of_lt (Nat.zero_le X) hnI.1
              have hsc : 0< Score F7 B n := (mem_filter.mp hn).2
              have hmemU := mem_U_of_score_pos F7 hBP0 hn0 hsc
              have hw := selbergW_le_of_rough_primeFactors_le_27 F7 hR2 hB6000 hn0 hmemU.1 hmemU.2.1
              have hw2 : ((2 : ℝ)^28*Hsum F7 R)^2 ≤
                  ((2 : ℝ)^29*C_P)^2*logR^14 := by
                calc ((2 : ℝ)^28*Hsum F7 R)^2
                    ≤ ((2 : ℝ)^28*((2*C_P)*logR^7))^2 :=
                      pow_le_pow_left₀ (mul_nonneg (by positivity) (Hsum_nonneg F7 R))
                        (mul_le_mul_of_nonneg_left hH_R_le (by positivity)) 2
                  _ = ((2 : ℝ)^29*C_P)^2*logR^14 := by ring
              calc selbergW F7 R n*Score F7 B n≤ selbergW F7 R n*28 :=
                    mul_le_mul_of_nonneg_left (score_le_28 F7 B n) (selbergW_nonneg F7 R n)
                _ ≤ (((2 : ℝ)^29*C_P)^2*logR^14)*28 :=
                    mul_le_mul_of_nonneg_right (hw.trans hw2) (by norm_num)
                _ = K_W*logR^14 := by dsimp only [K_W]; ring
          _ = (U.card : ℝ)*(K_W*logR^14) := by rw [sum_const,nsmul_eq_mul]
      linarith only [hneg,hpos_U]
    have hcomb := hsum_pos.trans hupper_U
    have hlogR7_pos : 0< logR^7 := pow_pos hlogR_pos 7
    have hlogX7_ge : logR^7≤ (log (X : ℝ))^7 := by
      rw [hlogX_eq]
      exact pow_le_pow_left₀ hlogR_pos.le (by linarith only [hlogR_pos]) 7
    have hcancel : ((1/400 : ℝ)*C_P)*(X : ℝ)≤ (U.card : ℝ)*(K_W*logR^7) := by
      apply le_of_mul_le_mul_right _ hlogR7_pos
      calc ((1/400 : ℝ)*C_P)*(X : ℝ)*logR^7
          ≤ (U.card : ℝ)*(K_W*logR^14) := hcomb
        _ = (U.card : ℝ)*(K_W*logR^7)*logR^7 := by ring
    have hX_div : (X : ℝ)/(log (X : ℝ))^7≤ (X : ℝ)/logR^7 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg X) hlogR7_pos hlogX7_ge
    have hdiv2 : (X : ℝ)/logR^7≤ (400*28*(2 : ℝ)^58*C_P)*(U.card : ℝ) := by
      rw [div_le_iff₀ hlogR7_pos]
      have hKW_eq : 400*K_W/C_P=400*28*(2 : ℝ)^58*C_P := by
        dsimp only [K_W]; field_simp [hCP_pos.ne']
      rw [← hKW_eq]
      have hmul : (400*K_W/C_P)*(U.card : ℝ)*logR^7 =
          (400/C_P)*((U.card : ℝ)*(K_W*logR^7)) := by ring
      rw [hmul]
      have h1 := mul_le_mul_of_nonneg_left hcancel (show 0≤ 400/C_P by positivity)
      have h2 : (400/C_P)*(((1/400 : ℝ)*C_P)*(X : ℝ))=(X : ℝ) := by
        field_simp [hCP_pos.ne']
      linarith only [h1,h2]
    exact hX_div.trans hdiv2
  · intro n hn
    obtain ⟨hnI,hsc⟩ := mem_filter.mp hn
    obtain ⟨hgt,hle⟩ := mem_Ioc.mp hnI
    have hn0 : 0< n := lt_of_le_of_lt (Nat.zero_le X) hgt
    obtain ⟨_,_,hrough_i,hsum27⟩ := mem_U_of_score_pos F7 hBP0 hn0 hsc
    exact ⟨hgt,hle,hrough_i,hsum27⟩

end

lemma omegaD_le_const_rpow_uniform :
    ∃ C : ℝ,0< C ∧ ∀ (F7 : Form7) (d : ℕ),Squarefree d →
      (omegaD F7 d : ℝ)≤ C*(d : ℝ)^((1 : ℝ)/100) := by
  let S : Finset ℕ := (Finset.range (7^100+1)).filter Nat.Prime
  let C : ℝ := (7 : ℝ)^S.card
  refine ⟨C,by positivity,fun F7 d hd => ?_⟩
  have hd_prod : d=∏ p ∈ d.primeFactors,p := (Nat.prod_primeFactors_of_squarefree hd).symm
  have h1 : (omegaD F7 d : ℝ)=∏ p ∈ d.primeFactors,(omegaP F7 p : ℝ) := by
    unfold omegaD; push_cast; rfl
  have h2 : (d : ℝ)^((1 : ℝ)/100)=∏ p ∈ d.primeFactors,(p : ℝ)^((1 : ℝ)/100) := by
    conv_lhs => rw [hd_prod]
    push_cast
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
  rw [h1,h2]
  have hsplit : ∏ p ∈ d.primeFactors,(omegaP F7 p : ℝ) =
      (∏ p ∈ d.primeFactors.filter (· ∈ S),(omegaP F7 p : ℝ)) *
      (∏ p ∈ d.primeFactors.filter (· ∉ S),(omegaP F7 p : ℝ)) :=
    (prod_filter_mul_prod_filter_not d.primeFactors (· ∈ S) _).symm
  rw [hsplit]
  have hsmall : ∏ p ∈ d.primeFactors.filter (· ∈ S),(omegaP F7 p : ℝ)≤ C := by
    calc ∏ p ∈ d.primeFactors.filter (· ∈ S),(omegaP F7 p : ℝ)
        ≤ ∏ _p ∈ d.primeFactors.filter (· ∈ S),(7 : ℝ) := by
          apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
          intro p hp
          exact_mod_cast omegaP_le_seven F7 (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      _ = (7 : ℝ)^(d.primeFactors.filter (· ∈ S)).card := prod_const _
      _ ≤ (7 : ℝ)^S.card := by
          have hcard_le : (d.primeFactors.filter (· ∈ S)).card≤ S.card :=
            card_le_card fun p hp => (mem_filter.mp hp).2
          exact pow_le_pow_right₀ (by norm_num) hcard_le
  have hlarge : ∏ p ∈ d.primeFactors.filter (· ∉ S),(omegaP F7 p : ℝ) ≤
      ∏ p ∈ d.primeFactors.filter (· ∉ S),(p : ℝ)^((1 : ℝ)/100) := by
    apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
    intro p hp
    obtain ⟨hpf,hnotS⟩ := mem_filter.mp hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hgt : 7^100< p := by
      by_contra! hle
      exact hnotS (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle),hprime⟩)
    have h7le : (7 : ℝ)≤ (p : ℝ)^((1 : ℝ)/100) := by
      have hpow : (7 : ℝ)^(100 : ℕ)≤ (p : ℝ) := by exact_mod_cast hgt.le
      calc (7 : ℝ)=((7 : ℝ)^(100 : ℕ))^((1 : ℝ)/100) := by
            rw [← rpow_natCast,← rpow_mul (by norm_num)]
            norm_num
        _ ≤ (p : ℝ)^((1 : ℝ)/100) := rpow_le_rpow (by positivity) hpow (by norm_num)
    exact (Nat.cast_le.mpr (omegaP_le_seven F7 hprime)).trans h7le
  have hge1 : 1≤ ∏ p ∈ d.primeFactors.filter (· ∈ S),(p : ℝ)^((1 : ℝ)/100) := by
    apply one_le_prod
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    exact one_le_rpow (by exact_mod_cast hprime.one_le) (by norm_num)
  have hprod_split : ∏ p ∈ d.primeFactors,(p : ℝ)^((1 : ℝ)/100) =
      (∏ p ∈ d.primeFactors.filter (· ∈ S),(p : ℝ)^((1 : ℝ)/100)) *
      (∏ p ∈ d.primeFactors.filter (· ∉ S),(p : ℝ)^((1 : ℝ)/100)) :=
    (prod_filter_mul_prod_filter_not d.primeFactors (· ∈ S) _).symm
  rw [hprod_split]
  have hCnn : (0 : ℝ)≤ C := by positivity
  have hnn : 0≤ ∏ p ∈ d.primeFactors.filter (· ∉ S),(p : ℝ)^((1 : ℝ)/100) :=
    prod_nonneg fun _ _ => rpow_nonneg (Nat.cast_nonneg _) _
  calc (∏ p ∈ d.primeFactors.filter (· ∈ S),(omegaP F7 p : ℝ)) *
        (∏ p ∈ d.primeFactors.filter (· ∉ S),(omegaP F7 p : ℝ))
      ≤ C*(∏ p ∈ d.primeFactors.filter (· ∉ S),(p : ℝ)^((1 : ℝ)/100)) :=
        mul_le_mul hsmall hlarge (prod_nonneg fun _ _ => Nat.cast_nonneg _) hCnn
    _ ≤ C*((∏ p ∈ d.primeFactors.filter (· ∈ S),(p : ℝ)^((1 : ℝ)/100)) *
          (∏ p ∈ d.primeFactors.filter (· ∉ S),(p : ℝ)^((1 : ℝ)/100))) := by
        apply mul_le_mul_of_nonneg_left _ hCnn
        exact le_mul_of_one_le_left hnn hge1
namespace HeathBrownSeven
def num : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::l => p^e*num l

def cnt : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_,e)::l => (e+1)*cnt l

def valid : List (ℕ × ℕ) → Bool
  | [] => true
  | (p,e)::l => decide p.Prime && decide ((p^e).Coprime (num l)) && valid l

theorem count_factors (l : List (ℕ × ℕ)) (h : valid l=true) : σ 0 (num l)=cnt l := by
  induction l with
  | nil => simp [num,cnt]
  | cons entry l ih =>
    obtain ⟨p,e⟩ := entry
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [num,cnt,ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h.1.2,
      ArithmeticFunction.sigma_zero_apply_prime_pow h.1.1,ih h.2]

def perm : Fin 7 → ℕ := ![4,1,0,5,2,3,6]
def primes : Fin 8 → ℕ := ![2,3,5,7,11,13,17,19]
def factors (i : Fin 7) (j : Option (Fin 7)) : List (ℕ × ℕ) :=
  List.ofFn fun h : Fin 8 =>
    let e := (perm i) ^^^ h.val
    (primes h,match j with | none => e | some k => e - ((perm k) ^^^ h.val))

def part (i : Fin 7) := num (factors i none)
def cofactor (i j : Fin 7) := num (factors i (some j))

theorem divisor_balance (i j : Fin 7) :
    σ 0 (part i)*σ 0 (cofactor j i)=σ 0 (part j)*σ 0 (cofactor i j) := by
  have hv : ∀ (a : Fin 7) (b : Option (Fin 7)),valid (factors a b)=true := by decide +kernel
  simp only [part,cofactor,count_factors _ (hv _ _)]
  exact (show ∀ (a b : Fin 7),cnt (factors a none)*cnt (factors b (some a)) =
    cnt (factors b none)*cnt (factors a (some b)) from by decide +kernel) i j

def shift : ℕ := 54293842776972455825610115246506857935407049442876485652587138012176197082363848973554568012581081827954864143527210512938933489767457530604277755014021315536257675889875856367945106079919662563014127674578992178723872970335872100925430927720457406693350569276823257365284362443006630129704144511962118462291104914955408003372875141121624418101503642821350647842907928268690580084906604888035965316138404279493095257134509918541137864534943561550794369402096222596150394455160059058953217298544590998125598185796832629109892005212820910117967862854146987213746066420750477479722837593144154610950156864012238889525018273310353119783150036757029237425659673275861230853898376237600628019292815889704196124192996825798597824822703431526904911463602730558907099515579759300099298464185970555616211086404359182601995655034323955503390770129057984204606463996493798516859652130992412530124133397604877068692508104247154554534836892118736190835613779723932902958353710909260476791982089838630920793942842306993389940269452424494848267739230228638998023588104815340649268742217725857500174050311423085334934277896809642035288295759874805353895560140979280224676483666067700033338650803153437485439508855751958403906358326017110943693026615909669169156690847093985881233901893229702887820215130978488844439471972456419940958404602072356450737039948662546043495035836446172006098625119764119954835234345226701601815995162586333907319972491572661369128910614668197591575144019038772864091185985577459818348260091912791873705117927670700227266886703500766346159498021235927261818219153500000000
def offsets : Fin 7 → ℕ := ![1289242341647646750000,1087769754549337068139257076750,3017252254998615707186270832675,78354300210436852307898467208663359629652331708067500000,78354300210436852307898467226043170707260260150637903788,156708600420873704615796934423592430221811711620882837880,391771501052184261539492336043316795831721061998053080000]
def pt (i : Fin 7) := shift+offsets i

def cert (a b u v u' v' : ℕ) : Bool :=
  let d := b-a
  let f := d/(u.gcd v)
  let x := a/(u*f)
  let y := b/(v*f)
  decide (d=a.gcd b ∧ (u*f)*x=a ∧ (v*f)*y=b ∧ u'*x=a/d ∧ v'*y=b/d ∧
    u.Coprime f ∧ v.Coprime f ∧ (u*f).Coprime x ∧ (v*f).Coprime y ∧
    u'.Coprime x ∧ v'.Coprime y)

theorem cert_sound {a b u v u' v' : ℕ} (h : cert a b u v u' v'=true)
    (balance : σ 0 u*σ 0 v'=σ 0 v*σ 0 u') :
    b-a=a.gcd b ∧ σ 0 a*σ 0 (b/(b-a))=σ 0 b*σ 0 (a/(b-a)) := by
  let f := (b-a)/(u.gcd v)
  let x := a/(u*f)
  let y := b/(v*f)
  change decide ((b-a)=a.gcd b ∧ (u*f)*x=a ∧ (v*f)*y=b ∧
    u'*x=a/(b-a) ∧ v'*y=b/(b-a) ∧ u.Coprime f ∧ v.Coprime f ∧
    (u*f).Coprime x ∧ (v*f).Coprime y ∧ u'.Coprime x ∧ v'.Coprime y)=true at h
  obtain ⟨g,ax,by',qx,qy,uf,vf,ux,vy,ux',vy'⟩ := of_decide_eq_true h
  refine ⟨g,?_⟩
  rw [←qy,←qx,←ax,←by']
  simp only [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ux,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime vy,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime uf,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime vf,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime ux',
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime vy']
  calc
    _ = (σ 0 u*σ 0 v')*(σ 0 f*σ 0 x*σ 0 y) := by ring
    _ = _ := by rw [balance]; ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1800000 in
theorem seven : ∃ a : Fin 7 → ℕ,StrictMono a ∧ (∀ i,0< a i) ∧
    ∀ i j,i< j → a j - a i=(a i).gcd (a j) ∧
      σ 0 (a i)*σ 0 (a j/(a j - a i))=σ 0 (a j)*σ 0 (a i/(a j - a i)) := by
  have checked : ∀ i j : Fin 7,i<j → cert (pt i) (pt j) (part i) (part j) (cofactor i j) (cofactor j i)=true := by
    decide +kernel
  refine ⟨pt,?_,?_,fun i j h => cert_sound (checked i j h) (divisor_balance i j)⟩
  · exact fun i j h => Nat.add_lt_add_left
      ((show ∀ a b : Fin 7,a<b → offsets a< offsets b from by decide +kernel) i j h) _
  · intro i
    exact Nat.add_pos_left (show 0<shift from by decide +kernel) _

end HeathBrownSeven
namespace SquareFactorCount

lemma modulus_dvd_sub {a b q m n : ℕ} (hc : a.Coprime q) (hmn : m≤ n)
    (hm : q ∣ a*m+b) (hn : q ∣ a*n+b) : q ∣ n - m := by
  have heq : (a*m+b)+a*(n - m)=a*n+b := by
    rw [Nat.add_right_comm,← Nat.mul_add,Nat.add_sub_of_le hmn]
  have hsum : q ∣ (a*m+b)+a*(n - m) := by rwa [heq]
  exact hc.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right hm).mpr hsum)

theorem card_dvd_affine_le {a b q N : ℕ} (hq : 0< q) (hc : a.Coprime q) :
    ((Icc 1 N).filter (fun n => q ∣ a*n+b)).card≤ N/q+1 := by
  let S := (Icc 1 N).filter (fun n => q ∣ a*n+b)
  change S.card≤ N/q+1
  rw [← card_range (N/q+1)]
  have injective_on_hits (m n : ℕ) (hm : m ∈ S) (hn : n ∈ S) (hmn : m≤ n)
      (he : m/q=n/q) : m=n := by
    have hd := modulus_dvd_sub hc hmn (mem_filter.mp hm).2 (mem_filter.mp hn).2
    have hmdecomp := Nat.mod_add_div m q
    have hndecomp := Nat.mod_add_div n q
    rw [he] at hmdecomp
    have hmod := Nat.mod_lt n hq
    have hlt : n - m< q := by omega
    by_contra hne
    have hpos : 0< n - m := by omega
    exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hd)
  apply card_le_card_of_injOn (fun n => n/q)
  · intro n hn
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2)
  · intro m hm n hn he
    rcases le_total m n with hmn | hnm
    · exact injective_on_hits m n hm hn hmn he
    · exact (injective_on_hits n m hn hm hnm he.symm).symm

theorem card_prime_square_dvd_affine_le {a b p N : ℕ} (ha : 0< a) (hp : p.Prime) (hap : a< p) :
    ((Icc 1 N).filter (fun n => p^2 ∣ a*n+b)).card≤ N/p^2+1 := by
  have hpa : ¬p ∣ a := fun h => hap.not_ge (Nat.le_of_dvd ha h)
  exact card_dvd_affine_le (pow_pos hp.pos _) (hp.coprime_pow_of_not_dvd hpa)

theorem card_bad_for_primes_le {a b N : ℕ} (ha : 0< a) {P : Finset ℕ}
    (hp : ∀ p ∈ P,p.Prime) (hap : ∀ p ∈ P,a< p) :
    ((Icc 1 N).filter (fun n => ∃ p ∈ P,p^2 ∣ a*n+b)).card ≤
      ∑ p ∈ P,(N/p^2+1) := by
  classical
  let S (p : ℕ) := (Icc 1 N).filter (fun n => p^2 ∣ a*n+b)
  have heq : (Icc 1 N).filter (fun n => ∃ p ∈ P,p^2 ∣ a*n+b)=P.biUnion S := by
    ext n
    simp only [mem_filter,mem_biUnion,S]
    tauto
  rw [heq]
  exact card_biUnion_le.trans
    (sum_le_sum fun p hpP => card_prime_square_dvd_affine_le ha (hp p hpP) (hap p hpP))

lemma inverse_square_tail_le (B T : ℕ) (hB : 0< B) :
    (∑ p ∈ Ioc B T,1/(p : ℝ)^2)≤ 1/(B : ℝ) := by
  let shift : ℕ ↪ ℕ := ⟨fun k => B+k+1,by
    intro x y h
    change B+x+1=B+y+1 at h
    omega⟩
  have hIoc : (Finset.range (T - B)).map shift=Ioc B T := by
    ext p
    simp only [Finset.mem_map,mem_range,mem_Ioc]
    change (∃ k : ℕ,k< T - B ∧ B+k+1=p) ↔ B< p ∧ p≤ T
    exact ⟨by rintro ⟨k,hk,rfl⟩; omega,fun hp => ⟨p - B - 1,by omega,by omega⟩⟩
  rw [← hIoc,sum_map]
  change (∑ k ∈ Finset.range (T - B),1/((B+k+1 : ℕ) : ℝ)^2)≤ _
  let f (k : ℕ) : ℝ := 1/((B+k : ℕ) : ℝ)
  calc
    _ ≤ ∑ k ∈ Finset.range (T - B),(f k - f (k+1)) := by
      refine sum_le_sum fun k _ => ?_
      let c : ℝ := ((B+k : ℕ) : ℝ)
      have hc : 0< c := by dsimp [c]; exact_mod_cast (show 0< B+k by omega)
      have hshift : ((B+k+1 : ℕ) : ℝ)=c+1 := by simp only [Nat.cast_add,Nat.cast_one,c]
      rw [hshift]
      have hf : f (k+1)=1/(c+1) := by dsimp [f]; rw [← Nat.add_assoc,hshift]
      rw [hf]
      change 1/(c+1)^2≤ 1/c - 1/(c+1)
      calc
        _ ≤ 1/(c*(c+1)) := by
          apply one_div_le_one_div_of_le (by positivity)
          nlinarith
        _ = _ := by
          field_simp
          ring
    _ = f 0 - f (T - B) := sum_range_sub' f _
    _ ≤ 1/(B : ℝ) := by simpa [f] using sub_le_self (f 0) (show 0≤ f (T - B) by dsimp [f]; positivity)

def largePrimeSquareRows (a b B N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n =>
    ∃ p ∈ (Ioc B (Nat.sqrt (a*N+b))).filter Nat.Prime,p^2 ∣ a*n+b

theorem mem_largePrimeSquareRows {a b B N n : ℕ} (ha : 0< a) :
    n ∈ largePrimeSquareRows a b B N ↔
      n ∈ Icc 1 N ∧ ∃ p,p.Prime ∧ B< p ∧ p^2 ∣ a*n+b := by
  rw [largePrimeSquareRows,mem_filter]
  refine and_congr_right fun hn => ⟨?_,?_⟩
  · rintro ⟨p,hp,hd⟩
    obtain ⟨hpi,hp⟩ := mem_filter.mp hp
    exact ⟨p,hp,(mem_Ioc.mp hpi).1,hd⟩
  · rintro ⟨p,hp,hBp,hd⟩
    have hpos : 0< a*n+b := by
      have hnpos : 0< n := (mem_Icc.mp hn).1
      positivity
    have hupper : a*n+b≤ a*N+b := by gcongr; exact (mem_Icc.mp hn).2
    have hcutoff : p≤ Nat.sqrt (a*N+b) :=
      Nat.le_sqrt'.mpr ((Nat.le_of_dvd hpos hd).trans hupper)
    exact ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp,hcutoff⟩,hp⟩,hd⟩

theorem card_largePrimeSquareRows_le {a b B N : ℕ} (ha : 0< a) (haB : a≤ B) :
    ((largePrimeSquareRows a b B N).card : ℝ)≤ N/(B : ℝ)+Nat.sqrt (a*N+b) := by
  let T := Nat.sqrt (a*N+b)
  let P := (Ioc B T).filter Nat.Prime
  have hP : P ⊆ Ioc B T := filter_subset _ _
  have hcount : (largePrimeSquareRows a b B N).card≤ ∑ p ∈ P,(N/p^2+1) :=
    card_bad_for_primes_le ha (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hp => haB.trans_lt (mem_Ioc.mp (hP hp)).1)
  have hsum : (∑ p ∈ P,1/(p : ℝ)^2)≤ 1/(B : ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hP (by intros; positivity)).trans
      (inverse_square_tail_le B T (ha.trans_le haB))
  have hcard : P.card≤ T := by
    calc
      _ ≤ (Ioc B T).card := card_le_card hP
      _ ≤ T := by simp
  change ((largePrimeSquareRows a b B N).card : ℝ)≤ N/(B : ℝ)+T
  calc
    _ ≤ ((∑ p ∈ P,(N/p^2+1) : ℕ) : ℝ) := by exact_mod_cast hcount
    _ ≤ ∑ p ∈ P,((N : ℝ)*(1/(p : ℝ)^2)+1) := by
      push_cast
      refine sum_le_sum fun p _ => ?_
      have h := Nat.cast_div_le (α := ℝ) (m := N) (n := p^2)
      push_cast at h
      simpa only [mul_one_div] using add_le_add h (le_refl (1 : ℝ))
    _ = (N : ℝ)*(∑ p ∈ P,1/(p : ℝ)^2)+P.card := by
      rw [sum_add_distrib,Finset.mul_sum]
      simp
    _ ≤ (N : ℝ)*(1/(B : ℝ))+T :=
      add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity)) (by exact_mod_cast hcard)
    _ = _ := by rw [mul_one_div]

end SquareFactorCount
lemma distinct_sum (U : Finset ℕ) (pos : ∀ t∈U,0<t) :
    U.card*(U.card+1)≤2*∑ t∈U,t := by
  induction U using Finset.strongInductionOn
  · rename_i U h
    by_cases ne : U.Nonempty
    · let t := U.max' ne
      have ht : t∈U := max'_mem _ _
      have dom : U⊆Icc 1 t := fun w hw => mem_Icc.mpr ⟨pos w hw,le_max' U w hw⟩
      have card : U.card≤t := (card_le_card dom).trans_eq (by simp)
      have old := h (U.erase t) (erase_ssubset ht) (fun w hw => pos w (mem_of_mem_erase hw))
      have cnt := card_erase_add_one ht
      have sm := sum_erase_add (s:=U) (fun a : ℕ => a) ht
      rw [←cnt] at card ⊢
      nlinarith
    · simp [not_nonempty_iff_eq_empty.mp ne]

lemma square_tau {a : ℕ} (sq : Squarefree a) :
    σ 0 a=2^a.primeFactors.card := by
  rw [ArithmeticFunction.sigma_zero_apply,Nat.card_divisors sq.ne_zero]
  calc
    _ = ∏ _p∈a.primeFactors,2 := by
      apply prod_congr rfl
      intro p hp
      rw [Nat.factorization_eq_one_of_squarefree sq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    _ = _ := by simp

lemma pair (f : Fin 7 → ℕ) (pos : ∀ i,0<f i) (small : (∑ i,f i)≤27) :
    ∃ i j,i<j ∧ f i=f j := by
  by_contra! diff
  have inj : Function.Injective f := by
    intro a b eq
    rcases lt_trichotomy a b with ab|ab|ab
    · exact False.elim (diff a b ab eq)
    · exact ab
    · exact False.elim (diff b a ab eq.symm)
  have lo := distinct_sum (univ.image f) (by
    intro t ht
    obtain ⟨a,_,rfl⟩ := mem_image.mp ht
    exact pos a)
  rw [card_image_of_injective _ inj,sum_image inj.injOn] at lo
  simp only [card_univ,Fintype.card_fin] at lo
  omega

set_option maxHeartbeats 600000 in
lemma sieve_squarefree_pow_uniform (F7 : Form7) {C_abs : ℝ} (hC_pos : 0< C_abs)
    {B : ℕ} (hBmin : Bmin F7≤ B)
    {U : Finset ℕ}
    (hU_card : ((B^400 : ℕ) : ℝ)/(log ((B^400 : ℕ) : ℝ))^7≤ C_abs*(U.card : ℝ))
    (hU_prop : ∀ n ∈ U,B^400< n ∧ n≤ 2*B^400 ∧
      (∀ i : Fin 7,∀ p ∈ (F7.s i*n+F7.c i).primeFactors,B< p) ∧
      (∑ i : Fin 7,(F7.s i*n+F7.c i).primeFactors.card)≤ 27)
    (hsq_loss : 7*((2*((B^400 : ℕ) : ℝ))/(B : ℝ) +
      sqrt ((2*Msc F7*B^400 : ℕ) : ℝ)) ≤
      ((B^400 : ℕ) : ℝ)/(2*C_abs*(log ((B^400 : ℕ) : ℝ))^7)) :
    ∃ Usf : Finset ℕ,
      ((B^400 : ℕ) : ℝ)/(log ((B^400 : ℕ) : ℝ))^7≤ (2*C_abs)*(Usf.card : ℝ) ∧
      ∀ n ∈ Usf,B^400< n ∧ n≤ 2*B^400 ∧
        (∀ i : Fin 7,1< F7.s i*n+F7.c i ∧ Squarefree (F7.s i*n+F7.c i) ∧
          ∀ p ∈ (F7.s i*n+F7.c i).primeFactors,B< p) ∧
        (∑ i : Fin 7,(F7.s i*n+F7.c i).primeFactors.card)≤ 27 := by
  let X := B^400
  let N := 2*X
  let Usf := U.filter (fun n => ∀ i : Fin 7,Squarefree (F7.s i*n+F7.c i))
  let D := U.filter (fun n => ¬ ∀ i : Fin 7,Squarefree (F7.s i*n+F7.c i))
  have hB6000 : 6000≤ B := (le_max_left _ _).trans hBmin
  have hBM2 : 2*Msc F7≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans hBmin)
  have hX1 : 1≤ X := one_le_pow₀ (by omega)
  have hD_sub : D ⊆ (Finset.univ : Finset (Fin 7)).biUnion
      (fun i => SquareFactorCount.largePrimeSquareRows (F7.s i) (F7.c i) B N) := by
    intro n hn
    obtain ⟨hnU,hnot⟩ := mem_filter.mp hn
    push Not at hnot
    obtain ⟨i,hnsq⟩ := hnot
    obtain ⟨hgt,hle,hrough,_⟩ := hU_prop n hnU
    have hn1 : 1≤ n := by omega
    have hval_pos : 0< F7.s i*n+F7.c i :=
      Nat.add_pos_left (Nat.mul_pos (F7.hs i) hn1) _
    have hex_sq : ∃ p,p.Prime ∧ p^2 ∣ F7.s i*n+F7.c i := by
      have hnot_sf : ¬ ∀ p : ℕ,p.Prime → ¬ p*p ∣ F7.s i*n+F7.c i := by
        intro hall
        exact hnsq ((Nat.squarefree_iff_prime_squarefree).mpr hall)
      push Not at hnot_sf
      obtain ⟨p,hp,hpp⟩ := hnot_sf
      exact ⟨p,hp,by simpa [sq] using hpp⟩
    obtain ⟨p,hp,hp2⟩ := hex_sq
    have hp_dvd : p ∣ F7.s i*n+F7.c i := (dvd_pow_self p (by norm_num : 2 ≠ 0)).trans hp2
    have hp_mem : p ∈ (F7.s i*n+F7.c i).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp,hp_dvd,hval_pos.ne'⟩
    have hBp : B< p := hrough i p hp_mem
    refine mem_biUnion.mpr ⟨i,mem_univ i,?_⟩
    exact (SquareFactorCount.mem_largePrimeSquareRows (F7.hs i)).mpr
      ⟨mem_Icc.mpr ⟨hn1,hle⟩,p,hp,hBp,hp2⟩
  have hD_card : (D.card : ℝ)≤ 7*((2*(X : ℝ))/(B : ℝ) +
      sqrt ((2*Msc F7*X : ℕ) : ℝ)) := by
    have h1 : D.card≤ ∑ i : Fin 7,
        (SquareFactorCount.largePrimeSquareRows (F7.s i) (F7.c i) B N).card :=
      (card_le_card hD_sub).trans card_biUnion_le
    have h1R : (D.card : ℝ)≤ ∑ i : Fin 7,
        ((SquareFactorCount.largePrimeSquareRows (F7.s i) (F7.c i) B N).card : ℝ) := by
      exact_mod_cast h1
    refine h1R.trans ?_
    calc ∑ i : Fin 7,((SquareFactorCount.largePrimeSquareRows (F7.s i) (F7.c i) B N).card : ℝ)
        ≤ ∑ _i : Fin 7,((2*(X : ℝ))/(B : ℝ)+sqrt ((2*Msc F7*X : ℕ) : ℝ)) := by
          apply sum_le_sum; intro i _
          have hsiB : F7.s i≤ B := (s_le_Msc F7 i).trans (by omega)
          have hrow := SquareFactorCount.card_largePrimeSquareRows_le (b := F7.c i) (N := N) (F7.hs i) hsiB
          have hN_cast : (N : ℝ)=2*(X : ℝ) := by dsimp only [N]; push_cast; ring
          rw [hN_cast] at hrow
          have hsc : F7.s i*N+F7.c i≤ 2*Msc F7*X := by
            have h1' := s_add_c_le_Msc F7 i
            dsimp only [N]
            nlinarith
          have hsq_le : (Nat.sqrt (F7.s i*N+F7.c i) : ℝ)≤ sqrt ((2*Msc F7*X : ℕ) : ℝ) := by
            have h2 : ((Nat.sqrt (F7.s i*N+F7.c i) : ℝ))^2≤ ((2*Msc F7*X : ℕ) : ℝ) := by
              have := Nat.sqrt_le (F7.s i*N+F7.c i)
              have hnat : Nat.sqrt (F7.s i*N+F7.c i)*Nat.sqrt (F7.s i*N+F7.c i)≤ 2*Msc F7*X :=
                this.trans hsc
              rw [sq]; exact_mod_cast hnat
            calc (Nat.sqrt (F7.s i*N+F7.c i) : ℝ)
                = sqrt ((Nat.sqrt (F7.s i*N+F7.c i) : ℝ)^2) :=
                  (sqrt_sq (Nat.cast_nonneg _)).symm
              _ ≤ sqrt ((2*Msc F7*X : ℕ) : ℝ) := sqrt_le_sqrt h2
          linarith only [hrow,hsq_le]
      _ = 7*((2*(X : ℝ))/(B : ℝ)+sqrt ((2*Msc F7*X : ℕ) : ℝ)) := by simp; ring
  have hpart : (Usf.card : ℝ)+(D.card : ℝ)=(U.card : ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := U)
      (p := fun n => ∀ i : Fin 7,Squarefree (F7.s i*n+F7.c i))
  refine ⟨Usf,?_,?_⟩
  · have hD_le : C_abs*(D.card : ℝ) ≤
        ((X : ℝ)/(log (X : ℝ))^7)/2 := by
      have h1 := mul_le_mul_of_nonneg_left (hD_card.trans hsq_loss) hC_pos.le
      have heq : C_abs*((X : ℝ)/(2*C_abs*(log (X : ℝ))^7)) =
          ((X : ℝ)/(log (X : ℝ))^7)/2 := by
        field_simp [hC_pos.ne']
      linarith only [h1,heq]
    have hU_split : C_abs*(U.card : ℝ)=C_abs*(Usf.card : ℝ)+C_abs*(D.card : ℝ) := by
      rw [← hpart]; ring
    linarith only [hU_card,hU_split,hD_le]
  · intro n hn
    obtain ⟨hnU,hsf⟩ := mem_filter.mp hn
    obtain ⟨hgt,hle,hrough,hsum27⟩ := hU_prop n hnU
    refine ⟨hgt,hle,fun i => ⟨?_,hsf i,hrough i⟩,hsum27⟩
    have hsi : 1≤ F7.s i := F7.hs i
    have hX_ge2 : 2≤ X := le_trans (by omega : 2≤ B) (Nat.le_self_pow (Nat.succ_ne_zero 399) B)
    nlinarith

noncomputable section

lemma sum_rpow_neg34_le (T : Finset ℕ) (hpos : ∀ p ∈ T,1≤ p) :
    ∑ p ∈ T,(p : ℝ)^(-(3 : ℝ)/4)≤ 2*((T.card : ℝ)+1)^((5 : ℝ)/8) := by
  let M : ℝ := (T.card : ℝ)+1
  have hM1 : 1≤ M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) T.card]
  have hM_pos : 0< M := by linarith
  let H : ℕ := ⌊M^((1 : ℝ)/2)⌋₊
  have hH_le : (H : ℝ)≤ M^((1 : ℝ)/2) := Nat.floor_le (by positivity)
  have hH_gt : M^((1 : ℝ)/2)< (H : ℝ)+1 := Nat.lt_floor_add_one _
  rw [← sum_filter_add_sum_filter_not T (fun p => p≤ H)]
  have hsmall : ∑ p ∈ T.filter (fun p => p≤ H),(p : ℝ)^(-(3 : ℝ)/4)≤ M^((5 : ℝ)/8) := by
    have hsub : T.filter (fun p => p≤ H) ⊆ Icc 1 H := by
      intro p hp
      obtain ⟨hpT,hpH⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨hpos p hpT,hpH⟩
    have hcard : ((T.filter (fun p => p≤ H)).card : ℝ)≤ (H : ℝ) := by
      have h1 := card_le_card hsub
      rw [Nat.card_Icc] at h1
      exact_mod_cast (show (T.filter (fun p => p≤ H)).card≤ H by omega)
    calc ∑ p ∈ T.filter (fun p => p≤ H),(p : ℝ)^(-(3 : ℝ)/4)
        ≤ ∑ _p ∈ T.filter (fun p => p≤ H),(1 : ℝ) := by
          apply sum_le_sum; intro p hp
          have hp1 : (1 : ℝ)≤ (p : ℝ) := by exact_mod_cast hpos p (mem_filter.mp hp).1
          exact rpow_le_one_of_one_le_of_nonpos hp1 (by norm_num)
      _ = ((T.filter (fun p => p≤ H)).card : ℝ) := by simp
      _ ≤ (H : ℝ) := hcard
      _ ≤ M^((1 : ℝ)/2) := hH_le
      _ ≤ M^((5 : ℝ)/8) := rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  have hlarge : ∑ p ∈ T.filter (fun p => ¬ p≤ H),(p : ℝ)^(-(3 : ℝ)/4)≤ M^((5 : ℝ)/8) := by
    have hcard : ((T.filter (fun p => ¬ p≤ H)).card : ℝ)≤ M := by
      have h1 : (T.filter (fun p => ¬ p≤ H)).card≤ T.card := card_le_card (filter_subset _ _)
      have h1R : ((T.filter (fun p => ¬ p≤ H)).card : ℝ)≤ (T.card : ℝ) := by exact_mod_cast h1
      dsimp only [M]; linarith
    calc ∑ p ∈ T.filter (fun p => ¬ p≤ H),(p : ℝ)^(-(3 : ℝ)/4)
        ≤ ∑ _p ∈ T.filter (fun p => ¬ p≤ H),M^(-(3 : ℝ)/8) := by
          apply sum_le_sum; intro p hp
          have hp_gt : H+1≤ p := by have := (mem_filter.mp hp).2; omega
          have hp_ge : M^((1 : ℝ)/2)≤ (p : ℝ) := by
            have : ((H+1 : ℕ) : ℝ)≤ (p : ℝ) := by exact_mod_cast hp_gt
            push_cast at this; linarith
          have h1 : (p : ℝ)^(-(3 : ℝ)/4)≤ (M^((1 : ℝ)/2))^(-(3 : ℝ)/4) :=
            rpow_le_rpow_of_nonpos (rpow_pos_of_pos hM_pos _) hp_ge (by norm_num)
          have h2 : (M^((1 : ℝ)/2))^(-(3 : ℝ)/4)=M^(-(3 : ℝ)/8) := by
            rw [← rpow_mul hM_pos.le]; norm_num
          rwa [h2] at h1
      _ = ((T.filter (fun p => ¬ p≤ H)).card : ℝ)*M^(-(3 : ℝ)/8) := by
          rw [sum_const,nsmul_eq_mul]
      _ ≤ M*M^(-(3 : ℝ)/8) :=
          mul_le_mul_of_nonneg_right hcard (rpow_nonneg hM_pos.le _)
      _ = M^((5 : ℝ)/8) := by
          have h1 : M^(1 : ℝ)*M^(-(3 : ℝ)/8)=M^((5 : ℝ)/8) := by
            rw [← rpow_add hM_pos]; norm_num
          simpa [rpow_one] using h1
  linarith

lemma sum_inv_le_sum_rpow_neg34 (T : Finset ℕ) (hpos : ∀ p ∈ T,1≤ p) :
    ∑ p ∈ T,(1 : ℝ)/(p : ℝ)≤ ∑ p ∈ T,(p : ℝ)^(-(3 : ℝ)/4) := by
  apply sum_le_sum; intro p hp
  have hp1 : (1 : ℝ)≤ (p : ℝ) := by exact_mod_cast hpos p hp
  have hp_pos : (0 : ℝ)< (p : ℝ) := by linarith
  have h1 : (1 : ℝ)/(p : ℝ)=(p : ℝ)^(-(1 : ℝ)) := by
    rw [rpow_neg_one,one_div]
  rw [h1]
  exact rpow_le_rpow_of_exponent_le hp1 (by norm_num)

lemma log_cube_div_le (p : ℕ) (hp : 1≤ p) :
    7*(log (p : ℝ))^3/(p : ℝ)≤ 189 := by
  have hp_pos : (0 : ℝ)< p := by exact_mod_cast hp
  have hp1 : (1 : ℝ)≤ p := by exact_mod_cast hp
  have hlog_nn : 0≤ log (p : ℝ) := log_nonneg hp1
  have h1 : log ((p : ℝ)^((1 : ℝ)/3))≤ (p : ℝ)^((1 : ℝ)/3) := by
    linarith [log_le_sub_one_of_pos (rpow_pos_of_pos hp_pos ((1 : ℝ)/3))]
  rw [log_rpow hp_pos] at h1
  have hlog_le : log (p : ℝ)≤ 3*(p : ℝ)^((1 : ℝ)/3) := by linarith
  have hcube : (log (p : ℝ))^3≤ 27*(p : ℝ) := by
    calc (log (p : ℝ))^3
        ≤ (3*(p : ℝ)^((1 : ℝ)/3))^3 := pow_le_pow_left₀ hlog_nn hlog_le 3
      _ = 27*((p : ℝ)^((1 : ℝ)/3))^(3 : ℕ) := by ring
      _ = 27*(p : ℝ) := by
          congr 1
          rw [← rpow_natCast,← rpow_mul hp_pos.le]
          norm_num
  rw [div_le_iff₀ hp_pos]
  linarith

lemma one_sub_inv_pow6_bounds {p : ℕ} (hp60 : 60< p) :
    exp (-12/(p : ℝ))≤ (1 - 1/(p : ℝ))^6 ∧ (1 - 1/(p : ℝ))^6≤ 1 := by
  have hp60r : (60 : ℝ)< p := by exact_mod_cast hp60
  have hp_pos : (0 : ℝ)< p := by linarith
  have h1m_pos : 0< 1 - 1/(p : ℝ) := by
    have : 1/(p : ℝ)< 1 := (div_lt_one hp_pos).mpr (by linarith)
    linarith
  have h1m_le1 : 1 - 1/(p : ℝ)≤ 1 := by
    have : 0≤ 1/(p : ℝ) := by positivity
    linarith
  constructor
  · have hinv : (1 - 1/(p : ℝ))⁻¹≤ exp (2/(p : ℝ)) := by
      have hge_half : (1/2 : ℝ)≤ 1 - 1/(p : ℝ) := by
        have : 1/(p : ℝ)≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have halg : (1 - 1/(p : ℝ))⁻¹=1+(1/(p : ℝ))/(1 - 1/(p : ℝ)) := by
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have hsub : 1 - 1/(p : ℝ)=((p : ℝ) - 1)/(p : ℝ) := by field_simp [hp_pos.ne']
        rw [hsub]
        field_simp [hp_pos.ne',hp1]
        ring
      have hstep : (1/(p : ℝ))/(1 - 1/(p : ℝ))≤ 2/(p : ℝ) := by
        rw [div_le_div_iff₀ h1m_pos hp_pos]
        have : (1/(p : ℝ))*(p : ℝ)=1 := one_div_mul_cancel hp_pos.ne'
        linarith
      have hexp := add_one_le_exp (2/(p : ℝ))
      linarith
    have hlow : exp (-2/(p : ℝ))≤ 1 - 1/(p : ℝ) := by
      rw [show (-2 : ℝ)/(p : ℝ)=-(2/(p : ℝ)) by ring,exp_neg]
      have h := inv_anti₀ (inv_pos.mpr h1m_pos) hinv
      rwa [inv_inv] at h
    calc exp (-12/(p : ℝ))
        = (exp (-2/(p : ℝ)))^6 := by
          rw [← exp_nat_mul]; congr 1; ring
      _ ≤ (1 - 1/(p : ℝ))^6 := pow_le_pow_left₀ (exp_pos _).le hlow 6
  · exact pow_le_one₀ h1m_pos.le h1m_le1

structure HildebrandData (a : Fin 7 → ℕ) (m : Fin 7 → ℕ) where
  P : ℕ
  n0 : ℕ
  F7 : Form7
  hP_eq : P=(Nat.factorial 7*∏ h : Fin 7,(a h)^2)*∏ h : Fin 7,m h
  hP_pos : 0< P
  hn0_lt : n0< P
  hKa_dvd : (Nat.factorial 7*∏ h : Fin 7,(a h)^2) ∣ n0
  hform : ∀ i t,a i*m i*(F7.s i*t+F7.c i)=n0+a i+t*P
  homega_Ka : ∀ p : ℕ,p.Prime → p ∣ (Nat.factorial 7*∏ h : Fin 7,(a h)^2) → omegaP F7 p=0
  homega_m : ∀ p : ℕ,p.Prime → p ∣ (∏ h : Fin 7,m h) → omegaP F7 p=1
  homega_good : ∀ p : ℕ,p.Prime → ¬ p ∣ (Nat.factorial 7*∏ h : Fin 7,(a h)^2) →
    ¬ p ∣ (∏ h : Fin 7,m h) → omegaP F7 p=7
  hMsc_le : Msc F7≤ 22*P
  hP0_le : P0 F7≤ 100*P^2
  hBmin_le : Bmin F7≤ 6000+100*P^2

set_option maxHeartbeats 900000 in
lemma build_hildebrand_data
    {a m : Fin 7 → ℕ}
    (hmono : StrictMono a) (ha_pos : ∀ i,0< a i)
    (hkey : ∀ i j : Fin 7,i< j → a j - a i=(a i).gcd (a j))
    (hm_pos : ∀ i,0< m i)
    (hm_gt : ∀ i,∀ p ∈ (m i).primeFactors,max (a (Fin.last 6)) 10000< p)
    (hm_cop : ∀ i j : Fin 7,i ≠ j → Nat.Coprime (m i) (m j)) :
    Nonempty (HildebrandData a m) := by
  let Ka : ℕ := Nat.factorial 7*∏ h : Fin 7,(a h)^2
  let Mprod : ℕ := ∏ h : Fin 7,m h
  let z : ℕ := max (a (Fin.last 6)) 10000
  have ha_le : ∀ i : Fin 7,a i≤ a (Fin.last 6) := fun i => hmono.monotone (Fin.le_last i)
  have hKa_pos : 0< Ka := by
    dsimp only [Ka]
    exact Nat.mul_pos (Nat.factorial_pos 7) (prod_pos fun h _ => pow_pos (ha_pos h) 2)
  have hMprod_pos : 0< Mprod := prod_pos fun h _ => hm_pos h
  have ha2_dvd_Ka : ∀ i : Fin 7,(a i)^2 ∣ Ka := fun i =>
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun h : Fin 7 => (a h)^2) (mem_univ i)) _
  have ha_dvd_Ka : ∀ i : Fin 7,a i ∣ Ka := fun i =>
    (dvd_pow_self (a i) (by norm_num : 2 ≠ 0)).trans (ha2_dvd_Ka i)
  have hfac7_dvd_Ka : Nat.factorial 7 ∣ Ka := dvd_mul_right _ _
  have hKa_prime_le : ∀ p : ℕ,p.Prime → p ∣ Ka → p≤ z := by
    intro p hp hdp
    dsimp only [Ka] at hdp
    rcases hp.dvd_mul.mp hdp with h7 | hprod
    · have hle7 : p≤ 7 := (hp.dvd_factorial).mp h7
      dsimp only [z]; omega
    · rw [hp.prime.dvd_finsetProd_iff] at hprod
      obtain ⟨i,_,hi⟩ := hprod
      have hpa : p ∣ a i := hp.dvd_of_dvd_pow hi
      have hle : p≤ a i := Nat.le_of_dvd (ha_pos i) hpa
      have htop := ha_le i
      dsimp only [z]; omega
  have hKa_cop_m : ∀ i : Fin 7,Nat.Coprime Ka (m i) := by
    intro i
    apply Nat.coprime_of_dvd
    intro p hp hpKa hpm
    have hle := hKa_prime_le p hp hpKa
    have hgt := hm_gt i p (Nat.mem_primeFactors.mpr ⟨hp,hpm,(hm_pos i).ne'⟩)
    omega
  have ha_cop_m : ∀ i j : Fin 7,Nat.Coprime (a i) (m j) := fun i j =>
    (hKa_cop_m j).of_dvd_left (ha_dvd_Ka i)
  let mods : Option (Fin 7) → ℕ := fun u => match u with | none => Ka | some i => m i
  let ress : Option (Fin 7) → ℕ := fun u => match u with
    | none => 0
    | some i => (m i - a i % m i) % m i
  have hmods_pos : ∀ u : Option (Fin 7),0< mods u := by
    intro u; cases u with | none => exact hKa_pos | some i => exact hm_pos i
  have hmods_cop : Set.Pairwise ((Finset.univ : Finset (Option (Fin 7))) : Set (Option (Fin 7)))
      (Function.onFun Nat.Coprime mods) := by
    intro u _ v _ huv
    dsimp only [Function.onFun,mods]
    cases u with
    | none =>
      cases v with
      | none => exact (huv rfl).elim
      | some j => exact hKa_cop_m j
    | some i =>
      cases v with
      | none => exact (hKa_cop_m i).symm
      | some j => exact hm_cop i j (fun h => huv (congrArg some h))
  let hcrt := Nat.chineseRemainderOfFinset ress mods Finset.univ
    (fun u _ => (hmods_pos u).ne') hmods_cop
  let P : ℕ := Ka*Mprod
  have hP_pos : 0< P := Nat.mul_pos hKa_pos hMprod_pos
  have hprod_mods : ∏ u : Option (Fin 7),mods u=P := by
    rw [Fintype.prod_option]
  let n0 : ℕ := hcrt.val % P
  have hn0_lt : n0< P := Nat.mod_lt _ hP_pos
  have hn0_mod : ∀ u : Option (Fin 7),n0 ≡ ress u [MOD mods u] := by
    intro u
    have hdvd : mods u ∣ P := by
      rw [← hprod_mods]
      exact Finset.dvd_prod_of_mem mods (mem_univ u)
    have h1 : n0 ≡ hcrt.val [MOD mods u] :=
      (Nat.mod_modEq hcrt.val P).of_dvd hdvd
    exact h1.trans (hcrt.property u (mem_univ u))
  have hKa_dvd_n0 : Ka ∣ n0 := Nat.modEq_zero_iff_dvd.mp (hn0_mod none)
  have hm_dvd_n0a : ∀ i : Fin 7,m i ∣ n0+a i := by
    intro i
    have h1 := (hn0_mod (some i)).add_right (a i)
    have h2 : ress (some i)+a i ≡ 0 [MOD m i] := by
      dsimp only [ress,mods]
      rw [Nat.modEq_zero_iff_dvd]
      have hlt : a i % m i< m i := Nat.mod_lt _ (hm_pos i)
      have hmod1 : (m i - a i % m i) % m i+a i ≡ (m i - a i % m i)+a i % m i [MOD m i] :=
        (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _).symm
      have hsum : (m i - a i % m i)+a i % m i=m i := Nat.sub_add_cancel hlt.le
      rw [hsum] at hmod1
      exact Nat.modEq_zero_iff_dvd.mp (hmod1.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans h2)
  have ham_dvd_n0a : ∀ i : Fin 7,a i*m i ∣ n0+a i := by
    intro i
    have ha_n0a : a i ∣ n0+a i := dvd_add ((ha_dvd_Ka i).trans hKa_dvd_n0) dvd_rfl
    exact (ha_cop_m i i).mul_dvd_of_dvd_of_dvd ha_n0a (hm_dvd_n0a i)
  have ham_dvd_P : ∀ i : Fin 7,a i*m i ∣ P := fun i =>
    mul_dvd_mul (ha_dvd_Ka i) (Finset.dvd_prod_of_mem m (mem_univ i))
  let s : Fin 7 → ℕ := fun i => P/(a i*m i)
  let c : Fin 7 → ℕ := fun i => (n0+a i)/(a i*m i)
  have hs_mul : ∀ i : Fin 7,a i*m i*s i=P := fun i => Nat.mul_div_cancel' (ham_dvd_P i)
  have hc_mul : ∀ i : Fin 7,a i*m i*c i=n0+a i := fun i => Nat.mul_div_cancel' (ham_dvd_n0a i)
  have hs_pos : ∀ i : Fin 7,0< s i := fun i =>
    Nat.div_pos (Nat.le_of_dvd hP_pos (ham_dvd_P i)) (Nat.mul_pos (ha_pos i) (hm_pos i))
  have hform : ∀ i t,a i*m i*(s i*t+c i)=n0+a i+t*P := by
    intro i t
    calc a i*m i*(s i*t+c i)
        = (a i*m i*s i)*t+a i*m i*c i := by ring
      _ = P*t+(n0+a i) := by rw [hs_mul i,hc_mul i]
      _ = n0+a i+t*P := by ring
  have hcross_eq : ∀ i j : Fin 7,i< j →
      (a i*m i*(a j*m j))*(s i*c j - s j*c i)=P*(a j - a i) ∧
      s j*c i< s i*c j := by
    intro i j hij
    have hai_lt : a i< a j := hmono hij
    have hprod_eq : (a i*m i*(a j*m j))*(s i*c j) =
        (a i*m i*(a j*m j))*(s j*c i)+P*(a j - a i) := by
      have h1 : (a i*m i*(a j*m j))*(s i*c j)=(a i*m i*s i)*(a j*m j*c j) := by ring
      have h2 : (a i*m i*(a j*m j))*(s j*c i)=(a j*m j*s j)*(a i*m i*c i) := by ring
      rw [h1,h2,hs_mul i,hs_mul j,hc_mul i,hc_mul j]
      have hsub : a i+(a j - a i)=a j := Nat.add_sub_cancel' hai_lt.le
      nlinarith
    have hpos_rhs : 0< P*(a j - a i) := Nat.mul_pos hP_pos (Nat.sub_pos_of_lt hai_lt)
    have hlt_sc : s j*c i< s i*c j := by
      by_contra! hle
      have : (a i*m i*(a j*m j))*(s i*c j)≤ (a i*m i*(a j*m j))*(s j*c i) :=
        Nat.mul_le_mul_left _ hle
      omega
    refine ⟨?_,hlt_sc⟩
    have hmul_sub : (a i*m i*(a j*m j))*(s i*c j - s j*c i) +
        (a i*m i*(a j*m j))*(s j*c i) =
        (a i*m i*(a j*m j))*(s i*c j) := by
      rw [← Nat.mul_add,Nat.sub_add_cancel hlt_sc.le]
    omega
  have hdistinct : ∀ i j : Fin 7,i ≠ j → s i*c j ≠ s j*c i := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hcross_eq i j hlt).2.ne'
    · exact (hcross_eq j i hgt).2.ne
  have hp_Ka_dvd_s : ∀ p : ℕ,p.Prime → p ∣ Ka → ∀ i : Fin 7,p ∣ s i := by
    intro p hp hpKa i
    have h1 : Ka/a i ∣ s i := by
      have hP_fact : P=(a i*m i)*((Ka/a i)*∏ h ∈ Finset.univ.erase i,m h) := by
        dsimp only [P,Mprod]
        rw [← Finset.mul_prod_erase Finset.univ m (mem_univ i)]
        have hka := Nat.mul_div_cancel' (ha_dvd_Ka i)
        calc Ka*(m i*∏ h ∈ Finset.univ.erase i,m h)
            = (a i*(Ka/a i))*(m i*∏ h ∈ Finset.univ.erase i,m h) := by rw [hka]
          _ = (a i*m i)*((Ka/a i)*∏ h ∈ Finset.univ.erase i,m h) := by ring
      have hs_eq : s i=(Ka/a i)*∏ h ∈ Finset.univ.erase i,m h := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (ha_pos i) (hm_pos i))
        rw [hs_mul i,hP_fact]
      rw [hs_eq]; exact dvd_mul_right _ _
    have hp_dvd_quot : p ∣ Ka/a i := by
      by_cases hpa : p ∣ a i
      · have ha_dvd_quot : a i ∣ Ka/a i := by
          obtain ⟨k,hk⟩ := ha2_dvd_Ka i
          have hq : Ka/a i=a i*k := by
            apply Nat.eq_of_mul_eq_mul_left (ha_pos i)
            rw [Nat.mul_div_cancel' (ha_dvd_Ka i),hk]; ring
          exact ⟨k,hq⟩
        exact hpa.trans ha_dvd_quot
      · have hprod : p ∣ a i*(Ka/a i) := by rwa [Nat.mul_div_cancel' (ha_dvd_Ka i)]
        exact (hp.dvd_mul.mp hprod).resolve_left hpa
    exact hp_dvd_quot.trans h1
  have hp_Ka_ndvd_c : ∀ p : ℕ,p.Prime → p ∣ Ka → ∀ i : Fin 7,¬ p ∣ c i := by
    intro p hp hpKa i hpc
    have hq_dvd : Ka/a i ∣ n0/a i := by
      have hai_n0 : a i ∣ n0 := (ha_dvd_Ka i).trans hKa_dvd_n0
      rcases hKa_dvd_n0 with ⟨k,hk⟩
      have : n0/a i=(Ka/a i)*k := by
        apply Nat.eq_of_mul_eq_mul_left (ha_pos i)
        rw [Nat.mul_div_cancel' hai_n0,← Nat.mul_assoc,
          Nat.mul_div_cancel' (ha_dvd_Ka i),hk]
      exact ⟨k,this⟩
    have hp_dvd_quot : p ∣ Ka/a i := by
      by_cases hpa : p ∣ a i
      · obtain ⟨k,hk⟩ := ha2_dvd_Ka i
        have hq : Ka/a i=a i*k := by
          apply Nat.eq_of_mul_eq_mul_left (ha_pos i)
          rw [Nat.mul_div_cancel' (ha_dvd_Ka i),hk]; ring
        exact hpa.trans ⟨k,hq⟩
      · have hprod : p ∣ a i*(Ka/a i) := by rwa [Nat.mul_div_cancel' (ha_dvd_Ka i)]
        exact (hp.dvd_mul.mp hprod).resolve_left hpa
    have hp_n0q : p ∣ n0/a i := hp_dvd_quot.trans hq_dvd
    have heq_mc : m i*c i=n0/a i+1 := by
      apply Nat.eq_of_mul_eq_mul_left (ha_pos i)
      calc a i*(m i*c i)=a i*m i*c i := by ring
        _ = n0+a i := hc_mul i
        _ = a i*(n0/a i)+a i := by rw [Nat.mul_div_cancel' ((ha_dvd_Ka i).trans hKa_dvd_n0)]
        _ = a i*(n0/a i+1) := by ring
    have hp_rhs : p ∣ n0/a i+1 := heq_mc ▸ dvd_mul_of_dvd_right hpc (m i)
    exact hp.not_dvd_one ((Nat.dvd_add_right hp_n0q).mp hp_rhs)
  have hp_m_unique : ∀ p : ℕ,p.Prime → p ∣ Mprod →
      ∃ k : Fin 7,p ∣ m k ∧ (¬ p ∣ s k) ∧ (∀ i : Fin 7,i ≠ k → p ∣ s i ∧ ¬ p ∣ c i) := by
    intro p hp hpm
    rw [hp.prime.dvd_finsetProd_iff] at hpm
    obtain ⟨k,_,hpk⟩ := hpm
    have hp_gt_z : z< p := hm_gt k p (Nat.mem_primeFactors.mpr ⟨hp,hpk,(hm_pos k).ne'⟩)
    have hp_ndvd_Ka : ¬ p ∣ Ka := fun hd => (hKa_prime_le p hp hd).not_gt hp_gt_z
    have hp_ndvd_other : ∀ h : Fin 7,h ≠ k → ¬ p ∣ m h := fun h hne hph =>
      hp.not_dvd_one ((hm_cop h k hne).gcd_eq_one ▸ Nat.dvd_gcd hph hpk)
    have hs_eq : ∀ i : Fin 7,s i=(Ka/a i)*∏ h ∈ Finset.univ.erase i,m h := by
      intro i
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (ha_pos i) (hm_pos i))
      rw [hs_mul i]
      dsimp only [P,Mprod]
      rw [← Finset.mul_prod_erase Finset.univ m (mem_univ i)]
      have hka := Nat.mul_div_cancel' (ha_dvd_Ka i)
      calc Ka*(m i*∏ h ∈ Finset.univ.erase i,m h)
          = (a i*(Ka/a i))*(m i*∏ h ∈ Finset.univ.erase i,m h) := by rw [hka]
        _ = a i*m i*((Ka/a i)*∏ h ∈ Finset.univ.erase i,m h) := by ring
    refine ⟨k,hpk,?_,?_⟩
    · rw [hs_eq k]
      intro hdiv
      rcases hp.dvd_mul.mp hdiv with h1 | h2
      · exact hp_ndvd_Ka (h1.trans (Nat.div_dvd_of_dvd (ha_dvd_Ka k)))
      · rw [hp.prime.dvd_finsetProd_iff] at h2
        obtain ⟨h,hh,hph⟩ := h2
        exact hp_ndvd_other h (mem_erase.mp hh).1 hph
    · intro i hik
      constructor
      · rw [hs_eq i]
        exact dvd_mul_of_dvd_right (hpk.trans (Finset.dvd_prod_of_mem m (mem_erase.mpr ⟨hik.symm,mem_univ k⟩))) _
      · intro hpc
        have hpi : p ∣ n0+a i := hc_mul i ▸ dvd_mul_of_dvd_right hpc (a i*m i)
        have hpk' : p ∣ n0+a k := hpk.trans (hm_dvd_n0a k)
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · have hdiff : p ∣ a k - a i := by
            have hadd : (n0+a i)+(a k - a i)=n0+a k := by
              have := hmono hlt; omega
            exact (Nat.dvd_add_right hpi).mp (hadd.symm ▸ hpk')
          have hpos_d : 0< a k - a i := Nat.sub_pos_of_lt (hmono hlt)
          have hle_z : a k - a i≤ z := by have := ha_le k; dsimp only [z]; omega
          exact (Nat.le_of_dvd hpos_d hdiff).not_gt (lt_of_le_of_lt hle_z hp_gt_z)
        · have hdiff : p ∣ a i - a k := by
            have hadd : (n0+a k)+(a i - a k)=n0+a i := by
              have := hmono hgt; omega
            exact (Nat.dvd_add_right hpk').mp (hadd.symm ▸ hpi)
          have hpos_d : 0< a i - a k := Nat.sub_pos_of_lt (hmono hgt)
          have hle_z : a i - a k≤ z := by have := ha_le i; dsimp only [z]; omega
          exact (Nat.le_of_dvd hpos_d hdiff).not_gt (lt_of_le_of_lt hle_z hp_gt_z)
  have hadm : ∀ p : ℕ,p.Prime → ∃ t : ℕ,∀ i : Fin 7,¬ p ∣ s i*t+c i := by
    intro p hp
    by_cases hpKa : p ∣ Ka
    · refine ⟨0,fun i hd => ?_⟩
      simp only [mul_zero,zero_add] at hd
      exact hp_Ka_ndvd_c p hp hpKa i hd
    · by_cases hpm : p ∣ Mprod
      · obtain ⟨k,_,hndvd_sk,hothers⟩ := hp_m_unique p hp hpm
        have hgt1 : 1< p := hp.one_lt
        obtain ⟨a0,⟨ha0,_⟩,huniq⟩ := exists_unique_root_mod_prime (c := c k) hp hndvd_sk
        let t := if a0=0 then 1 else 0
        have ht_lt : t< p := by dsimp only [t]; split_ifs <;> omega
        have ht_ne : t ≠ a0 := by dsimp only [t]; split_ifs <;> omega
        refine ⟨t,fun i hd => ?_⟩
        by_cases hik : i=k
        · subst hik
          exact ht_ne (huniq t ⟨ht_lt,hd⟩)
        · obtain ⟨hpsi,hnd_ci⟩ := hothers i hik
          exact hnd_ci ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpsi t)).mp hd)
      · have hp_gt7 : 7< p := by
          by_contra! hle7
          exact hpKa (((hp.dvd_factorial).mpr hle7).trans hfac7_dvd_Ka)
        have hndvd_s : ∀ i : Fin 7,¬ p ∣ s i := fun i hps => by
          have hpP : p ∣ P := hs_mul i ▸ dvd_mul_of_dvd_right hps (a i*m i)
          rcases hp.dvd_mul.mp hpP with h1 | h2
          · exact hpKa h1
          · exact hpm h2
        let bad := (Finset.univ : Finset (Fin 7)).biUnion
          (fun i => (Finset.range p).filter (fun t => p ∣ s i*t+c i))
        have hcard_bad : bad.card≤ 7 := by
          calc bad.card
              ≤ ∑ i : Fin 7,((Finset.range p).filter (fun t => p ∣ s i*t+c i)).card :=
                card_biUnion_le
            _ ≤ ∑ _i : Fin 7,1 := by
                apply sum_le_sum; intro i _
                obtain ⟨a0,⟨ha0,hda0⟩,huniq⟩ := exists_unique_root_mod_prime (c := c i) hp (hndvd_s i)
                have hsing : (Finset.range p).filter (fun t => p ∣ s i*t+c i)={a0} := by
                  ext t; simp only [mem_filter,mem_range,mem_singleton]
                  exact ⟨fun h => huniq t h,fun h => h ▸ ⟨ha0,hda0⟩⟩
                simp [hsing]
            _ = 7 := by simp
        have hne_univ : (Finset.range p \ bad).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : Finset.range p ⊆ bad := sdiff_eq_empty_iff_subset.mp hemp
          have hle := card_le_card hsub
          rw [card_range] at hle
          omega
        obtain ⟨t,ht⟩ := hne_univ
        obtain ⟨ht_rng,ht_nbad⟩ := Finset.mem_sdiff.mp ht
        refine ⟨t,fun i hd => ht_nbad ?_⟩
        exact mem_biUnion.mpr ⟨i,mem_univ i,mem_filter.mpr ⟨ht_rng,hd⟩⟩
  let F7 : Form7 := ⟨s,c,hs_pos,hdistinct,hadm⟩
  refine ⟨⟨P,n0,F7,rfl,hP_pos,hn0_lt,hKa_dvd_n0,hform,?_,?_,?_,?_,?_,?_⟩⟩
  ·
    intro p hp hpKa
    unfold omegaP
    rw [card_eq_zero,filter_eq_empty_iff]
    intro t _ hd
    obtain ⟨i,hdi⟩ := (prime_dvd_F_iff F7 hp).mp hd
    exact hp_Ka_ndvd_c p hp hpKa i ((Nat.dvd_add_right (dvd_mul_of_dvd_left (hp_Ka_dvd_s p hp hpKa i) t)).mp hdi)
  ·
    intro p hp hpm
    obtain ⟨k,_,hndvd_sk,hothers⟩ := hp_m_unique p hp hpm
    obtain ⟨a0,⟨ha0,hda0⟩,huniq⟩ := exists_unique_root_mod_prime (c := c k) hp hndvd_sk
    unfold omegaP
    have hsing : (Finset.range p).filter (fun t => p ∣ F F7 t)={a0} := by
      ext t
      simp only [mem_filter,mem_range,mem_singleton]
      constructor
      · rintro ⟨ht,hd⟩
        obtain ⟨i,hdi⟩ := (prime_dvd_F_iff F7 hp).mp hd
        by_cases hik : i=k
        · subst hik; exact huniq t ⟨ht,hdi⟩
        · obtain ⟨hpsi,hnd_ci⟩ := hothers i hik
          exact (hnd_ci ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpsi t)).mp hdi)).elim
      · rintro rfl
        exact ⟨ha0,(prime_dvd_F_iff F7 hp).mpr ⟨k,hda0⟩⟩
    simp [hsing]
  ·
    intro p hp hpKa hpm
    have hndvd_s : ∀ i : Fin 7,¬ p ∣ s i := fun i hps => by
      have hpP : p ∣ P := hs_mul i ▸ dvd_mul_of_dvd_right hps (a i*m i)
      rcases hp.dvd_mul.mp hpP with h1 | h2
      · exact hpKa h1
      · exact hpm h2
    unfold omegaP
    have heq : (Finset.range p).filter (fun t => p ∣ F F7 t) =
        (Finset.univ : Finset (Fin 7)).biUnion
          (fun i => (Finset.range p).filter (fun t => p ∣ s i*t+c i)) := by
      ext t
      simp only [mem_filter,mem_biUnion,mem_univ,true_and]
      constructor
      · rintro ⟨ht,hd⟩
        obtain ⟨i,hdi⟩ := (prime_dvd_F_iff F7 hp).mp hd
        exact ⟨i,ht,hdi⟩
      · rintro ⟨i,ht,hdi⟩
        exact ⟨ht,(prime_dvd_F_iff F7 hp).mpr ⟨i,hdi⟩⟩
    rw [heq,card_biUnion]
    · have h1 : ∀ i : Fin 7,((Finset.range p).filter (fun t => p ∣ s i*t+c i)).card=1 := by
        intro i
        obtain ⟨a0,⟨ha0,hda0⟩,huniq⟩ := exists_unique_root_mod_prime (c := c i) hp (hndvd_s i)
        have hsing : (Finset.range p).filter (fun t => p ∣ s i*t+c i)={a0} := by
          ext t; simp only [mem_filter,mem_range,mem_singleton]
          exact ⟨fun h => huniq t h,fun h => h ▸ ⟨ha0,hda0⟩⟩
        simp [hsing]
      rw [sum_congr rfl fun i _ => h1 i]; simp
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro t hti htj
      rw [mem_filter] at hti htj
      have hcr := cross_dvd_of_common_dvd F7 hti.2 htj.2
      have hbad : ∀ u v : Fin 7,u< v → p ∣ s u*c v - s v*c u → False := by
        intro u v huv hpd
        have hcross := (hcross_eq u v huv).1
        have hp_rhs : p ∣ P*(a v - a u) := hcross ▸ dvd_mul_of_dvd_right hpd _
        have hdiff_dvd_Ka : a v - a u ∣ Ka := by
          have hg := hkey u v huv
          have h1 : a v - a u ∣ a u := hg ▸ Nat.gcd_dvd_left (a u) (a v)
          exact h1.trans (ha_dvd_Ka u)
        rcases hp.dvd_mul.mp hp_rhs with hpP | hpdiff
        · rcases hp.dvd_mul.mp hpP with h1 | h2
          · exact hpKa h1
          · exact hpm h2
        · exact hpKa (hpdiff.trans hdiff_dvd_Ka)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hbad i j hlt (hcr.2 (hcross_eq i j hlt).2)
      · exact hbad j i hgt (hcr.1 (hcross_eq j i hgt).2)
  ·
    have ha_le_P : ∀ i : Fin 7,a i≤ P := fun i =>
      (Nat.le_of_dvd hKa_pos (ha_dvd_Ka i)).trans (Nat.le_mul_of_pos_right Ka hMprod_pos)
    have hs_le : ∀ i : Fin 7,s i≤ P := fun i => Nat.div_le_self P _
    have hc_le : ∀ i : Fin 7,c i≤ 2*P := fun i =>
      (Nat.div_le_self (n0+a i) _).trans (by have := ha_le_P i; omega)
    have hsum : ∑ i : Fin 7,(s i+c i)≤ 21*P := by
      calc ∑ i : Fin 7,(s i+c i)≤ ∑ _i : Fin 7,(3*P) :=
            sum_le_sum fun i _ => by have := hs_le i; have := hc_le i; omega
        _ = 21*P := by simp; ring
    unfold Msc
    dsimp only [F7]
    exact max_le (by omega) (by omega)
  ·
    have ha_le_P : ∀ i : Fin 7,a i≤ P := fun i =>
      (Nat.le_of_dvd hKa_pos (ha_dvd_Ka i)).trans (Nat.le_mul_of_pos_right Ka hMprod_pos)
    have hs_le : ∀ i : Fin 7,s i≤ P := fun i => Nat.div_le_self P _
    have hc_le : ∀ i : Fin 7,c i≤ 2*P := fun i =>
      (Nat.div_le_self (n0+a i) _).trans (by have := ha_le_P i; omega)
    have hP_ge60 : 60≤ P := by
      have h7 : 60≤ Nat.factorial 7 := by decide
      have hKa7 : Nat.factorial 7≤ Ka := Nat.le_of_dvd hKa_pos hfac7_dvd_Ka
      exact (h7.trans hKa7).trans (Nat.le_mul_of_pos_right Ka hMprod_pos)
    have hMsc_le : Msc F7≤ 22*P := by
      have hsum : ∑ i : Fin 7,(s i+c i)≤ 21*P := by
        calc ∑ i : Fin 7,(s i+c i)≤ ∑ _i : Fin 7,(3*P) :=
              sum_le_sum fun i _ => by have := hs_le i; have := hc_le i; omega
          _ = 21*P := by simp; ring
      unfold Msc; dsimp only [F7]; exact max_le (by omega) (by omega)
    have hdouble : ∑ i : Fin 7,∑ j : Fin 7,s i*c j≤ 98*P^2 := by
      calc ∑ i : Fin 7,∑ j : Fin 7,s i*c j
          ≤ ∑ _i : Fin 7,∑ _j : Fin 7,(2*P^2) := by
            apply sum_le_sum; intro i _
            apply sum_le_sum; intro j _
            have h1 := hs_le i; have h2 := hc_le j
            calc s i*c j≤ P*(2*P) := Nat.mul_le_mul h1 h2
              _ = 2*P^2 := by ring
        _ = 98*P^2 := by simp; ring
    unfold P0
    dsimp only [F7]
    exact max_le (by nlinarith) (max_le (by nlinarith) (by omega))
  ·
    have ha_le_P : ∀ i : Fin 7,a i≤ P := fun i =>
      (Nat.le_of_dvd hKa_pos (ha_dvd_Ka i)).trans (Nat.le_mul_of_pos_right Ka hMprod_pos)
    have hs_le : ∀ i : Fin 7,s i≤ P := fun i => Nat.div_le_self P _
    have hc_le : ∀ i : Fin 7,c i≤ 2*P := fun i =>
      (Nat.div_le_self (n0+a i) _).trans (by have := ha_le_P i; omega)
    have hP_ge60 : 60≤ P := by
      have h7 : 60≤ Nat.factorial 7 := by decide
      have hKa7 : Nat.factorial 7≤ Ka := Nat.le_of_dvd hKa_pos hfac7_dvd_Ka
      exact (h7.trans hKa7).trans (Nat.le_mul_of_pos_right Ka hMprod_pos)
    have hMsc_le : Msc F7≤ 22*P := by
      have hsum : ∑ i : Fin 7,(s i+c i)≤ 21*P := by
        calc ∑ i : Fin 7,(s i+c i)≤ ∑ _i : Fin 7,(3*P) :=
              sum_le_sum fun i _ => by have := hs_le i; have := hc_le i; omega
          _ = 21*P := by simp; ring
      unfold Msc; dsimp only [F7]; exact max_le (by omega) (by omega)
    have hP0_le : P0 F7≤ 98*P^2 := by
      have hdouble : ∑ i : Fin 7,∑ j : Fin 7,s i*c j≤ 98*P^2 := by
        calc ∑ i : Fin 7,∑ j : Fin 7,s i*c j
            ≤ ∑ _i : Fin 7,∑ _j : Fin 7,(2*P^2) := by
              apply sum_le_sum; intro i _
              apply sum_le_sum; intro j _
              have h1 := hs_le i; have h2 := hc_le j
              calc s i*c j≤ P*(2*P) := Nat.mul_le_mul h1 h2
                _ = 2*P^2 := by ring
          _ = 98*P^2 := by simp; ring
      unfold P0; dsimp only [F7]
      exact max_le (by nlinarith) (max_le (by nlinarith) hdouble)
    unfold Bmin
    exact max_le (by omega) (max_le (by nlinarith) (by nlinarith))

end

noncomputable section

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b,0≤ f b) :
    ∑ b ∈ s.biUnion t,f b≤ ∑ a ∈ s,∑ b ∈ t a,f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [biUnion_insert,sum_insert ha]
    have h1 : ∑ b ∈ t a ∪ s.biUnion t,f b ≤
        (∑ b ∈ t a,f b)+(∑ b ∈ s.biUnion t,f b) := by
      have hu := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0≤ ∑ b ∈ t a ∩ s.biUnion t,f b := sum_nonneg fun b _ => hf b
      linarith
    linarith

lemma log_one_add_div_one_sub_ge {t : ℝ} (ht0 : 0≤ t) (ht1 : t< 1) :
    2*t≤ log ((1+t)/(1 - t)) := by
  let f : ℝ → ℝ := fun u => log (1+u) - log (1 - u) - 2*u
  have hderiv : ∀ u ∈ Set.Icc 0 t,HasDerivAt f (2*u^2/(1 - u^2)) u := by
    intro u hu
    have hu0 : 0≤ u := hu.1
    have hu1 : u< 1 := lt_of_le_of_lt hu.2 ht1
    have h1p : (1+u) ≠ 0 := by linarith
    have h1m : (1 - u) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => log (1+x)) (1/(1+u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1p
    have hd2 : HasDerivAt (fun x : ℝ => log (1 - x)) (-1/(1 - u)) u := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      simpa [div_eq_mul_inv] using hsub.log h1m
    have hd3 : HasDerivAt (fun x : ℝ => 2*x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hcomb := (hd1.sub hd2).sub hd3
    have halg : 1/(1+u) - -1/(1 - u) - 2=2*u^2/(1 - u^2) := by
      have hsq : 1 - u^2=(1+u)*(1 - u) := by ring
      rw [hsq]
      field_simp [h1p,h1m]
      ring
    rwa [halg] at hcomb
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have huIcc := interior_subset hu
      rw [(hderiv u huIcc).deriv]
      have hu1 : u< 1 := lt_of_le_of_lt huIcc.2 ht1
      have hden : 0< 1 - u^2 := by nlinarith [huIcc.1,hu1]
      exact div_nonneg (by positivity) hden.le
  have h0 : f 0≤ f t := hmono ⟨le_rfl,ht0⟩ ⟨ht0,le_rfl⟩ ht0
  have hf0 : f 0=0 := by simp [f]
  have hft : f t=log ((1+t)/(1 - t)) - 2*t := by
    dsimp only [f]
    rw [log_div (by linarith) (by linarith)]
  linarith

lemma factorial_le_stirling_elem (k : ℕ) (hk : 1≤ k) :
    (k.factorial : ℝ)≤ 3*sqrt k*((k : ℝ)/exp 1)^k := by
  induction k,hk using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one,Nat.cast_one,sqrt_one,mul_one,pow_one]
    have he3 : exp 1< 3 := exp_one_lt_d9.trans (by norm_num)
    rw [mul_one_div,le_div_iff₀ (exp_pos 1)]
    linarith
  | succ m hm ih =>
    have hm_pos : (0 : ℝ)< m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ)< (m+1 : ℕ) := by positivity
    have hstep : exp 1≤ sqrt (((m+1 : ℕ) : ℝ)/(m : ℝ)) *
        (((m+1 : ℕ) : ℝ)/(m : ℝ))^m := by
      have ht0 : (0 : ℝ)≤ 1/(2*(m : ℝ)+1) := by positivity
      have ht1 : (1 : ℝ)/(2*(m : ℝ)+1)< 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have hlog := log_one_add_div_one_sub_ge ht0 ht1
      have hfrac : (1+1/(2*(m : ℝ)+1))/(1 - 1/(2*(m : ℝ)+1)) =
          ((m+1 : ℕ) : ℝ)/(m : ℝ) := by
        push_cast
        have hden : 2*(m : ℝ)+1 ≠ 0 := by linarith
        field_simp [hden,hm_pos.ne']
        ring
      rw [hfrac] at hlog
      have hlog_ge1 : (1 : ℝ)≤ ((m : ℝ)+1/2)*log (((m+1 : ℕ) : ℝ)/(m : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ)≤ (m : ℝ)+1/2 by linarith)
        have hcancel : ((m : ℝ)+1/2)*(2*(1/(2*(m : ℝ)+1)))=1 := by
          have hden : 2*(m : ℝ)+1 ≠ 0 := by linarith
          field_simp [hden]
        linarith
      have hr_pos : (0 : ℝ)< ((m+1 : ℕ) : ℝ)/(m : ℝ) := div_pos hm1_pos hm_pos
      have hexp := exp_le_exp.mpr hlog_ge1
      have hrhs : exp (((m : ℝ)+1/2)*log (((m+1 : ℕ) : ℝ)/(m : ℝ))) =
          sqrt (((m+1 : ℕ) : ℝ)/(m : ℝ))*(((m+1 : ℕ) : ℝ)/(m : ℝ))^m := by
        rw [add_mul,exp_add,mul_comm (m : ℝ),← rpow_def_of_pos hr_pos,
          rpow_natCast,mul_comm (1/2 : ℝ),← rpow_def_of_pos hr_pos,
          ← sqrt_eq_rpow,mul_comm]
      rwa [hrhs] at hexp
    have hfac : ((m+1).factorial : ℝ)=((m+1 : ℕ) : ℝ)*(m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac]
    have hsqrt_mul : sqrt (m : ℝ)*sqrt (((m+1 : ℕ) : ℝ)/(m : ℝ)) =
        sqrt ((m+1 : ℕ) : ℝ) := by
      rw [← sqrt_mul hm_pos.le,mul_div_cancel₀ _ hm_pos.ne']
    have hpow_mul : ((m : ℝ)/exp 1)^m*(((m+1 : ℕ) : ℝ)/(m : ℝ))^m =
        (((m+1 : ℕ) : ℝ)/exp 1)^m := by
      rw [← mul_pow]
      congr 1
      field_simp [hm_pos.ne',(exp_pos 1).ne']
    calc ((m+1 : ℕ) : ℝ)*(m.factorial : ℝ)
        ≤ ((m+1 : ℕ) : ℝ)*(3*sqrt m*((m : ℝ)/exp 1)^m) :=
          mul_le_mul_of_nonneg_left ih hm1_pos.le
      _ = 3*(((m+1 : ℕ) : ℝ)/exp 1)*sqrt m*((m : ℝ)/exp 1)^m*exp 1 := by
          field_simp [(exp_pos 1).ne']
      _ ≤ 3*(((m+1 : ℕ) : ℝ)/exp 1)*sqrt m*((m : ℝ)/exp 1)^m *
            (sqrt (((m+1 : ℕ) : ℝ)/(m : ℝ))*(((m+1 : ℕ) : ℝ)/(m : ℝ))^m) := by
          apply mul_le_mul_of_nonneg_left hstep
          positivity
      _ = 3*(sqrt m*sqrt (((m+1 : ℕ) : ℝ)/(m : ℝ))) *
            ((((m : ℝ)/exp 1)^m*(((m+1 : ℕ) : ℝ)/(m : ℝ))^m) *
              (((m+1 : ℕ) : ℝ)/exp 1)) := by ring
      _ = 3*sqrt ((m+1 : ℕ) : ℝ)*(((m+1 : ℕ) : ℝ)/exp 1)^(m+1) := by
          rw [hsqrt_mul,hpow_mul,pow_succ]

lemma pow_div_factorial_ge_near_L {L : ℝ} {k : ℕ} (hk1 : 1≤ k)
    (hkL : (k : ℝ)≤ L) (hclose : L - (k : ℝ)≤ sqrt L) :
    exp L/(9*sqrt L)≤ L^k/(k.factorial : ℝ) := by
  have hk_pos : (0 : ℝ)< k := by exact_mod_cast hk1
  have hL_pos : 0< L := lt_of_lt_of_le hk_pos hkL
  have hsqrtL_pos : 0< sqrt L := sqrt_pos.mpr hL_pos
  have hlog_step : log ((k : ℝ)/L)≤ (k : ℝ)/L - 1 :=
    log_le_sub_one_of_pos (div_pos hk_pos hL_pos)
  have hlog_neg : (L - (k : ℝ))/L≤ log (L/(k : ℝ)) := by
    have h1 : log (L/(k : ℝ))=-log ((k : ℝ)/L) := by
      rw [log_div hL_pos.ne' hk_pos.ne',log_div hk_pos.ne' hL_pos.ne']; ring
    have h2 : (L - (k : ℝ))/L=-( (k : ℝ)/L - 1 ) := by field_simp [hL_pos.ne']; ring
    linarith
  have htsq : (L - (k : ℝ))^2≤ L := by
    have h1 : (L - (k : ℝ))^2≤ (sqrt L)^2 :=
      pow_le_pow_left₀ (by linarith) hclose 2
    rwa [Real.sq_sqrt hL_pos.le] at h1
  have hexp_arg : L - 1≤ (k : ℝ)+(k : ℝ)*log (L/(k : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_neg hk_pos.le
    have h2 : (k : ℝ)+(k : ℝ)*((L - (k : ℝ))/L)=L - (L - (k : ℝ))^2/L := by
      field_simp [hL_pos.ne']; ring
    have h3 : (L - (k : ℝ))^2/L≤ 1 := (div_le_one hL_pos).mpr htsq
    linarith
  have hexp_ge : exp (L - 1)≤ (exp 1*(L/(k : ℝ)))^k := by
    have h1 := exp_le_exp.mpr hexp_arg
    have h2 : exp ((k : ℝ)+(k : ℝ)*log (L/(k : ℝ))) =
        (exp 1*(L/(k : ℝ)))^k := by
      rw [exp_add,mul_pow,← exp_nat_mul,mul_one,
        mul_comm (k : ℝ),← rpow_def_of_pos (div_pos hL_pos hk_pos),rpow_natCast]
    rwa [h2] at h1
  have hstirl : (k.factorial : ℝ)≤ 3*sqrt L*((k : ℝ)/exp 1)^k := by
    have h1 := factorial_le_stirling_elem k hk1
    have hsq : sqrt (k : ℝ)≤ sqrt L := sqrt_le_sqrt hkL
    nlinarith [pow_nonneg (div_nonneg hk_pos.le (exp_pos 1).le) k]
  have hfac_pos : (0 : ℝ)< k.factorial := by positivity
  have he3 : exp 1≤ 3 := (exp_one_lt_d9.trans (by norm_num)).le
  have hdiv_ge : exp L/(9*sqrt L)≤ exp (L - 1)/(3*sqrt L) := by
    rw [exp_sub,div_div]
    apply div_le_div_of_nonneg_left (exp_pos L).le (by positivity)
    nlinarith [hsqrtL_pos]
  refine hdiv_ge.trans ?_
  rw [div_le_div_iff₀ (by positivity) hfac_pos]
  calc exp (L - 1)*(k.factorial : ℝ)
      ≤ (exp 1*(L/(k : ℝ)))^k*(3*sqrt L*((k : ℝ)/exp 1)^k) :=
        mul_le_mul hexp_ge hstirl hfac_pos.le (by positivity)
    _ = 3*sqrt L*((exp 1*(L/(k : ℝ)))*((k : ℝ)/exp 1))^k := by
        rw [mul_pow]; ring
    _ = L^k*(3*sqrt L) := by
        have hsimp : exp 1*(L/(k : ℝ))*((k : ℝ)/exp 1)=L := by
          field_simp [(exp_pos 1).ne',hk_pos.ne']
        rw [hsimp]; ring

def wSet (s : Finset ℕ) : ℝ := ∏ p ∈ s,(1 : ℝ)/(p : ℝ)

lemma wSet_nonneg (s : Finset ℕ) : 0≤ wSet s :=
  prod_nonneg fun _ _ => by positivity

def Sk (P : Finset ℕ) (k : ℕ) : ℝ := ∑ s ∈ P.powersetCard k,wSet s

lemma Sk_zero (P : Finset ℕ) : Sk P 0=1 := by
  simp [Sk,wSet]

lemma Sk_one (P : Finset ℕ) : Sk P 1=∑ p ∈ P,(1 : ℝ)/(p : ℝ) := by
  unfold Sk
  rw [powersetCard_one,sum_map]
  refine sum_congr rfl fun p _ => by simp [wSet]

lemma Sk_nonneg (P : Finset ℕ) (k : ℕ) : 0≤ Sk P k :=
  sum_nonneg fun s _ => wSet_nonneg s

lemma Sk_mul_L_eq (P : Finset ℕ) (k : ℕ) :
    (∑ p ∈ P,(1 : ℝ)/(p : ℝ))*Sk P k =
      ((k+1 : ℕ) : ℝ)*Sk P (k+1) +
      ∑ s ∈ P.powersetCard k,(∑ p ∈ s,(1 : ℝ)/(p : ℝ))*wSet s := by
  have hlhs_rew : (∑ p ∈ P,(1 : ℝ)/(p : ℝ))*Sk P k =
      ∑ s ∈ P.powersetCard k,∑ p ∈ P,(1 : ℝ)/(p : ℝ)*wSet s := by
    unfold Sk
    rw [sum_mul]
    simp_rw [Finset.mul_sum]
    rw [sum_comm]
  rw [hlhs_rew]
  unfold Sk
  have hsplit : ∀ s ∈ P.powersetCard k,
      ∑ p ∈ P,(1 : ℝ)/(p : ℝ)*wSet s =
        (∑ p ∈ P \ s,(1 : ℝ)/(p : ℝ)*wSet s) +
        (∑ p ∈ s,(1 : ℝ)/(p : ℝ))*wSet s := by
    intro s hs
    have hsP : s ⊆ P := (mem_powersetCard.mp hs).1
    rw [← sum_sdiff hsP,sum_mul,add_comm]
  calc ∑ s ∈ P.powersetCard k,∑ p ∈ P,(1 : ℝ)/(p : ℝ)*wSet s
      = ∑ s ∈ P.powersetCard k,((∑ p ∈ P \ s,(1 : ℝ)/(p : ℝ)*wSet s) +
          (∑ p ∈ s,(1 : ℝ)/(p : ℝ))*wSet s) := sum_congr rfl hsplit
    _ = (∑ s ∈ P.powersetCard k,∑ p ∈ P \ s,(1 : ℝ)/(p : ℝ)*wSet s) +
          ∑ s ∈ P.powersetCard k,(∑ p ∈ s,(1 : ℝ)/(p : ℝ))*wSet s := sum_add_distrib
    _ = ((k+1 : ℕ) : ℝ)*(∑ t ∈ P.powersetCard (k+1),wSet t) +
          ∑ s ∈ P.powersetCard k,(∑ p ∈ s,(1 : ℝ)/(p : ℝ))*wSet s := by
        congr 1
        rw [sum_sigma']
        have hcard_mul : ((k+1 : ℕ) : ℝ)*(∑ t ∈ P.powersetCard (k+1),wSet t) =
            ∑ t ∈ P.powersetCard (k+1),∑ _p ∈ t,wSet t := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun t ht => ?_
          rw [sum_const,nsmul_eq_mul,(mem_powersetCard.mp ht).2]
        rw [hcard_mul,sum_sigma']
        apply sum_bij (fun sp _ => ⟨insert sp.2 sp.1,sp.2⟩)
        · intro sp hsp
          rw [mem_sigma,mem_powersetCard,Finset.mem_sdiff] at hsp
          rw [mem_sigma,mem_powersetCard]
          refine ⟨⟨insert_subset hsp.2.1 hsp.1.1,?_⟩,mem_insert_self _ _⟩
          rw [card_insert_of_notMem hsp.2.2,hsp.1.2]
        · intro a ha b hb heq
          rw [mem_sigma,mem_powersetCard,Finset.mem_sdiff] at ha hb
          have h2 : a.2=b.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
          have h1 : insert a.2 a.1=insert b.2 b.1 := (Sigma.mk.inj_iff.mp heq).1
          have hs_eq : a.1=b.1 := by
            have := congrArg (fun t => t.erase a.2) h1
            rw [erase_insert ha.2.2,h2,erase_insert hb.2.2] at this
            exact this
          cases a; cases b; simp only at h2 hs_eq; subst h2; subst hs_eq; rfl
        · intro tp htp
          rw [mem_sigma,mem_powersetCard] at htp
          refine ⟨⟨tp.1.erase tp.2,tp.2⟩,?_,?_⟩
          · rw [mem_sigma,mem_powersetCard,Finset.mem_sdiff]
            refine ⟨⟨(erase_subset _ _).trans htp.1.1,?_⟩,
              htp.1.1 htp.2,notMem_erase _ _⟩
            rw [card_erase_of_mem htp.2,htp.1.2]; omega
          · exact Sigma.ext (insert_erase htp.2) (by simp)
        · intro sp hsp
          rw [mem_sigma,Finset.mem_sdiff] at hsp
          unfold wSet
          rw [prod_insert hsp.2.2]

lemma sum_powersetCard_weighted_le (P : Finset ℕ) (k : ℕ) {f : ℕ → ℝ}
    (hf : ∀ p ∈ P,0≤ f p) :
    ∑ s ∈ P.powersetCard (k+1),(∑ p ∈ s,f p)*wSet s ≤
      (∑ p ∈ P,f p*(1/(p : ℝ)))*Sk P k := by
  have hlhs : ∑ s ∈ P.powersetCard (k+1),(∑ p ∈ s,f p)*wSet s =
      ∑ u ∈ P.powersetCard k,∑ p ∈ P \ u,(f p*(1/(p : ℝ)))*wSet u := by
    have h1 : ∑ s ∈ P.powersetCard (k+1),(∑ p ∈ s,f p)*wSet s =
        ∑ s ∈ P.powersetCard (k+1),∑ p ∈ s,f p*wSet s :=
      sum_congr rfl fun s _ => sum_mul _ _ _
    rw [h1,sum_sigma',sum_sigma']
    apply sum_bij (fun sp _ => ⟨sp.1.erase sp.2,sp.2⟩)
    · intro sp hsp
      rw [mem_sigma,mem_powersetCard] at hsp
      rw [mem_sigma,mem_powersetCard,Finset.mem_sdiff]
      refine ⟨⟨(erase_subset _ _).trans hsp.1.1,?_⟩,hsp.1.1 hsp.2,notMem_erase _ _⟩
      rw [card_erase_of_mem hsp.2,hsp.1.2]; omega
    · intro a ha b hb heq
      rw [mem_sigma] at ha hb
      have h2 : a.2=b.2 := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      have h1' : a.1.erase a.2=b.1.erase b.2 := (Sigma.mk.inj_iff.mp heq).1
      have hs_eq : a.1=b.1 := by
        have := congrArg (insert a.2) h1'
        rw [insert_erase ha.2,h2,insert_erase hb.2] at this
        exact this
      cases a; cases b; simp only at h2 hs_eq; subst h2; subst hs_eq; rfl
    · intro up hup
      rw [mem_sigma,mem_powersetCard,Finset.mem_sdiff] at hup
      refine ⟨⟨insert up.2 up.1,up.2⟩,?_,?_⟩
      · rw [mem_sigma,mem_powersetCard]
        refine ⟨⟨insert_subset hup.2.1 hup.1.1,?_⟩,mem_insert_self _ _⟩
        rw [card_insert_of_notMem hup.2.2,hup.1.2]
      · exact Sigma.ext (erase_insert hup.2.2) (by simp)
    · intro sp hsp
      rw [mem_sigma] at hsp
      unfold wSet
      rw [← Finset.mul_prod_erase sp.1 _ hsp.2]
      ring
  rw [hlhs,Sk,Finset.mul_sum]
  apply sum_le_sum
  intro u _
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (wSet_nonneg u)
  exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun p hp _ =>
    mul_nonneg (hf p hp) (by positivity)

lemma Sk_le_pow_div_factorial (P : Finset ℕ) (k : ℕ) :
    Sk P k≤ (∑ p ∈ P,(1 : ℝ)/(p : ℝ))^k/(k.factorial : ℝ) := by
  let L := ∑ p ∈ P,(1 : ℝ)/(p : ℝ)
  have hL_nn : 0≤ L := sum_nonneg fun _ _ => by positivity
  induction k with
  | zero => simp [Sk_zero]
  | succ m ih =>
    have hmul := Sk_mul_L_eq P m
    have hrem_nn : 0≤ ∑ s ∈ P.powersetCard m,(∑ p ∈ s,(1 : ℝ)/(p : ℝ))*wSet s :=
      sum_nonneg fun s _ => mul_nonneg (sum_nonneg fun _ _ => by positivity) (wSet_nonneg s)
    have hm1_pos : (0 : ℝ)< (m+1 : ℕ) := by positivity
    have hfac_pos : (0 : ℝ)< m.factorial := by positivity
    have hstep : ((m+1 : ℕ) : ℝ)*Sk P (m+1)≤ L*Sk P m := by linarith
    have h1 : ((m+1 : ℕ) : ℝ)*Sk P (m+1)≤ L*(L^m/(m.factorial : ℝ)) :=
      hstep.trans (mul_le_mul_of_nonneg_left ih hL_nn)
    change Sk P (m+1)≤ L^(m+1)/((m+1).factorial : ℝ)
    rw [le_div_iff₀ (by positivity : (0 : ℝ)< ((m+1).factorial : ℝ))]
    have hfac_eq : ((m+1).factorial : ℝ)=((m+1 : ℕ) : ℝ)*(m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac_eq]
    have h2 := mul_le_mul_of_nonneg_right h1 hfac_pos.le
    have h3 : L*(L^m/(m.factorial : ℝ))*(m.factorial : ℝ)=L^(m+1) := by
      rw [pow_succ']; field_simp [hfac_pos.ne']
    linarith

lemma Sk_ge_of_B2_small (P : Finset ℕ) {k : ℕ}
    (hL_pos : 0< ∑ p ∈ P,(1 : ℝ)/(p : ℝ))
    (hB2 : ∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2≤ 1/10000)
    (hkL : (k : ℝ)≤ ∑ p ∈ P,(1 : ℝ)/(p : ℝ)) :
    (9/10 : ℝ)*(∑ p ∈ P,(1 : ℝ)/(p : ℝ))^k/(k.factorial : ℝ)≤ Sk P k := by
  let L := ∑ p ∈ P,(1 : ℝ)/(p : ℝ)
  let B2 := ∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2
  have hB2_nn : 0≤ B2 := sum_nonneg fun _ _ => by positivity
  have hmain : ∀ m : ℕ,(1 - B2*((m : ℝ)^2/(2*L^2)))*(L^m/(m.factorial : ℝ))≤ Sk P m := by
    intro m
    induction m with
    | zero => simp [Sk_zero]
    | succ n ih =>
      cases n with
      | zero =>
        rw [Sk_one]
        change (1 - B2*(((1 : ℕ) : ℝ)^2/(2*L^2)))*(L^1/((Nat.factorial 1 : ℕ) : ℝ))≤ L
        simp only [Nat.cast_one,one_pow,pow_one,Nat.factorial_one,div_one]
        have hsub : 0≤ B2*(1/(2*L^2)) := by positivity
        nlinarith [hL_pos]
      | succ j =>
        have hmul := Sk_mul_L_eq P (j+1)
        have hrem := sum_powersetCard_weighted_le P j (f := fun p => (1 : ℝ)/(p : ℝ)) (fun _ _ => by positivity)
        have hB2_eq : ∑ p ∈ P,(1 : ℝ)/(p : ℝ)*(1/(p : ℝ))=B2 :=
          sum_congr rfl fun p _ => by ring
        rw [hB2_eq] at hrem
        have hSk_j := Sk_le_pow_div_factorial P j
        have hstep1 : L*Sk P (j+1) - B2*(L^j/(j.factorial : ℝ)) ≤
            ((j+2 : ℕ) : ℝ)*Sk P (j+2) := by
          have := mul_le_mul_of_nonneg_left hSk_j hB2_nn
          linarith
        have hstep2 : L*((1 - B2*(((j+1 : ℕ) : ℝ)^2/(2*L^2))) *
              (L^(j+1)/((j+1).factorial : ℝ))) -
            B2*(L^j/(j.factorial : ℝ))≤ ((j+2 : ℕ) : ℝ)*Sk P (j+2) := by
          have := mul_le_mul_of_nonneg_left ih hL_pos.le
          linarith
        have hj2_pos : (0 : ℝ)< (j+2 : ℕ) := by positivity
        have hj1_pos : (0 : ℝ)< (j+1 : ℕ) := by positivity
        have hfacj_pos : (0 : ℝ)< j.factorial := by positivity
        have hfac1 : ((j+1).factorial : ℝ)=((j+1 : ℕ) : ℝ)*(j.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hfac2 : ((j+2).factorial : ℝ)=((j+2 : ℕ) : ℝ)*((j+1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have halg : L*((1 - B2*(((j+1 : ℕ) : ℝ)^2/(2*L^2))) *
              (L^(j+1)/((j+1).factorial : ℝ))) -
            B2*(L^j/(j.factorial : ℝ)) =
            ((j+2 : ℕ) : ℝ)*((1 - B2*((((j+1 : ℕ) : ℝ)^2+2*((j+1 : ℕ) : ℝ))/(2*L^2))) *
              (L^(j+2)/((j+2).factorial : ℝ))) := by
          rw [hfac2,hfac1]
          have hpow1 : L^(j+1)=L*L^j := by rw [pow_succ']
          have hpow2 : L^(j+2)=L*L*L^j := by rw [pow_succ',pow_succ']; ring
          rw [hpow1,hpow2]
          have hLne : L ≠ 0 := hL_pos.ne'
          field_simp [hLne,hj2_pos.ne',hj1_pos.ne',hfacj_pos.ne']
          ring
        have hsq_le : (((j+1 : ℕ) : ℝ)^2+2*((j+1 : ℕ) : ℝ))≤ ((j+2 : ℕ) : ℝ)^2 := by
          push_cast; nlinarith
        have hcoeff_le : 1 - B2*(((j+2 : ℕ) : ℝ)^2/(2*L^2)) ≤
            1 - B2*((((j+1 : ℕ) : ℝ)^2+2*((j+1 : ℕ) : ℝ))/(2*L^2)) := by
          have := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hsq_le (by positivity : (0 : ℝ)≤ 2*L^2)) hB2_nn
          linarith
        have hcomb : ((j+2 : ℕ) : ℝ)*((1 - B2*(((j+2 : ℕ) : ℝ)^2/(2*L^2))) *
              (L^(j+2)/((j+2).factorial : ℝ)))≤ ((j+2 : ℕ) : ℝ)*Sk P (j+2) := by
          have := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoeff_le (by positivity : (0 : ℝ)≤ L^(j+2)/((j+2).factorial : ℝ)))
            hj2_pos.le
          linarith
        exact le_of_mul_le_mul_left hcomb hj2_pos
  have hk_bound := hmain k
  have hratio : (k : ℝ)^2/(2*L^2)≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (k : ℝ)^2≤ L^2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hkL 2
    linarith
  have hcoeff : (9/10 : ℝ)≤ 1 - B2*((k : ℝ)^2/(2*L^2)) := by
    have : B2*((k : ℝ)^2/(2*L^2))≤ (1/10000)*(1/2) :=
      mul_le_mul hB2 hratio (by positivity) (by norm_num)
    linarith
  have h1 : (9/10 : ℝ)*(L^k/(k.factorial : ℝ))≤ Sk P k :=
    (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans hk_bound
  linarith [show (9/10 : ℝ)*L^k/(k.factorial : ℝ)=(9/10 : ℝ)*(L^k/(k.factorial : ℝ)) by ring]

lemma Sk_le_X'_ge (P : Finset ℕ) {Y X' k : ℕ}
    (hP_prime : ∀ p ∈ P,p.Prime)
    (hY2 : 2≤ Y) (hY3 : Y^3≤ X')
    (hk1 : 1≤ k) (hkL : (k : ℝ)≤ ∑ p ∈ P,(1 : ℝ)/(p : ℝ))
    (hB2 : ∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2≤ 1/10000)
    (hlog_sum : ∑ p ∈ P,log (p : ℝ)/(p : ℝ)≤ (3/2 : ℝ)*log (Y : ℝ)) :
    (2/5 : ℝ)*(∑ p ∈ P,(1 : ℝ)/(p : ℝ))^k/(k.factorial : ℝ) ≤
      ∑ s ∈ (P.powersetCard k).filter (fun s => ∏ p ∈ s,p≤ X'),wSet s := by
  let L := ∑ p ∈ P,(1 : ℝ)/(p : ℝ)
  have hk_pos : (0 : ℝ)< k := by exact_mod_cast hk1
  have hL_pos : 0< L := lt_of_lt_of_le hk_pos hkL
  have hlogY_pos : 0< log (Y : ℝ) := log_pos (by exact_mod_cast (show 1< Y by omega))
  have hSk_ge := Sk_ge_of_B2_small P hL_pos hB2 hkL
  let Ule := (P.powersetCard k).filter (fun s => ∏ p ∈ s,p≤ X')
  let Ugt := (P.powersetCard k).filter (fun s => ¬ ∏ p ∈ s,p≤ X')
  have hsplit : ∑ s ∈ Ule,wSet s+∑ s ∈ Ugt,wSet s=Sk P k :=
    sum_filter_add_sum_filter_not (P.powersetCard k) _ _
  have hgt_le : ∑ s ∈ Ugt,wSet s≤ (1/2 : ℝ)*Sk P (k - 1) := by
    have hmarkov : 3*log (Y : ℝ)*∑ s ∈ Ugt,wSet s ≤
        ∑ s ∈ P.powersetCard k,(∑ p ∈ s,log (p : ℝ))*wSet s := by
      rw [Finset.mul_sum]
      calc ∑ s ∈ Ugt,3*log (Y : ℝ)*wSet s
          ≤ ∑ s ∈ Ugt,(∑ p ∈ s,log (p : ℝ))*wSet s := by
            apply sum_le_sum; intro s hs
            obtain ⟨hsP,hgt⟩ := mem_filter.mp hs
            have hs_sub := (mem_powersetCard.mp hsP).1
            have hprod_gt : Y^3< ∏ p ∈ s,p := lt_of_le_of_lt hY3 (not_le.mp hgt)
            have hlog_eq : log ((∏ p ∈ s,p : ℕ) : ℝ)=∑ p ∈ s,log (p : ℝ) := by
              push_cast
              exact log_prod fun p hp => by exact_mod_cast (hP_prime p (hs_sub hp)).ne_zero
            have hlog_ge : 3*log (Y : ℝ)≤ log ((∏ p ∈ s,p : ℕ) : ℝ) := by
              have h1 := log_le_log (by positivity : (0 : ℝ)< ((Y^3 : ℕ) : ℝ))
                (by exact_mod_cast hprod_gt.le : ((Y^3 : ℕ) : ℝ)≤ ((∏ p ∈ s,p : ℕ) : ℝ))
              rw [Nat.cast_pow,log_pow] at h1
              simpa using h1
            rw [← hlog_eq]
            exact mul_le_mul_of_nonneg_right hlog_ge (wSet_nonneg s)
        _ ≤ ∑ s ∈ P.powersetCard k,(∑ p ∈ s,log (p : ℝ))*wSet s :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s hs _ =>
              mul_nonneg (sum_nonneg fun p hp =>
                log_nonneg (by exact_mod_cast (hP_prime p ((mem_powersetCard.mp hs).1 hp)).one_le))
                (wSet_nonneg s)
    have hk_eq : k=(k - 1)+1 := by omega
    have hwt : ∑ s ∈ P.powersetCard k,(∑ p ∈ s,log (p : ℝ))*wSet s ≤
        (∑ p ∈ P,log (p : ℝ)/(p : ℝ))*Sk P (k - 1) := by
      have h := sum_powersetCard_weighted_le P (k - 1) (f := fun p => log (p : ℝ))
        (fun p hp => log_nonneg (by exact_mod_cast (hP_prime p hp).one_le))
      rw [← hk_eq] at h
      have hcongr : ∑ p ∈ P,log (p : ℝ)*(1/(p : ℝ))=∑ p ∈ P,log (p : ℝ)/(p : ℝ) :=
        sum_congr rfl fun _ _ => by ring
      rwa [hcongr] at h
    have hcomb : 3*log (Y : ℝ)*∑ s ∈ Ugt,wSet s ≤
        (3/2 : ℝ)*log (Y : ℝ)*Sk P (k - 1) :=
      (hmarkov.trans hwt).trans (mul_le_mul_of_nonneg_right hlog_sum (Sk_nonneg P (k - 1)))
    have hrew : (3/2 : ℝ)*log (Y : ℝ)*Sk P (k - 1) =
        3*log (Y : ℝ)*((1/2 : ℝ)*Sk P (k - 1)) := by ring
    rw [hrew] at hcomb
    exact le_of_mul_le_mul_left hcomb (by positivity)
  have hSkm1_le : Sk P (k - 1)≤ L^k/(k.factorial : ℝ) := by
    have h1 := Sk_le_pow_div_factorial P (k - 1)
    have hfac : (k.factorial : ℝ)=(k : ℝ)*((k - 1).factorial : ℝ) := by
      have hk_eq : k=(k - 1)+1 := by omega
      have hnat : k.factorial=k*(k - 1).factorial := by
        conv_lhs => rw [hk_eq,Nat.factorial_succ]
        rw [← hk_eq]
      exact_mod_cast hnat
    have hpow : L^k=L*L^(k - 1) := by
      have hk_eq : k=(k - 1)+1 := by omega
      conv_lhs => rw [hk_eq,pow_succ']
    have hfacm1_pos : (0 : ℝ)< (k - 1).factorial := by positivity
    have hratio : L^(k - 1)/((k - 1).factorial : ℝ)≤ L^k/(k.factorial : ℝ) := by
      rw [hfac,hpow]
      have heq : L*L^(k - 1)/((k : ℝ)*((k - 1).factorial : ℝ)) =
          (L/(k : ℝ))*(L^(k - 1)/((k - 1).factorial : ℝ)) := by ring
      rw [heq]
      exact le_mul_of_one_le_left (by positivity) ((one_le_div hk_pos).mpr hkL)
    exact h1.trans hratio
  have h910 : (9/10 : ℝ)*L^k/(k.factorial : ℝ)=(9/10 : ℝ)*(L^k/(k.factorial : ℝ)) := by ring
  have h25 : (2/5 : ℝ)*L^k/(k.factorial : ℝ)=(2/5 : ℝ)*(L^k/(k.factorial : ℝ)) := by ring
  linarith

def Good7 (P : Finset ℕ) (X' k : ℕ) : Finset (Fin 7 → Finset ℕ) :=
  let Ule := (P.powersetCard k).filter (fun s => ∏ p ∈ s,p≤ X')
  (Fintype.piFinset (fun _ : Fin 7 => Ule)).filter
    (fun s => ∀ i j : Fin 7,i ≠ j → Disjoint (s i) (s j))

set_option maxHeartbeats 600000 in
lemma good7_k_mass_ge (P : Finset ℕ) {Y X' k : ℕ}
    (hP_prime : ∀ p ∈ P,p.Prime)
    (hY2 : 2≤ Y) (hY3 : Y^3≤ X')
    (hk1 : 1≤ k) (hkL : (k : ℝ)≤ ∑ p ∈ P,(1 : ℝ)/(p : ℝ))
    (hB2 : ∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2≤ 1/10000)
    (hlog_sum : ∑ p ∈ P,log (p : ℝ)/(p : ℝ)≤ (3/2 : ℝ)*log (Y : ℝ)) :
    (1/2 : ℝ)*((2/5 : ℝ)*(∑ p ∈ P,(1 : ℝ)/(p : ℝ))^k/(k.factorial : ℝ))^7 ≤
      ∑ s ∈ Good7 P X' k,∏ i : Fin 7,wSet (s i) := by
  let L := ∑ p ∈ P,(1 : ℝ)/(p : ℝ)
  let Ule := (P.powersetCard k).filter (fun s => ∏ p ∈ s,p≤ X')
  let Sle := ∑ u ∈ Ule,wSet u
  have hk_pos : (0 : ℝ)< k := by exact_mod_cast hk1
  have hL_pos : 0< L := lt_of_lt_of_le hk_pos hkL
  have hSle_ge : (2/5 : ℝ)*L^k/(k.factorial : ℝ)≤ Sle :=
    Sk_le_X'_ge P hP_prime hY2 hY3 hk1 hkL hB2 hlog_sum
  have hSle_nn : 0≤ Sle := sum_nonneg fun _ _ => wSet_nonneg _
  have hpi_sum : ∀ (F : Fin 7 → Finset (Finset ℕ)),
      ∑ s ∈ Fintype.piFinset F,∏ i : Fin 7,wSet (s i) =
        ∏ i : Fin 7,∑ u ∈ F i,wSet u := fun F =>
    (prod_univ_sum (t := F) (f := fun _ u => wSet u)).symm
  have htot : ∑ s ∈ Fintype.piFinset (fun _ : Fin 7 => Ule),∏ i : Fin 7,wSet (s i)=Sle^7 := by
    rw [hpi_sum]
    simp [Sle]
  let All7 := Fintype.piFinset (fun _ : Fin 7 => Ule)
  let Bad7 := All7.filter (fun s => ¬ ∀ i j : Fin 7,i ≠ j → Disjoint (s i) (s j))
  have hpart : ∑ s ∈ Good7 P X' k,∏ i : Fin 7,wSet (s i) +
      ∑ s ∈ Bad7,∏ i : Fin 7,wSet (s i)=Sle^7 := by
    rw [← htot]
    exact sum_filter_add_sum_filter_not All7 _ _
  have hSkm1_le : Sk P (k - 1)≤ (5/2 : ℝ)*Sle := by
    have h1 := Sk_le_pow_div_factorial P (k - 1)
    have hfac : (k.factorial : ℝ)=(k : ℝ)*((k - 1).factorial : ℝ) := by
      have hk_eq : k=(k - 1)+1 := by omega
      have hnat : k.factorial=k*(k - 1).factorial := by
        conv_lhs => rw [hk_eq,Nat.factorial_succ]
        rw [← hk_eq]
      exact_mod_cast hnat
    have hpow : L^k=L*L^(k - 1) := by
      have hk_eq : k=(k - 1)+1 := by omega
      conv_lhs => rw [hk_eq,pow_succ']
    have hratio : L^(k - 1)/((k - 1).factorial : ℝ)≤ L^k/(k.factorial : ℝ) := by
      rw [hfac,hpow]
      have heq : L*L^(k - 1)/((k : ℝ)*((k - 1).factorial : ℝ)) =
          (L/(k : ℝ))*(L^(k - 1)/((k - 1).factorial : ℝ)) := by ring
      rw [heq]
      exact le_mul_of_one_le_left (by positivity) ((one_le_div hk_pos).mpr hkL)
    have h2 : Sk P (k - 1)≤ L^k/(k.factorial : ℝ) := h1.trans hratio
    linarith [show (5/2 : ℝ)*((2/5 : ℝ)*L^k/(k.factorial : ℝ))=L^k/(k.factorial : ℝ) by ring]
  have hUp_bound : ∀ p ∈ P,∑ u ∈ Ule.filter (fun u => p ∈ u),wSet u ≤
      (1/(p : ℝ))*Sk P (k - 1) := by
    intro p hp
    have hrew : ∑ u ∈ Ule.filter (fun u => p ∈ u),wSet u =
        (1/(p : ℝ))*∑ u ∈ Ule.filter (fun u => p ∈ u),wSet (u.erase p) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun u hu => ?_
      have hpu : p ∈ u := (mem_filter.mp hu).2
      unfold wSet
      exact (Finset.mul_prod_erase u _ hpu).symm
    rw [hrew]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have himg : ∑ u ∈ Ule.filter (fun u => p ∈ u),wSet (u.erase p) =
        ∑ v ∈ (Ule.filter (fun u => p ∈ u)).image (fun u => u.erase p),wSet v := by
      symm
      apply sum_image
      intro a ha b hb heq
      have hpa := (mem_filter.mp ha).2
      have hpb := (mem_filter.mp hb).2
      have := congrArg (insert p) heq
      rwa [insert_erase hpa,insert_erase hpb] at this
    rw [himg]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => wSet_nonneg _)
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨huU,hpu⟩ := mem_filter.mp hu
    obtain ⟨huP,hucard⟩ := mem_powersetCard.mp (mem_filter.mp huU).1
    refine mem_powersetCard.mpr ⟨(erase_subset p u).trans huP,?_⟩
    rw [card_erase_of_mem hpu,hucard]
  have hpair_bound : ∀ i j : Fin 7,i ≠ j →
      ∑ s ∈ All7.filter (fun s => ¬ Disjoint (s i) (s j)),∏ h : Fin 7,wSet (s h) ≤
        (∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2)*(Sk P (k - 1))^2*Sle^5 := by
    intro i j hij
    let Fp (p : ℕ) : Fin 7 → Finset (Finset ℕ) :=
      fun h => if h=i ∨ h=j then Ule.filter (fun u => p ∈ u) else Ule
    have hsub : All7.filter (fun s => ¬ Disjoint (s i) (s j)) ⊆
        P.biUnion (fun p => Fintype.piFinset (Fp p)) := by
      intro s hs
      obtain ⟨hsAll,hndisj⟩ := mem_filter.mp hs
      rw [Finset.not_disjoint_iff] at hndisj
      obtain ⟨p,hpi,hpj⟩ := hndisj
      have hsi : s i ∈ Ule := Fintype.mem_piFinset.mp hsAll i
      have hpP : p ∈ P := (mem_powersetCard.mp (mem_filter.mp hsi).1).1 hpi
      refine mem_biUnion.mpr ⟨p,hpP,Fintype.mem_piFinset.mpr fun h => ?_⟩
      dsimp only [Fp]
      split_ifs with hh
      · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mp hsAll h,?_⟩
        rcases hh with rfl | rfl <;> assumption
      · exact Fintype.mem_piFinset.mp hsAll h
    have h1 : ∑ s ∈ All7.filter (fun s => ¬ Disjoint (s i) (s j)),∏ h : Fin 7,wSet (s h) ≤
        ∑ p ∈ P,∑ s ∈ Fintype.piFinset (Fp p),∏ h : Fin 7,wSet (s h) := by
      calc _ ≤ ∑ s ∈ P.biUnion (fun p => Fintype.piFinset (Fp p)),∏ h : Fin 7,wSet (s h) :=
            sum_le_sum_of_subset_of_nonneg hsub fun s _ _ =>
              prod_nonneg fun _ _ => wSet_nonneg _
        _ ≤ ∑ p ∈ P,∑ s ∈ Fintype.piFinset (Fp p),∏ h : Fin 7,wSet (s h) :=
            sum_biUnion_le_of_nonneg fun s =>
              prod_nonneg fun _ _ => wSet_nonneg _
    refine h1.trans ?_
    rw [sum_mul,sum_mul]
    apply sum_le_sum; intro p hp
    rw [hpi_sum (Fp p)]
    let Sp := ∑ u ∈ Ule.filter (fun u => p ∈ u),wSet u
    have hSp_nn : 0≤ Sp := sum_nonneg fun _ _ => wSet_nonneg _
    have hprod_eq : (∏ h : Fin 7,∑ u ∈ Fp p h,wSet u)=Sp^2*Sle^5 := by
      have hsplit2 : (Finset.univ : Finset (Fin 7)) =
          {i,j} ∪ (Finset.univ \ {i,j}) := by
        ext h; simp
      have hdisj2 : Disjoint ({i,j} : Finset (Fin 7)) (Finset.univ \ {i,j}) :=
        disjoint_sdiff_self_right
      have hcard_rest : ((Finset.univ : Finset (Fin 7)) \ {i,j}).card=5 := by
        rw [card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin,
          card_pair hij]
      conv_lhs => rw [hsplit2,prod_union hdisj2]
      have hA : ∏ h ∈ ({i,j} : Finset (Fin 7)),∑ u ∈ Fp p h,wSet u=Sp^2 := by
        rw [prod_pair hij]
        simp only [Fp,true_or,or_true,↓reduceIte,Sp,sq]
      have hB : ∏ h ∈ (Finset.univ : Finset (Fin 7)) \ {i,j},∑ u ∈ Fp p h,wSet u=Sle^5 := by
        have hcongr : ∀ h ∈ (Finset.univ : Finset (Fin 7)) \ {i,j},
            ∑ u ∈ Fp p h,wSet u=Sle := by
          intro h hh
          have hnot : ¬ (h=i ∨ h=j) := by
            have := (Finset.mem_sdiff.mp hh).2
            simpa [mem_insert,mem_singleton] using this
          simp [Fp,hnot,Sle]
        rw [prod_congr rfl hcongr,prod_const,hcard_rest]
      rw [hA,hB]
    rw [hprod_eq]
    have hSp_le := hUp_bound p hp
    have hsq : Sp^2≤ (1/(p : ℝ)^2)*(Sk P (k - 1))^2 := by
      calc Sp^2≤ ((1/(p : ℝ))*Sk P (k - 1))^2 := pow_le_pow_left₀ hSp_nn hSp_le 2
        _ = (1/(p : ℝ)^2)*(Sk P (k - 1))^2 := by ring
    exact mul_le_mul_of_nonneg_right hsq (pow_nonneg hSle_nn 5)
  have hbad_le : ∑ s ∈ Bad7,∏ h : Fin 7,wSet (s h)≤ (1/2 : ℝ)*Sle^7 := by
    let Pairs := (Finset.univ : Finset (Fin 7 × Fin 7)).filter (fun ij => ij.1 ≠ ij.2)
    have hsub : Bad7 ⊆ Pairs.biUnion (fun ij => All7.filter (fun s => ¬ Disjoint (s ij.1) (s ij.2))) := by
      intro s hs
      obtain ⟨hsAll,hnot⟩ := mem_filter.mp hs
      push Not at hnot
      obtain ⟨i,j,hij,hnd⟩ := hnot
      exact mem_biUnion.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hij⟩,
        mem_filter.mpr ⟨hsAll,hnd⟩⟩
    have h1 : ∑ s ∈ Bad7,∏ h : Fin 7,wSet (s h) ≤
        ∑ ij ∈ Pairs,∑ s ∈ All7.filter (fun s => ¬ Disjoint (s ij.1) (s ij.2)),
          ∏ h : Fin 7,wSet (s h) := by
      calc _ ≤ ∑ s ∈ Pairs.biUnion (fun ij => All7.filter (fun s => ¬ Disjoint (s ij.1) (s ij.2))),
              ∏ h : Fin 7,wSet (s h) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
              prod_nonneg fun _ _ => wSet_nonneg _
        _ ≤ _ := sum_biUnion_le_of_nonneg fun _ =>
            prod_nonneg fun _ _ => wSet_nonneg _
    have hcard_pairs : (Pairs.card : ℝ)≤ 49 := by
      have hle : Pairs.card≤ (Finset.univ : Finset (Fin 7 × Fin 7)).card :=
        card_le_card (filter_subset _ _)
      have h49 : (Finset.univ : Finset (Fin 7 × Fin 7)).card=49 := by decide
      exact_mod_cast (hle.trans_eq h49)
    have h2 : ∑ ij ∈ Pairs,∑ s ∈ All7.filter (fun s => ¬ Disjoint (s ij.1) (s ij.2)),
          ∏ h : Fin 7,wSet (s h) ≤
        (Pairs.card : ℝ)*((∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2)*(Sk P (k - 1))^2*Sle^5) := by
      calc _ ≤ ∑ _ij ∈ Pairs,((∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2)*(Sk P (k - 1))^2*Sle^5) :=
            sum_le_sum fun ij hij => hpair_bound ij.1 ij.2 (mem_filter.mp hij).2
        _ = _ := by rw [sum_const,nsmul_eq_mul]
    have hsq_m1 : (Sk P (k - 1))^2≤ (25/4 : ℝ)*Sle^2 := by
      calc (Sk P (k - 1))^2≤ ((5/2 : ℝ)*Sle)^2 :=
            pow_le_pow_left₀ (Sk_nonneg P (k - 1)) hSkm1_le 2
        _ = (25/4 : ℝ)*Sle^2 := by ring
    have hB2_nn : 0≤ ∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2 := sum_nonneg fun _ _ => by positivity
    have h3 : (Pairs.card : ℝ)*((∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2)*(Sk P (k - 1))^2*Sle^5) ≤
        49*((1/10000 : ℝ)*((25/4 : ℝ)*Sle^2)*Sle^5) := by
      gcongr
    have h4 : 49*((1/10000 : ℝ)*((25/4 : ℝ)*Sle^2)*Sle^5)≤ (1/2 : ℝ)*Sle^7 := by
      have hpow : Sle^2*Sle^5=Sle^7 := by ring
      have hnn7 : 0≤ Sle^7 := pow_nonneg hSle_nn 7
      nlinarith only [hpow,hnn7]
    exact (h1.trans h2).trans (h3.trans h4)
  have hpow7 : ((2/5 : ℝ)*L^k/(k.factorial : ℝ))^7≤ Sle^7 :=
    pow_le_pow_left₀ (by positivity) hSle_ge 7
  linarith

lemma primeFactors_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s,p.Prime) :
    (∏ p ∈ s,p).primeFactors=s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hpa : a.Prime := hs a (mem_insert_self a t)
    have hpt : ∀ p ∈ t,p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have ht_pos : ∏ p ∈ t,p ≠ 0 := (prod_pos fun p hp => (hpt p hp).pos).ne'
    rw [prod_insert ha,Nat.primeFactors_mul hpa.ne_zero ht_pos,hpa.primeFactors,ih hpt]
    simp

lemma squarefree_prod_of_primes {s : Finset ℕ} (hs : ∀ p ∈ s,p.Prime) :
    Squarefree (∏ p ∈ s,p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hpa : a.Prime := hs a (mem_insert_self a t)
    have hpt : ∀ p ∈ t,p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    rw [prod_insert ha]
    have hcop : Nat.Coprime a (∏ p ∈ t,p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hpa (hpt p hp)).mpr (fun h => ha (h ▸ hp))
    exact (Nat.squarefree_mul hcop).mpr ⟨hpa.squarefree,ih hpt⟩

set_option maxHeartbeats 700000 in
lemma good7_total_mass_ge (P : Finset ℕ) {Y X' : ℕ}
    (hP_prime : ∀ p ∈ P,p.Prime)
    (hY2 : 2≤ Y) (hY3 : Y^3≤ X')
    (hL_ge : 16≤ ∑ p ∈ P,(1 : ℝ)/(p : ℝ))
    (hB2 : ∑ p ∈ P,(1 : ℝ)/(p : ℝ)^2≤ 1/10000)
    (hlog_sum : ∑ p ∈ P,log (p : ℝ)/(p : ℝ)≤ (3/2 : ℝ)*log (Y : ℝ)) :
    let L := ∑ p ∈ P,(1 : ℝ)/(p : ℝ)
    ∃ Mr : Finset (Fin 7 → ℕ),
      (1/4 : ℝ)*(2/45 : ℝ)^7*(exp L)^7/L^3 ≤
        ∑ r ∈ Mr,(1 : ℝ)/(∏ i : Fin 7,(r i : ℝ)) ∧
      ∀ r ∈ Mr,
        (∀ i,0< r i ∧ r i≤ X' ∧ Squarefree (r i) ∧ (r i).primeFactors ⊆ P) ∧
        (∀ i j,i ≠ j → Nat.Coprime (r i) (r j)) ∧
        (∃ k : ℕ,(k : ℝ)≤ L ∧ ∀ i,(r i).primeFactors.card=k) := by
  dsimp only
  let L := ∑ p ∈ P,(1 : ℝ)/(p : ℝ)
  have hL_pos : 0< L := by linarith
  have hsqrtL_ge4 : 4≤ sqrt L := by
    rw [show (4 : ℝ)=sqrt 16 by norm_num]
    exact sqrt_le_sqrt hL_ge
  let khi := ⌊L⌋₊
  let klo := ⌊L⌋₊ - ⌊sqrt L⌋₊+1
  have hsqrt_le_L : sqrt L≤ L := by
    have h1 : sqrt L*sqrt L=L := mul_self_sqrt hL_pos.le
    nlinarith [hsqrtL_ge4]
  have hfl_sqrt_le : ⌊sqrt L⌋₊≤ ⌊L⌋₊ := Nat.floor_mono hsqrt_le_L
  have hfl_sqrt_ge4 : 4≤ ⌊sqrt L⌋₊ := Nat.le_floor hsqrtL_ge4
  have hklo_le_khi : klo≤ khi := by dsimp only [klo,khi]; omega
  let prodTuple : (Fin 7 → Finset ℕ) → (Fin 7 → ℕ) := fun s i => ∏ p ∈ s i,p
  let Mrk (k : ℕ) : Finset (Fin 7 → ℕ) := (Good7 P X' k).image prodTuple
  let Mr : Finset (Fin 7 → ℕ) := (Icc klo khi).biUnion Mrk
  have hinj : ∀ k : ℕ,Set.InjOn prodTuple (Good7 P X' k : Set (Fin 7 → Finset ℕ)) := by
    intro k s hs t ht heq
    funext i
    have hs_sub : s i ⊆ P := (mem_powersetCard.mp
      (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hs).1 i)).1).1
    have ht_sub : t i ⊆ P := (mem_powersetCard.mp
      (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp ht).1 i)).1).1
    have hval : ∏ p ∈ s i,p=∏ p ∈ t i,p := congrFun heq i
    have hpf := congrArg Nat.primeFactors hval
    rwa [primeFactors_prod_of_primes (fun p hp => hP_prime p (hs_sub hp)),
      primeFactors_prod_of_primes (fun p hp => hP_prime p (ht_sub hp))] at hpf
  have hdisj : Set.PairwiseDisjoint (Icc klo khi : Set ℕ) Mrk := by
    intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro r hr1 hr2
    obtain ⟨s1,hs1,rfl⟩ := mem_image.mp hr1
    obtain ⟨s2,hs2,heq⟩ := mem_image.mp hr2
    have h1 := mem_powersetCard.mp
      (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hs1).1 0)).1
    have h2 := mem_powersetCard.mp
      (mem_filter.mp (Fintype.mem_piFinset.mp (mem_filter.mp hs2).1 0)).1
    have hpf := congrArg (fun f : Fin 7 → ℕ => (f 0).primeFactors.card) heq
    dsimp only [prodTuple] at hpf
    rw [primeFactors_prod_of_primes (fun p hp => hP_prime p (h1.1 hp)),
      primeFactors_prod_of_primes (fun p hp => hP_prime p (h2.1 hp)),h1.2,h2.2] at hpf
    exact hne hpf.symm
  refine ⟨Mr,?_,?_⟩
  · rw [sum_biUnion hdisj]
    have hterm_ge : ∀ k ∈ Icc klo khi,
        (1/2 : ℝ)*((2/45 : ℝ)*exp L/sqrt L)^7 ≤
          ∑ r ∈ Mrk k,(1 : ℝ)/(∏ i : Fin 7,(r i : ℝ)) := by
      intro k hk
      obtain ⟨hk_lo,hk_hi⟩ := mem_Icc.mp hk
      have hk1 : 1≤ k := by dsimp only [klo] at hk_lo; omega
      have hkL : (k : ℝ)≤ L := (Nat.cast_le.mpr hk_hi).trans (Nat.floor_le hL_pos.le)
      have hclose : L - (k : ℝ)≤ sqrt L := by
        have hfl_L : L< (khi : ℝ)+1 := Nat.lt_floor_add_one L
        have hkl_nat : khi+1≤ k+⌊sqrt L⌋₊ := by dsimp only [klo,khi] at hk_lo ⊢; omega
        have hkl_r : (khi : ℝ)+1≤ (k : ℝ)+(⌊sqrt L⌋₊ : ℝ) := by exact_mod_cast hkl_nat
        have hfl_sq_le : (⌊sqrt L⌋₊ : ℝ)≤ sqrt L := Nat.floor_le (sqrt_nonneg L)
        linarith
      have hsum_eq : ∑ r ∈ Mrk k,(1 : ℝ)/(∏ i : Fin 7,(r i : ℝ)) =
          ∑ s ∈ Good7 P X' k,∏ i : Fin 7,wSet (s i) := by
        unfold Mrk
        rw [sum_image (hinj k)]
        refine sum_congr rfl fun s _ => ?_
        dsimp only [prodTuple,wSet]
        simp only [one_div]
        rw [← prod_inv_distrib]
        refine prod_congr rfl fun i _ => ?_
        rw [Nat.cast_prod,← prod_inv_distrib]
      rw [hsum_eq]
      have hmass := good7_k_mass_ge P hP_prime hY2 hY3 hk1 hkL hB2 hlog_sum
      have hstirl := pow_div_factorial_ge_near_L hk1 hkL hclose
      have hscale : (2/45 : ℝ)*exp L/sqrt L ≤
          (2/5 : ℝ)*L^k/(k.factorial : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hstirl (show (0 : ℝ)≤ 2/5 by norm_num)
        have h2 : (2/5 : ℝ)*(exp L/(9*sqrt L)) =
            (2/45 : ℝ)*exp L/sqrt L := by ring
        have h3 : (2/5 : ℝ)*(L^k/(k.factorial : ℝ)) =
            (2/5 : ℝ)*L^k/(k.factorial : ℝ) := by ring
        linarith
      have hpow7 : ((2/45 : ℝ)*exp L/sqrt L)^7 ≤
          ((2/5 : ℝ)*L^k/(k.factorial : ℝ))^7 :=
        pow_le_pow_left₀ (by positivity) hscale 7
      linarith
    have hsum_ge : ((Icc klo khi).card : ℝ) *
        ((1/2 : ℝ)*((2/45 : ℝ)*exp L/sqrt L)^7) ≤
        ∑ k ∈ Icc klo khi,∑ r ∈ Mrk k,(1 : ℝ)/(∏ i : Fin 7,(r i : ℝ)) := by
      calc _ = ∑ _k ∈ Icc klo khi,((1/2 : ℝ)*((2/45 : ℝ)*exp L/sqrt L)^7) := by
              rw [sum_const,nsmul_eq_mul]
        _ ≤ _ := sum_le_sum hterm_ge
    have hcard_ge : (1/2 : ℝ)*sqrt L≤ ((Icc klo khi).card : ℝ) := by
      have hcard_eq : (Icc klo khi).card=⌊sqrt L⌋₊ := by
        rw [Nat.card_Icc]; dsimp only [klo,khi]; omega
      rw [hcard_eq]
      have h1 : sqrt L - 1< (⌊sqrt L⌋₊ : ℝ) := by
        have := Nat.lt_floor_add_one (sqrt L); linarith
      linarith [hsqrtL_ge4]
    have hsqrt_pow : (sqrt L)^7=L^3*sqrt L := by
      have hsq : (sqrt L)^2=L := Real.sq_sqrt hL_pos.le
      calc (sqrt L)^7=((sqrt L)^2)^3*sqrt L := by ring
        _ = L^3*sqrt L := by rw [hsq]
    have hcomb : (1/4 : ℝ)*(2/45 : ℝ)^7*(exp L)^7/L^3 =
        ((1/2 : ℝ)*sqrt L)*((1/2 : ℝ)*((2/45 : ℝ)*exp L/sqrt L)^7) := by
      have hsqrt_ne : sqrt L ≠ 0 := (sqrt_pos.mpr hL_pos).ne'
      simp only [div_pow,mul_pow,hsqrt_pow]
      field_simp [hsqrt_ne,hL_pos.ne']
      ring
    rw [hcomb]
    exact (mul_le_mul_of_nonneg_right hcard_ge (by positivity)).trans hsum_ge
  · intro r hr
    obtain ⟨k,hk,hrk⟩ := mem_biUnion.mp hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hrk
    obtain ⟨hsPi,hsDisj⟩ := mem_filter.mp hs
    have hsi : ∀ i : Fin 7,s i ⊆ P ∧ (s i).card=k ∧ ∏ p ∈ s i,p≤ X' := by
      intro i
      have hi := mem_filter.mp (Fintype.mem_piFinset.mp hsPi i)
      have hpc := mem_powersetCard.mp hi.1
      exact ⟨hpc.1,hpc.2,hi.2⟩
    refine ⟨fun i => ?_,fun i j hij => ?_,⟨k,?_,fun i => ?_⟩⟩
    · have hpi : ∀ p ∈ s i,p.Prime := fun p hp => hP_prime p ((hsi i).1 hp)
      refine ⟨prod_pos fun p hp => (hpi p hp).pos,(hsi i).2.2,
        squarefree_prod_of_primes hpi,?_⟩
      rw [primeFactors_prod_of_primes hpi]
      exact (hsi i).1
    · have hpi : ∀ p ∈ s i,p.Prime := fun p hp => hP_prime p ((hsi i).1 hp)
      have hpj : ∀ p ∈ s j,p.Prime := fun p hp => hP_prime p ((hsi j).1 hp)
      apply Nat.Coprime.prod_left; intro p hp
      apply Nat.Coprime.prod_right; intro q hq
      exact (Nat.coprime_primes (hpi p hp) (hpj q hq)).mpr fun heq =>
        disjoint_left.mp (hsDisj i j hij) hp (heq ▸ hq)
    · exact (Nat.cast_le.mpr (mem_Icc.mp hk).2).trans (Nat.floor_le hL_pos.le)
    · have hpi : ∀ p ∈ s i,p.Prime := fun p hp => hP_prime p ((hsi i).1 hp)
      rw [primeFactors_prod_of_primes hpi,(hsi i).2.1]

end

noncomputable section

lemma log_pow_le_const_rpow_gen (m : ℕ) {r : ℝ} (hr : 0< r) :
    ∃ C : ℝ,0< C ∧ ∀ x : ℝ,1≤ x → (log x)^m≤ C*x^r := by
  by_cases hm : m=0
  · subst hm
    refine ⟨1,one_pos,fun x hx => ?_⟩
    simp only [pow_zero,one_mul]
    exact one_le_rpow hx hr.le
  have hm_pos : (0 : ℝ)< m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  refine ⟨((m : ℝ)/r)^m,by positivity,fun x hx => ?_⟩
  have hx_pos : 0< x := lt_of_lt_of_le zero_lt_one hx
  have h1 : log x≤ ((m : ℝ)/r)*x^(r/(m : ℝ)) := by
    have hu := log_le_sub_one_of_pos (rpow_pos_of_pos hx_pos (r/(m : ℝ)))
    rw [log_rpow hx_pos] at hu
    have hmul : log x=((m : ℝ)/r)*(r/(m : ℝ)*log x) := by
      field_simp [hm_pos.ne',hr.ne']
    nlinarith [div_pos hm_pos hr]
  calc (log x)^m
      ≤ (((m : ℝ)/r)*x^(r/(m : ℝ)))^m :=
        pow_le_pow_left₀ (log_nonneg hx) h1 m
    _ = ((m : ℝ)/r)^m*(x^(r/(m : ℝ)))^(m : ℕ) := mul_pow _ _ _
    _ = ((m : ℝ)/r)^m*x^r := by
        congr 1
        rw [← rpow_natCast,← rpow_mul hx_pos.le]
        congr 1
        field_simp [hm_pos.ne']

lemma eventually_exp_rpow_58_le {A : ℝ} (hA : 0< A) :
    ∀ᶠ x : ℝ in atTop,
      exp (A*(20*log (log x)+1)^((5 : ℝ)/8)) ≤
        (log x)^((1 : ℝ)/8) := by
  let U0 : ℝ := max 1 ((max 1 (168*A))^(3 : ℕ))
  rw [Filter.eventually_atTop]
  refine ⟨exp (exp U0),fun x hx => ?_⟩
  have hlogx_ge : exp U0≤ log x := by
    rw [← log_exp (exp U0)]
    exact log_le_log (exp_pos _) hx
  have hlogx_pos : 0< log x := lt_of_lt_of_le (exp_pos _) hlogx_ge
  have hu_ge : U0≤ log (log x) := by
    rw [← log_exp U0]
    exact log_le_log (exp_pos _) hlogx_ge
  let u := log (log x)
  have hu1 : 1≤ u := (le_max_left _ _).trans hu_ge
  have hu_pos : 0< u := by linarith
  have h21 : 20*u+1≤ 21*u := by linarith
  have hpow58 : (20*u+1)^((5 : ℝ)/8)≤ 21*u^((5 : ℝ)/8) := by
    calc (20*u+1)^((5 : ℝ)/8)
        ≤ (21*u)^((5 : ℝ)/8) := rpow_le_rpow (by linarith) h21 (by norm_num)
      _ = (21 : ℝ)^((5 : ℝ)/8)*u^((5 : ℝ)/8) := Real.mul_rpow (by norm_num) hu_pos.le
      _ ≤ 21*u^((5 : ℝ)/8) := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg hu_pos.le _)
          simpa [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤ 21) (by norm_num : (5 : ℝ)/8≤ 1)
  have h168_le : 168*A≤ u^((3 : ℝ)/8) := by
    let M := max 1 (168*A)
    have hM1 : 1≤ M := le_max_left _ _
    have hM_ge : 168*A≤ M := le_max_right _ _
    have hM3_le : M^(3 : ℕ)≤ u := (le_max_right _ _).trans hu_ge
    have h1 : M^((9 : ℝ)/8)≤ u^((3 : ℝ)/8) := by
      calc M^((9 : ℝ)/8)=(M^(3 : ℕ))^((3 : ℝ)/8) := by
            rw [← rpow_natCast,← rpow_mul (by linarith)]; norm_num
        _ ≤ u^((3 : ℝ)/8) := rpow_le_rpow (by positivity) hM3_le (by norm_num)
    have h2 : M≤ M^((9 : ℝ)/8) := by
      simpa [rpow_one] using rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1 : ℝ)≤ 9/8)
    exact hM_ge.trans (h2.trans h1)
  have hprod : 168*A*u^((5 : ℝ)/8)≤ u := by
    calc 168*A*u^((5 : ℝ)/8)
        ≤ u^((3 : ℝ)/8)*u^((5 : ℝ)/8) :=
          mul_le_mul_of_nonneg_right h168_le (rpow_nonneg hu_pos.le _)
      _ = u := by rw [← rpow_add hu_pos]; norm_num
  have harg : A*(20*u+1)^((5 : ℝ)/8)≤ (1/8 : ℝ)*u := by
    have h1 := mul_le_mul_of_nonneg_left hpow58 hA.le
    linarith
  calc exp (A*(20*u+1)^((5 : ℝ)/8))
      ≤ exp ((1/8 : ℝ)*u) := exp_le_exp.mpr harg
    _ = (log x)^((1 : ℝ)/8) := by
        dsimp only [u]; rw [rpow_def_of_pos hlogx_pos,mul_comm]

lemma hildebrand_adjacent_tau
    {a q r v : Fin 7 → ℕ} {n0 P t k D : ℕ}
    (hmono : StrictMono a) (_ha_pos : ∀ i,0< a i)
    (hkey : ∀ i j : Fin 7,i< j → a j - a i=(a i).gcd (a j) ∧
      σ 0 (a i)*σ 0 (a j/(a j - a i))=σ 0 (a j)*σ 0 (a i/(a j - a i)))
    (hD_pos : 0< D) (hD : ∀ i,σ 0 (a i)*σ 0 (q i)=D)
    (hr_sf : ∀ i,Squarefree (r i)) (hr_card : ∀ i,(r i).primeFactors.card=k)
    (hq_cop_r : ∀ i,Nat.Coprime (q i) (r i))
    (ha_cop_m : ∀ i,Nat.Coprime (a i) (q i*r i))
    (ham_cop_v : ∀ i,Nat.Coprime (a i*(q i*r i)) (v i))
    (hform : ∀ i,a i*(q i*r i)*v i=n0+a i+t*P)
    {i j : Fin 7} (hij : i< j) (hv_eq : σ 0 (v i)=σ 0 (v j)) :
    let N := (n0+a i+t*P)/(a j - a i)
    σ 0 N=σ 0 (N+1) := by
  dsimp only
  let d := a j - a i
  have hd_pos : 0< d := Nat.sub_pos_of_lt (hmono hij)
  have hd_ai : d ∣ a i := by simpa only [d,(hkey i j hij).1] using Nat.gcd_dvd_left (a i) (a j)
  have hd_aj : d ∣ a j := by simpa only [d,(hkey i j hij).1] using Nat.gcd_dvd_right (a i) (a j)
  have hN_eq : (n0+a i+t*P)/d=(a i/d)*(q i*r i)*v i := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    have hd_lhs : d ∣ n0+a i+t*P :=
      hform i ▸ (hd_ai.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    rw [Nat.mul_div_cancel' hd_lhs]
    calc n0+a i+t*P=a i*(q i*r i)*v i := (hform i).symm
      _ = d*(a i/d)*(q i*r i)*v i := by rw [Nat.mul_div_cancel' hd_ai]
      _ = d*((a i/d)*(q i*r i)*v i) := by ring
  have hN1_eq : (n0+a i+t*P)/d+1=(a j/d)*(q j*r j)*v j := by
    apply Nat.eq_of_mul_eq_mul_left hd_pos
    have hd_lhs : d ∣ n0+a i+t*P :=
      hform i ▸ (hd_ai.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    have hadd_d : n0+a i+t*P+d=n0+a j+t*P := by
      have : a i+d=a j := Nat.add_sub_cancel' (hmono hij).le
      omega
    calc d*((n0+a i+t*P)/d+1)
        = d*((n0+a i+t*P)/d)+d := by ring
      _ = n0+a i+t*P+d := by rw [Nat.mul_div_cancel' hd_lhs]
      _ = n0+a j+t*P := hadd_d
      _ = a j*(q j*r j)*v j := (hform j).symm
      _ = d*(a j/d)*(q j*r j)*v j := by rw [Nat.mul_div_cancel' hd_aj]
      _ = d*((a j/d)*(q j*r j)*v j) := by ring
  rw [hN1_eq,hN_eq]
  have hmul := ArithmeticFunction.isMultiplicative_sigma (k := 0)
  have hcop_i1 : Nat.Coprime (a i/d) (q i*r i) :=
    (ha_cop_m i).of_dvd_left (Nat.div_dvd_of_dvd hd_ai)
  have hcop_i2 : Nat.Coprime ((a i/d)*(q i*r i)) (v i) :=
    (ham_cop_v i).of_dvd_left (Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd hd_ai) _)
  have hcop_j1 : Nat.Coprime (a j/d) (q j*r j) :=
    (ha_cop_m j).of_dvd_left (Nat.div_dvd_of_dvd hd_aj)
  have hcop_j2 : Nat.Coprime ((a j/d)*(q j*r j)) (v j) :=
    (ham_cop_v j).of_dvd_left (Nat.mul_dvd_mul_right (Nat.div_dvd_of_dvd hd_aj) _)
  rw [hmul.map_mul_of_coprime hcop_i2,hmul.map_mul_of_coprime hcop_i1,
    hmul.map_mul_of_coprime (hq_cop_r i),
    hmul.map_mul_of_coprime hcop_j2,hmul.map_mul_of_coprime hcop_j1,
    hmul.map_mul_of_coprime (hq_cop_r j)]
  have hsr : ∀ h : Fin 7,σ 0 (r h)=2^k := by
    intro h
    rw [ArithmeticFunction.sigma_zero_apply,Nat.card_divisors (hr_sf h).ne_zero,← hr_card h]
    calc ∏ p ∈ (r h).primeFactors,((r h).factorization p+1)
        = ∏ _p ∈ (r h).primeFactors,2 := prod_congr rfl fun p hp => by
          rw [Nat.factorization_eq_one_of_squarefree (hr_sf h)
            (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
      _ = 2^(r h).primeFactors.card := by simp
  rw [hsr i,hsr j,hv_eq]
  have hbal : σ 0 (a i/d)*σ 0 (q i)=σ 0 (a j/d)*σ 0 (q j) := by
    apply Nat.eq_of_mul_eq_mul_left hD_pos
    have hkey2 := (hkey i j hij).2
    calc D*(σ 0 (a i/d)*σ 0 (q i))
        = (σ 0 (a j)*σ 0 (q j))*(σ 0 (a i/d)*σ 0 (q i)) := by rw [hD j]
      _ = (σ 0 (a j)*σ 0 (a i/d))*(σ 0 (q i)*σ 0 (q j)) := by ring
      _ = (σ 0 (a i)*σ 0 (a j/d))*(σ 0 (q i)*σ 0 (q j)) := by rw [hkey2]
      _ = (σ 0 (a i)*σ 0 (q i))*(σ 0 (a j/d)*σ 0 (q j)) := by ring
      _ = D*(σ 0 (a j/d)*σ 0 (q j)) := by rw [hD i]
  have : (σ 0 (a i/d)*(σ 0 (q i)*2^k))*σ 0 (v j) =
      (σ 0 (a i/d)*σ 0 (q i))*(2^k*σ 0 (v j)) := by ring
  have : (σ 0 (a j/d)*(σ 0 (q j)*2^k))*σ 0 (v j) =
      (σ 0 (a j/d)*σ 0 (q j))*(2^k*σ 0 (v j)) := by ring
  rw [‹(σ 0 (a i/d)*(σ 0 (q i)*2^k))*σ 0 (v j) = _›,
    ‹(σ 0 (a j/d)*(σ 0 (q j)*2^k))*σ 0 (v j) = _›,hbal]

lemma hildebrand_unique_r
    {a q r r' v v' : Fin 7 → ℕ} {n0 n0' P P' t t' : ℕ} {Bcut : ℝ}
    (ha_pos : ∀ h,0< a h) (hq_pos : ∀ h,0< q h)
    (hm_pos : ∀ h,0< q h*r h) (hm'_pos : ∀ h,0< q h*r' h)
    (hv_pos : ∀ h,0< v h) (hv'_pos : ∀ h,0< v' h)
    (hm_le : ∀ h,((q h*r h : ℕ) : ℝ)≤ Bcut)
    (hm'_le : ∀ h,((q h*r' h : ℕ) : ℝ)≤ Bcut)
    (hv_gt : ∀ h,∀ p ∈ (v h).primeFactors,Bcut< (p : ℝ))
    (hv'_gt : ∀ h,∀ p ∈ (v' h).primeFactors,Bcut< (p : ℝ))
    (hform : ∀ h,a h*(q h*r h)*v h=n0+a h+t*P)
    (hform' : ∀ h,a h*(q h*r' h)*v' h=n0'+a h+t'*P')
    {i j : Fin 7} (_hd_pos : 0< a j - a i) (hd_ai : a j - a i ∣ a i)
    (hN_eq : (n0+a i+t*P)/(a j - a i)=(n0'+a i+t'*P')/(a j - a i)) :
    r=r' ∧ n0+t*P=n0'+t'*P' := by
  let d := a j - a i
  have hd1 : d ∣ n0+a i+t*P :=
    hform i ▸ (hd_ai.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hd2 : d ∣ n0'+a i+t'*P' :=
    hform' i ▸ (hd_ai.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
  have hni_eq : n0+a i+t*P=n0'+a i+t'*P' := by
    calc n0+a i+t*P=d*((n0+a i+t*P)/d) := (Nat.mul_div_cancel' hd1).symm
      _ = d*((n0'+a i+t'*P')/d) := by rw [hN_eq]
      _ = n0'+a i+t'*P' := Nat.mul_div_cancel' hd2
  have hbase_eq : n0+t*P=n0'+t'*P' := by omega
  refine ⟨funext fun h => ?_,hbase_eq⟩
  have hprod_eq : (q h*r h)*v h=(q h*r' h)*v' h := by
    apply Nat.eq_of_mul_eq_mul_left (ha_pos h)
    calc a h*((q h*r h)*v h)=a h*(q h*r h)*v h := by ring
      _ = n0+a h+t*P := hform h
      _ = n0'+a h+t'*P' := by omega
      _ = a h*(q h*r' h)*v' h := (hform' h).symm
      _ = a h*((q h*r' h)*v' h) := by ring
  have hcop1 : Nat.Coprime (q h*r h) (v' h) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpv
    have h1 : (p : ℝ)≤ ((q h*r h : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd (hm_pos h) hpm
    have h2 : Bcut< (p : ℝ) := hv'_gt h p (Nat.mem_primeFactors.mpr ⟨hp,hpv,(hv'_pos h).ne'⟩)
    linarith [hm_le h]
  have hcop2 : Nat.Coprime (q h*r' h) (v h) := by
    apply Nat.coprime_of_dvd
    intro p hp hpm hpv
    have h1 : (p : ℝ)≤ ((q h*r' h : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd (hm'_pos h) hpm
    have h2 : Bcut< (p : ℝ) := hv_gt h p (Nat.mem_primeFactors.mpr ⟨hp,hpv,(hv_pos h).ne'⟩)
    linarith [hm'_le h]
  have hdvd1 : q h*r h ∣ q h*r' h :=
    hcop1.dvd_of_dvd_mul_right (hprod_eq ▸ dvd_mul_right _ _)
  have hdvd2 : q h*r' h ∣ q h*r h :=
    hcop2.dvd_of_dvd_mul_right (hprod_eq.symm ▸ dvd_mul_right _ _)
  have hm_eq : q h*r h=q h*r' h := Nat.dvd_antisymm hdvd1 hdvd2
  exact Nat.eq_of_mul_eq_mul_left (hq_pos h) hm_eq

end

noncomputable section

lemma aArith_prime_of_omegaP_zero (F7 : Form7) {p : ℕ} (hp : p.Prime)
    (hom : omegaP F7 p=0) : aArith F7 p=0 := by
  have homD : omegaD F7 p=0 := by rw [omegaD_prime F7 hp,hom]
  simp [aArith,homD]

lemma aArith_prime_of_omegaP_seven_gt7 (F7 : Form7) {p : ℕ} (hp : p.Prime)
    (hp7 : 7< p) (hom : omegaP F7 p=7) :
    aArith F7 p=7/((p : ℝ) - 7) := by
  have homD : 0< omegaD F7 p := by rw [omegaD_prime F7 hp,hom]; norm_num
  have hphi : phiG F7 p=((p : ℝ) - 7)/7 := by
    rw [phiG_prime F7 hp (by omega),hom]; norm_num
  simp only [aArith,ArithmeticFunction.coe_mk,hp.squarefree,homD,hp.one_le,and_self,
    ↓reduceIte,hphi]
  have hp7r : (7 : ℝ)< p := by exact_mod_cast hp7
  field_simp [show ((p : ℝ) - 7) ≠ 0 by linarith]

lemma aArith_prime_of_omegaP_one (F7 : Form7) {p : ℕ} (hp : p.Prime)
    (_hp60 : 60< p) (hom : omegaP F7 p=1) :
    aArith F7 p=1/((p : ℝ) - 1) := by
  have homD : 0< omegaD F7 p := by rw [omegaD_prime F7 hp,hom]; norm_num
  have hphi : phiG F7 p=(p : ℝ) - 1 := by
    rw [phiG_prime F7 hp (by omega),hom]; norm_num
  simp only [aArith,ArithmeticFunction.coe_mk,hp.squarefree,homD,hp.one_le,and_self,
    ↓reduceIte,hphi]

lemma euler_factor_of_omegaP_one (F7 : Form7) {p : ℕ} (hp : p.Prime)
    (hp60 : 60< p) (hom : omegaP F7 p=1) :
    (1+aArith F7 p)*(1 - 1/(p : ℝ))^7=(1 - 1/(p : ℝ))^6 := by
  rw [aArith_prime_of_omegaP_one F7 hp hp60 hom]
  have hp60r : (60 : ℝ)< p := by exact_mod_cast hp60
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have h1 : 1 - 1/(p : ℝ)=((p : ℝ) - 1)/(p : ℝ) := by field_simp [hp_ne]
  have h2 : 1+1/((p : ℝ) - 1)=(p : ℝ)/((p : ℝ) - 1) := by field_simp [hp1_ne]; ring
  rw [h1,h2]
  field_simp [hp_ne,hp1_ne]

set_option maxHeartbeats 500000 in
lemma cArith_prime_rpow_bound_of_omegaP_one (F7 : Form7) {p : ℕ} (hp : p.Prime)
    (hp60 : 60< p) (hom : omegaP F7 p=1) :
    ∑ k ∈ Finset.range 9,|cArith F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4) ≤
      exp (3000*(p : ℝ)^(-(3 : ℝ)/4)) := by
  have hp_pos : (0 : ℝ)< p := by exact_mod_cast hp.pos
  have hp60r : (60 : ℝ)≤ p := by exact_mod_cast hp60.le
  have hp1_pos : (0 : ℝ)< (p : ℝ) - 1 := by linarith
  have ha_eq := aArith_prime_of_omegaP_one F7 hp hp60 hom
  have ha_le : aArith F7 p≤ 2/(p : ℝ) := by
    rw [ha_eq,div_le_div_iff₀ hp1_pos hp_pos]; linarith
  have h0 : Finset.range 9=insert 0 (Icc 1 8) := by
    ext k; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [h0,sum_insert (by simp),pow_zero,(cArith_isMult F7).map_one]
  simp only [abs_one,Nat.cast_one,Real.one_rpow,mul_one]
  have hsplit : Icc 1 8=insert 1 (Icc 2 8) := by
    ext k; simp only [mem_Icc,mem_insert]; omega
  rw [hsplit,sum_insert (by simp)]
  have hpm34 : (p : ℝ)^((1 : ℝ)/4)/(p : ℝ)=(p : ℝ)^(-(3 : ℝ)/4) := by
    rw [div_eq_mul_inv,← rpow_neg_one,← rpow_add hp_pos]
    congr 1; norm_num
  have hk1 : |cArith F7 (p^1)| * ((p^1 : ℕ) : ℝ)^((1 : ℝ)/4) ≤
      9*(p : ℝ)^(-(3 : ℝ)/4) := by
    rw [cArith_prime_pow F7 hp 1,if_neg one_ne_zero]
    simp only [Nat.sub_self,pow_zero,pow_one,Nat.choose_one_right,Nat.choose_zero_right,
      Nat.cast_ofNat,Nat.cast_one,mul_one,div_one]
    have habs : |(-1 : ℝ)*7/(p : ℝ)+aArith F7 p| ≤ 9/(p : ℝ) := by
      have htri := abs_add_le ((-1 : ℝ)*7/(p : ℝ)) (aArith F7 p)
      have ht1 : |(-1 : ℝ)*7/(p : ℝ)| = 7/(p : ℝ) := by
        rw [abs_div,abs_mul,abs_neg,abs_one,one_mul,abs_of_pos (by norm_num : (0 : ℝ)< 7),
          abs_of_pos hp_pos]
      have ht2 : |aArith F7 p| ≤ 2/(p : ℝ) := by
        rw [abs_of_nonneg (aArith_nonneg F7 p)]; exact ha_le
      have h9p : 7/(p : ℝ)+2/(p : ℝ)=9/(p : ℝ) := by ring
      linarith
    calc |(-1 : ℝ)*7/(p : ℝ)+aArith F7 p| * (p : ℝ)^((1 : ℝ)/4)
        ≤ (9/(p : ℝ))*(p : ℝ)^((1 : ℝ)/4) :=
          mul_le_mul_of_nonneg_right habs (rpow_nonneg hp_pos.le _)
      _ = 9*((p : ℝ)^((1 : ℝ)/4)/(p : ℝ)) := by ring
      _ = 9*(p : ℝ)^(-(3 : ℝ)/4) := by rw [hpm34]
  have hk28 : ∑ k ∈ Icc 2 8,|cArith F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4) ≤
      ∑ _k ∈ Icc 2 8,(384*(p : ℝ)^(-(3 : ℝ)/4)) := by
    apply sum_le_sum; intro k hk
    have hk2 : 2≤ k := (mem_Icc.mp hk).1
    have hch1 : (Nat.choose 7 k : ℝ)≤ 128 := by exact_mod_cast Nat.choose_le_two_pow 7 k
    have hch2 : (Nat.choose 7 (k - 1) : ℝ)≤ 128 := by exact_mod_cast Nat.choose_le_two_pow 7 (k - 1)
    rw [cArith_prime_pow F7 hp k,if_neg (by omega)]
    have habs : |(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k +
        aArith F7 p*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))| ≤
        384/(p : ℝ)^k := by
      have htri := abs_add_le
        ((-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k)
        (aArith F7 p*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1)))
      have ht1 : |(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k| ≤ 128/(p : ℝ)^k := by
        rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (pow_pos hp_pos k)]
        exact div_le_div_of_nonneg_right hch1 (pow_nonneg hp_pos.le k)
      have ht2 : |aArith F7 p*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))| ≤
          256/(p : ℝ)^k := by
        rw [abs_mul,abs_of_nonneg (aArith_nonneg F7 p),abs_div,abs_mul,abs_pow,abs_neg,abs_one,
          one_pow,one_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (pow_pos hp_pos (k - 1))]
        have hpow_k : (p : ℝ)*(p : ℝ)^(k - 1)=(p : ℝ)^k := by
          rw [← pow_succ',Nat.sub_add_cancel (by omega)]
        calc aArith F7 p*((Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))
            ≤ (2/(p : ℝ))*(128/(p : ℝ)^(k - 1)) := by gcongr
          _ = 256/((p : ℝ)*(p : ℝ)^(k - 1)) := by ring
          _ = 256/(p : ℝ)^k := by rw [hpow_k]
      have hsum384 : 128/(p : ℝ)^k+256/(p : ℝ)^k=384/(p : ℝ)^k := by ring
      linarith
    have hrpow_k : ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)/(p : ℝ)^k≤ (p : ℝ)^(-(3 : ℝ)/4) := by
      push_cast
      rw [← rpow_natCast (p : ℝ) k,← rpow_mul hp_pos.le,
        div_eq_mul_inv,← rpow_neg hp_pos.le,← rpow_add hp_pos]
      apply rpow_le_rpow_of_exponent_le (by linarith)
      have hk2r : (2 : ℝ)≤ k := by exact_mod_cast hk2
      linarith
    calc |(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k +
            aArith F7 p*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))| *
            ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)
        ≤ (384/(p : ℝ)^k)*((p^k : ℕ) : ℝ)^((1 : ℝ)/4) := by gcongr
      _ = 384*(((p^k : ℕ) : ℝ)^((1 : ℝ)/4)/(p : ℝ)^k) := by ring
      _ ≤ 384*(p : ℝ)^(-(3 : ℝ)/4) := by gcongr
  have hcard : (Icc 2 8).card=7 := by decide
  rw [sum_const,hcard,nsmul_eq_mul] at hk28
  have hexp := add_one_le_exp (3000*(p : ℝ)^(-(3 : ℝ)/4))
  have hrp_nn : 0≤ (p : ℝ)^(-(3 : ℝ)/4) := rpow_nonneg hp_pos.le _
  linarith

def aBase (Ka p : ℕ) : ℝ :=
  if p ∣ Ka then 0 else 7/((p : ℝ) - 7)

def cBase (Ka : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE 60 ∪ Ka.primeFactors,((1+aBase Ka p)*(1 - 1/(p : ℝ))^7)

def wBaseTerm (Ka p k : ℕ) : ℝ :=
  if k=0 then 1
  else |(-1 : ℝ)^k*(Nat.choose 7 k : ℝ)/(p : ℝ)^k +
    aBase Ka p*((-1 : ℝ)^(k - 1)*(Nat.choose 7 (k - 1) : ℝ)/(p : ℝ)^(k - 1))| *
    ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)

def WBase (Ka : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE 60 ∪ Ka.primeFactors,∑ k ∈ Finset.range 9,wBaseTerm Ka p k

def KBase (Ka : ℕ) : ℝ :=
  KP0constSbad (Nat.primesLE 60 ∪ Ka.primeFactors)

lemma cBase_pos {Ka : ℕ} (hfac7 : Nat.factorial 7 ∣ Ka) : 0< cBase Ka := by
  unfold cBase
  apply prod_pos; intro p hp
  have hprime : p.Prime := by
    rcases mem_union.mp hp with h60 | hKa
    · exact (Nat.mem_primesLE.mp h60).2
    · exact Nat.prime_of_mem_primeFactors hKa
  have hp2 : (2 : ℝ)≤ p := by exact_mod_cast hprime.two_le
  have h1 : 0< 1+aBase Ka p := by
    unfold aBase
    split_ifs with hdiv
    · norm_num
    · have hp7 : 7< p := by
        by_contra! hle7
        exact hdiv (((hprime.dvd_factorial).mpr hle7).trans hfac7)
      have hp7r : (7 : ℝ)< p := by exact_mod_cast hp7
      have : 0< 7/((p : ℝ) - 7) := div_pos (by norm_num) (by linarith)
      linarith
  have h2 : 0< 1 - 1/(p : ℝ) := by
    have : 1/(p : ℝ)≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  exact mul_pos h1 (pow_pos h2 7)

lemma WBase_pos (Ka : ℕ) : 0< WBase Ka := by
  unfold WBase
  apply prod_pos; intro p _
  have h0 : 0 ∈ Finset.range 9 := mem_range.mpr (by omega)
  have hge1 : (1 : ℝ)≤ ∑ k ∈ Finset.range 9,wBaseTerm Ka p k := by
    calc (1 : ℝ)=wBaseTerm Ka p 0 := by simp [wBaseTerm]
      _ ≤ ∑ k ∈ Finset.range 9,wBaseTerm Ka p k :=
          single_le_sum (fun k _ => by unfold wBaseTerm; split_ifs <;> positivity) h0
  linarith

lemma KBase_nonneg (Ka : ℕ) : 0≤ KBase Ka := by
  apply KP0constSbad_nonneg
  intro p hp
  rcases mem_union.mp hp with h60 | hKa
  · exact (Nat.mem_primesLE.mp h60).2
  · exact Nat.prime_of_mem_primeFactors hKa

set_option maxHeartbeats 700000 in
lemma hildebrand_Sbad_bounds
    {a m : Fin 7 → ℕ}
    (hmono : StrictMono a) (ha_pos : ∀ i,0< a i)
    (hm_pos : ∀ i,0< m i)
    (hm_gt : ∀ i,∀ p ∈ (m i).primeFactors,max (a (Fin.last 6)) 10000< p)
    (D : HildebrandData a m) :
    let Ka := Nat.factorial 7*∏ h : Fin 7,(a h)^2
    let T := (∏ h : Fin 7,m h).primeFactors
    let Sbad := (Nat.primesLE 60 ∪ Ka.primeFactors) ∪ T
    (∀ p ∈ Sbad,p.Prime) ∧
    Nat.primesLE 60 ⊆ Sbad ∧
    (∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP D.F7 p=7) ∧
    cBase Ka*exp (-24*((T.card : ℝ)+1)^((5 : ℝ)/8)) ≤
      ∏ p ∈ Sbad,((1+aArith D.F7 p)*(1 - 1/(p : ℝ))^7) ∧
    ∏ p ∈ Sbad,((1+aArith D.F7 p)*(1 - 1/(p : ℝ))^7)≤ cBase Ka ∧
    ∏ p ∈ Sbad,∑ k ∈ Finset.range 9,|cArith D.F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4) ≤
      WBase Ka*exp (6000*((T.card : ℝ)+1)^((5 : ℝ)/8)) ∧
    KP0constSbad Sbad≤ KBase Ka+189*(T.card : ℝ) := by
  dsimp only
  let Ka := Nat.factorial 7*∏ h : Fin 7,(a h)^2
  let Mprod := ∏ h : Fin 7,m h
  let T := Mprod.primeFactors
  let Sbase := Nat.primesLE 60 ∪ Ka.primeFactors
  let Sbad := Sbase ∪ T
  let z := max (a (Fin.last 6)) 10000
  have hKa_pos : 0< Ka :=
    Nat.mul_pos (Nat.factorial_pos 7) (prod_pos fun h _ => pow_pos (ha_pos h) 2)
  have hMprod_pos : 0< Mprod := prod_pos fun h _ => hm_pos h
  have hfac7_dvd : Nat.factorial 7 ∣ Ka := dvd_mul_right _ _
  have ha_le : ∀ i : Fin 7,a i≤ a (Fin.last 6) := fun i => hmono.monotone (Fin.le_last i)
  have hT_gt : ∀ p ∈ T,z< p := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    rw [hprime.prime.dvd_finsetProd_iff] at hdvd
    obtain ⟨i,_,hi⟩ := hdvd
    exact hm_gt i p (Nat.mem_primeFactors.mpr ⟨hprime,hi,(hm_pos i).ne'⟩)
  have hSbase_le : ∀ p ∈ Sbase,p≤ z := by
    intro p hp
    rcases mem_union.mp hp with h60 | hKa
    · have hle := (Nat.mem_primesLE.mp h60).1
      dsimp only [z]; omega
    · have hprime := Nat.prime_of_mem_primeFactors hKa
      have hdvd := Nat.dvd_of_mem_primeFactors hKa
      rcases hprime.dvd_mul.mp hdvd with h7 | hprod
      · have hle7 := (hprime.dvd_factorial).mp h7
        dsimp only [z]; omega
      · rw [hprime.prime.dvd_finsetProd_iff] at hprod
        obtain ⟨i,_,hi⟩ := hprod
        have hpa := hprime.dvd_of_dvd_pow hi
        have hle := Nat.le_of_dvd (ha_pos i) hpa
        have htop := ha_le i
        dsimp only [z]; omega
  have hdisj : Disjoint Sbase T := by
    rw [disjoint_left]
    intro p hpB hpT
    have hle := hSbase_le p hpB
    have hgt := hT_gt p hpT
    omega
  have hSbase_prime : ∀ p ∈ Sbase,p.Prime := by
    intro p hp
    rcases mem_union.mp hp with h60 | hKa
    · exact (Nat.mem_primesLE.mp h60).2
    · exact Nat.prime_of_mem_primeFactors hKa
  have haArith_base : ∀ p ∈ Sbase,aArith D.F7 p=aBase Ka p := by
    intro p hp
    have hprime := hSbase_prime p hp
    unfold aBase
    by_cases hpKa : p ∣ Ka
    · rw [if_pos hpKa]
      exact aArith_prime_of_omegaP_zero D.F7 hprime (D.homega_Ka p hprime hpKa)
    · rw [if_neg hpKa]
      have hp7 : 7< p := by
        by_contra! hle7
        exact hpKa (((hprime.dvd_factorial).mpr hle7).trans hfac7_dvd)
      have hpm : ¬ p ∣ Mprod := fun hd =>
        disjoint_left.mp hdisj hp (Nat.mem_primeFactors.mpr ⟨hprime,hd,hMprod_pos.ne'⟩)
      exact aArith_prime_of_omegaP_seven_gt7 D.F7 hprime hp7 (D.homega_good p hprime hpKa hpm)
  have hcBase_eq : ∏ p ∈ Sbase,((1+aArith D.F7 p)*(1 - 1/(p : ℝ))^7)=cBase Ka :=
    prod_congr rfl fun p hp => by rw [haArith_base p hp]
  have hWBase_eq : ∏ p ∈ Sbase,∑ k ∈ Finset.range 9,
      |cArith D.F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)=WBase Ka := by
    unfold WBase
    refine prod_congr rfl fun p hp => sum_congr rfl fun k _ => ?_
    have hprime := hSbase_prime p hp
    rw [cArith_prime_pow D.F7 hprime k,haArith_base p hp]
    unfold wBaseTerm
    split_ifs with hk
    · subst hk; simp
    · simp
  have hT_pos : ∀ p ∈ T,1≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  have hT_gt60 : ∀ p ∈ T,60< p := fun p hp => by
    have := hT_gt p hp; dsimp only [z] at this; omega
  have hT_rpow := sum_rpow_neg34_le T hT_pos
  have hT_inv : ∑ p ∈ T,(1 : ℝ)/(p : ℝ)≤ 2*((T.card : ℝ)+1)^((5 : ℝ)/8) :=
    (sum_inv_le_sum_rpow_neg34 T hT_pos).trans hT_rpow
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hpB | hpT
    · exact hSbase_prime p hpB
    · exact Nat.prime_of_mem_primeFactors hpT
  · exact subset_union_left.trans subset_union_left
  · intro p hp hnot
    have hpKa : ¬ p ∣ Ka := fun hd =>
      hnot (mem_union_left T (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp,hd,hKa_pos.ne'⟩)))
    have hpm : ¬ p ∣ Mprod := fun hd =>
      hnot (mem_union_right Sbase (Nat.mem_primeFactors.mpr ⟨hp,hd,hMprod_pos.ne'⟩))
    exact D.homega_good p hp hpKa hpm
  · rw [prod_union hdisj,hcBase_eq]
    apply mul_le_mul_of_nonneg_left _ (cBase_pos hfac7_dvd).le
    calc exp (-24*((T.card : ℝ)+1)^((5 : ℝ)/8))
        ≤ exp (∑ p ∈ T,(-12/(p : ℝ))) := by
          apply exp_le_exp.mpr
          have hrew : ∑ p ∈ T,(-12/(p : ℝ))=(-12)*∑ p ∈ T,(1 : ℝ)/(p : ℝ) := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun p _ => by ring
          rw [hrew]; linarith
      _ = ∏ p ∈ T,exp (-12/(p : ℝ)) := exp_sum _ _
      _ ≤ ∏ p ∈ T,((1+aArith D.F7 p)*(1 - 1/(p : ℝ))^7) := by
          apply prod_le_prod (fun p _ => (exp_pos _).le)
          intro p hp
          have hprime := Nat.prime_of_mem_primeFactors hp
          have hom := D.homega_m p hprime (Nat.dvd_of_mem_primeFactors hp)
          rw [euler_factor_of_omegaP_one D.F7 hprime (hT_gt60 p hp) hom]
          exact (one_sub_inv_pow6_bounds (hT_gt60 p hp)).1
  · rw [prod_union hdisj,hcBase_eq]
    have hT_le1 : ∏ p ∈ T,((1+aArith D.F7 p)*(1 - 1/(p : ℝ))^7)≤ 1 := by
      apply prod_le_one
      · intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hom := D.homega_m p hprime (Nat.dvd_of_mem_primeFactors hp)
        rw [euler_factor_of_omegaP_one D.F7 hprime (hT_gt60 p hp) hom]
        exact le_trans (exp_pos _).le (one_sub_inv_pow6_bounds (hT_gt60 p hp)).1
      · intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hom := D.homega_m p hprime (Nat.dvd_of_mem_primeFactors hp)
        rw [euler_factor_of_omegaP_one D.F7 hprime (hT_gt60 p hp) hom]
        exact (one_sub_inv_pow6_bounds (hT_gt60 p hp)).2
    exact mul_le_of_le_one_right (cBase_pos hfac7_dvd).le hT_le1
  · rw [prod_union hdisj,hWBase_eq]
    apply mul_le_mul_of_nonneg_left _ (WBase_pos Ka).le
    calc ∏ p ∈ T,∑ k ∈ Finset.range 9,|cArith D.F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)
        ≤ ∏ p ∈ T,exp (3000*(p : ℝ)^(-(3 : ℝ)/4)) := by
          apply prod_le_prod (fun p _ => sum_nonneg fun k _ =>
            mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _))
          intro p hp
          have hprime := Nat.prime_of_mem_primeFactors hp
          have hom := D.homega_m p hprime (Nat.dvd_of_mem_primeFactors hp)
          exact cArith_prime_rpow_bound_of_omegaP_one D.F7 hprime (hT_gt60 p hp) hom
      _ = exp (∑ p ∈ T,3000*(p : ℝ)^(-(3 : ℝ)/4)) := (exp_sum _ _).symm
      _ ≤ exp (6000*((T.card : ℝ)+1)^((5 : ℝ)/8)) := by
          apply exp_le_exp.mpr
          rw [← Finset.mul_sum]; linarith
  · unfold KBase
    unfold KP0constSbad
    rw [sum_union hdisj]
    have hT_sum : ∑ p ∈ T,(7 : ℝ)*(log (p : ℝ))^3/(p : ℝ)≤ 189*(T.card : ℝ) := by
      calc _ ≤ ∑ _p ∈ T,(189 : ℝ) := sum_le_sum fun p hp => log_cube_div_le p (hT_pos p hp)
        _ = 189*(T.card : ℝ) := by rw [sum_const,nsmul_eq_mul]; ring
    change ∑ p ∈ Sbase,(7 : ℝ)*(log (p : ℝ))^3/(p : ℝ) +
        ∑ p ∈ T,(7 : ℝ)*(log (p : ℝ))^3/(p : ℝ) ≤
        ∑ p ∈ Sbase,(7 : ℝ)*(log (p : ℝ))^3/(p : ℝ)+189*(T.card : ℝ)
    linarith only [hT_sum]

lemma hildebrand_sieve_squarefree_finish
    (F7 : Form7) {B_r : ℕ} {x y_r C_abs M2_hi : ℝ} {U : Finset ℕ}
    (_hx_pos : 0< x) (hlogx_pos : 0< log x)
    (hyr_pos : 0< y_r) (hyr_le_x : y_r≤ x) (hyr_ge : x^((9 : ℝ)/10)≤ y_r)
    (hCabs_pos : 0< C_abs)
    (hBr_def : B_r=⌊(y_r/2)^((1 : ℝ)/400)⌋₊)
    (hBr_ge_rpow : x^((1 : ℝ)/1000)≤ (B_r : ℝ))
    (hBmin_le_Br : Bmin F7≤ B_r)
    (h2Msc_le : ((2*Msc F7 : ℕ) : ℝ)≤ M2_hi)
    (hx_sq1 : 56*C_abs*(log x)^7≤ x^((1 : ℝ)/1000))
    (hx_sq2 : 28*C_abs*(log x)^7*sqrt M2_hi≤ sqrt (x^((9 : ℝ)/10)/6))
    (hU_card : ((B_r^400 : ℕ) : ℝ)/(log ((B_r^400 : ℕ) : ℝ))^7≤ C_abs*(U.card : ℝ))
    (hU_prop : ∀ n ∈ U,B_r^400< n ∧ n≤ 2*B_r^400 ∧
      (∀ i : Fin 7,∀ p ∈ (F7.s i*n+F7.c i).primeFactors,B_r< p) ∧
      (∑ i : Fin 7,(F7.s i*n+F7.c i).primeFactors.card)≤ 27) :
    ∃ Usf : Finset ℕ,
      y_r/(log x)^7≤ (12*C_abs)*(Usf.card : ℝ) ∧
      ∀ t ∈ Usf,B_r^400< t ∧ (t : ℝ)≤ y_r ∧
        (∀ i : Fin 7,1< F7.s i*t+F7.c i ∧ Squarefree (F7.s i*t+F7.c i) ∧
          ∀ p ∈ (F7.s i*t+F7.c i).primeFactors,B_r< p) ∧
        (∑ i : Fin 7,(F7.s i*t+F7.c i).primeFactors.card)≤ 27 := by
  have hBr_ge6000 : 6000≤ B_r := (le_max_left _ _).trans hBmin_le_Br
  have hBr_pos : (0 : ℝ)< B_r := Nat.cast_pos.mpr (by omega)
  have h2B400_le : 2*((B_r^400 : ℕ) : ℝ)≤ y_r := by
    have hfl : (B_r : ℝ)≤ (y_r/2)^((1 : ℝ)/400) := by
      rw [hBr_def]; exact Nat.floor_le (rpow_nonneg (div_nonneg hyr_pos.le (by norm_num)) _)
    have hpow : ((B_r^400 : ℕ) : ℝ)≤ ((y_r/2)^((1 : ℝ)/400))^(400 : ℕ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ hBr_pos.le hfl 400
    have hyr_pow : ((y_r/2)^((1 : ℝ)/400))^(400 : ℕ)=y_r/2 := by
      rw [← rpow_natCast,← rpow_mul (div_nonneg hyr_pos.le (by norm_num))]; norm_num
    rw [hyr_pow] at hpow; linarith only [hpow]
  have hyr_le_6B400 : y_r≤ 6*((B_r^400 : ℕ) : ℝ) := by
    have hfl_lt : (y_r/2)^((1 : ℝ)/400)< (B_r : ℝ)+1 := by
      rw [hBr_def]; exact Nat.lt_floor_add_one _
    have hrat : ((B_r : ℝ)+1)/(B_r : ℝ)≤ exp (1/800) := by
      have h1 : ((B_r : ℝ)+1)/(B_r : ℝ)=1+1/(B_r : ℝ) := by field_simp [hBr_pos.ne']
      have h2 : 1/(B_r : ℝ)≤ 1/800 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 800≤ B_r by omega))
      have h3 := add_one_le_exp (1/800 : ℝ)
      linarith only [h1,h2,h3]
    have hpow_rat : (((B_r : ℝ)+1)/(B_r : ℝ))^(400 : ℕ)≤ 3 := by
      calc (((B_r : ℝ)+1)/(B_r : ℝ))^(400 : ℕ)
          ≤ (exp (1/800))^(400 : ℕ) :=
            pow_le_pow_left₀ (div_nonneg (by linarith only [hBr_pos]) hBr_pos.le) hrat 400
        _ = exp (400*(1/800 : ℝ)) := (exp_nat_mul _ 400).symm
        _ ≤ exp 1 := exp_le_exp.mpr (by norm_num)
        _ ≤ 3 := (exp_one_lt_d9.trans (by norm_num)).le
    have hB1_pow : ((B_r : ℝ)+1)^(400 : ℕ)≤ 3*(B_r : ℝ)^(400 : ℕ) := by
      rw [div_pow,div_le_iff₀ (pow_pos hBr_pos 400)] at hpow_rat; exact hpow_rat
    have hy_le : y_r/2≤ ((B_r : ℝ)+1)^(400 : ℕ) := by
      have hyr_pow : ((y_r/2)^((1 : ℝ)/400))^(400 : ℕ)=y_r/2 := by
        rw [← rpow_natCast,← rpow_mul (div_nonneg hyr_pos.le (by norm_num))]; norm_num
      rw [← hyr_pow]
      exact pow_le_pow_left₀ (rpow_nonneg (div_nonneg hyr_pos.le (by norm_num)) _) hfl_lt.le 400
    have hhalf : y_r/2≤ 3*((B_r^400 : ℕ) : ℝ) := by
      rw [Nat.cast_pow]; exact hy_le.trans hB1_pow
    linarith only [hhalf]
  have hX_pos : (0 : ℝ)< ((B_r^400 : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (by omega) 400)
  have hX_le_x : ((B_r^400 : ℕ) : ℝ)≤ x := by linarith only [h2B400_le,hyr_le_x,hX_pos]
  have hlogX_pos : 0< log ((B_r^400 : ℕ) : ℝ) :=
    log_pos (Nat.one_lt_cast.mpr (Nat.one_lt_pow (by decide : 400 ≠ 0) (by omega : 1< B_r)))
  have hlogX_le : log ((B_r^400 : ℕ) : ℝ)≤ log x := log_le_log hX_pos hX_le_x
  have hlogX7_le : (log ((B_r^400 : ℕ) : ℝ))^7≤ (log x)^7 :=
    pow_le_pow_left₀ hlogX_pos.le hlogX_le 7
  have hsq_loss : 7*((2*((B_r^400 : ℕ) : ℝ))/(B_r : ℝ) +
      sqrt ((2*Msc F7*B_r^400 : ℕ) : ℝ)) ≤
      ((B_r^400 : ℕ) : ℝ)/(2*C_abs*(log ((B_r^400 : ℕ) : ℝ))^7) := by
    have hterm1 : 14*((B_r^400 : ℕ) : ℝ)/(B_r : ℝ) ≤
        ((B_r^400 : ℕ) : ℝ)/(4*C_abs*(log x)^7) := by
      rw [div_le_div_iff₀ hBr_pos (mul_pos (mul_pos (by norm_num) hCabs_pos) (pow_pos hlogx_pos 7))]
      have h1 : 56*C_abs*(log x)^7≤ (B_r : ℝ) := hx_sq1.trans hBr_ge_rpow
      have h2 := mul_le_mul_of_nonneg_left h1 hX_pos.le
      have heq : 14*((B_r^400 : ℕ) : ℝ)*(4*C_abs*(log x)^7) =
          ((B_r^400 : ℕ) : ℝ)*(56*C_abs*(log x)^7) := by ring
      linarith only [h2,heq]
    have hterm2 : 7*sqrt ((2*Msc F7*B_r^400 : ℕ) : ℝ) ≤
        ((B_r^400 : ℕ) : ℝ)/(4*C_abs*(log x)^7) := by
      rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hCabs_pos) (pow_pos hlogx_pos 7))]
      have hX_ge : x^((9 : ℝ)/10)/6≤ ((B_r^400 : ℕ) : ℝ) := by linarith only [hyr_ge,hyr_le_6B400]
      have hsqrt_X : sqrt (x^((9 : ℝ)/10)/6)≤ sqrt ((B_r^400 : ℕ) : ℝ) :=
        sqrt_le_sqrt hX_ge
      have hsqrt_split : sqrt ((2*Msc F7*B_r^400 : ℕ) : ℝ) =
          sqrt ((2*Msc F7 : ℕ) : ℝ)*sqrt ((B_r^400 : ℕ) : ℝ) := by
        rw [Nat.cast_mul,sqrt_mul (Nat.cast_nonneg _)]
      rw [hsqrt_split]
      have h1 : 28*C_abs*(log x)^7*sqrt ((2*Msc F7 : ℕ) : ℝ) ≤
          sqrt ((B_r^400 : ℕ) : ℝ) :=
        (mul_le_mul_of_nonneg_left (sqrt_le_sqrt h2Msc_le)
          (mul_nonneg (mul_nonneg (by norm_num) hCabs_pos.le) (pow_nonneg hlogx_pos.le 7))).trans
          (hx_sq2.trans hsqrt_X)
      have h2 := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg ((B_r^400 : ℕ) : ℝ))
      rw [mul_self_sqrt hX_pos.le] at h2
      have heq : 7*(sqrt ((2*Msc F7 : ℕ) : ℝ)*sqrt ((B_r^400 : ℕ) : ℝ)) *
          (4*C_abs*(log x)^7) =
          28*C_abs*(log x)^7*sqrt ((2*Msc F7 : ℕ) : ℝ) *
            sqrt ((B_r^400 : ℕ) : ℝ) := by ring
      linarith only [h2,heq]
    have hlog_step : ((B_r^400 : ℕ) : ℝ)/(2*C_abs*(log x)^7) ≤
        ((B_r^400 : ℕ) : ℝ)/(2*C_abs*(log ((B_r^400 : ℕ) : ℝ))^7) :=
      div_le_div_of_nonneg_left hX_pos.le
        (mul_pos (mul_pos (by norm_num) hCabs_pos) (pow_pos hlogX_pos 7))
        (mul_le_mul_of_nonneg_left hlogX7_le (mul_nonneg (by norm_num) hCabs_pos.le))
    have hadd_half : ((B_r^400 : ℕ) : ℝ)/(4*C_abs*(log x)^7) +
        ((B_r^400 : ℕ) : ℝ)/(4*C_abs*(log x)^7) =
        ((B_r^400 : ℕ) : ℝ)/(2*C_abs*(log x)^7) := by ring
    have heq7 : 7*((2*((B_r^400 : ℕ) : ℝ))/(B_r : ℝ) +
        sqrt ((2*Msc F7*B_r^400 : ℕ) : ℝ)) =
        14*((B_r^400 : ℕ) : ℝ)/(B_r : ℝ) +
        7*sqrt ((2*Msc F7*B_r^400 : ℕ) : ℝ) := by ring
    linarith only [hterm1,hterm2,hlog_step,hadd_half,heq7]
  obtain ⟨Usf,hUsf_card,hUsf_prop⟩ :=
    sieve_squarefree_pow_uniform F7 hCabs_pos hBmin_le_Br hU_card hU_prop hsq_loss
  refine ⟨Usf,?_,?_⟩
  · calc y_r/(log x)^7
        ≤ 6*((B_r^400 : ℕ) : ℝ)/(log ((B_r^400 : ℕ) : ℝ))^7 :=
          div_le_div₀ (mul_nonneg (by norm_num) hX_pos.le) hyr_le_6B400 (pow_pos hlogX_pos 7) hlogX7_le
      _ = 6*(((B_r^400 : ℕ) : ℝ)/(log ((B_r^400 : ℕ) : ℝ))^7) := by ring
      _ ≤ 6*((2*C_abs)*(Usf.card : ℝ)) := mul_le_mul_of_nonneg_left hUsf_card (by norm_num)
      _ = (12*C_abs)*(Usf.card : ℝ) := by ring
  · intro t ht
    obtain ⟨hgt,hle,hparts,hsum27⟩ := hUsf_prop t ht
    have ht_le_yr : (t : ℝ)≤ y_r := by
      have h1 : (t : ℝ)≤ 2*((B_r^400 : ℕ) : ℝ) := by exact_mod_cast hle
      exact h1.trans h2B400_le
    exact ⟨hgt,ht_le_yr,hparts,hsum27⟩

set_option maxHeartbeats 1200000 in
lemma hildebrand_sieve_for_tuple
    {a q r : Fin 7 → ℕ} {x C_om K_H C2 C3 C4 C5 : ℝ}
    (hmono : StrictMono a) (ha_pos : ∀ i,0< a i)
    (hCom_pos : 0< C_om) (hKH_pos : 0< K_H)
    (hC2_pos : 0< C2) (hC3_pos : 0< C3) (hC4_pos : 0< C4) (hC5_pos : 0< C5)
    (hCom : ∀ (F7 : Form7) (d : ℕ),Squarefree d → (omegaD F7 d : ℝ)≤ C_om*(d : ℝ)^((1 : ℝ)/100))
    (hH_exp : ∀ (F7 : Form7) (Sbad : Finset ℕ),
      (∀ p ∈ Sbad,p.Prime) → Nat.primesLE 60 ⊆ Sbad →
      (∀ p : ℕ,p.Prime → p ∉ Sbad → omegaP F7 p=7) →
      let CE := ∑' d : ℕ,cArith F7 d
      let CP := CE/((Nat.factorial 7 : ℕ) : ℝ)
      let W := ∑' d : ℕ,|cArith F7 d| * (d : ℝ)^((1 : ℝ)/4)
      let M0 := K_H*W+1
      let cS := ∏ p ∈ Sbad,((1+aArith F7 p)*(1 - 1/(p : ℝ))^7)
      let M_S := ∏ p ∈ Sbad,∑ k ∈ Finset.range 9,|cArith F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)
      0< CP ∧ 0< M0 ∧
      cS/((Nat.factorial 7 : ℕ) : ℝ)≤ CP ∧
      CP≤ cS*C_exp_tail/((Nat.factorial 7 : ℕ) : ℝ) ∧
      W≤ M_S*C_exp_tail ∧
      ∀ u : ℕ,2≤ u → |Hsum F7 u - CP*(log u)^7| ≤ M0*(log u+1)^6)
    (hC2 : ∀ n : ℕ,2≤ n → ∑ p ∈ Nat.primesLE n,(log p)^2/(p : ℝ) ≤
      (1/2)*(log n)^2+C2*(log n+1))
    (hC3 : ∀ n : ℕ,2≤ n → (1/3)*(log n)^3 - C3*(log n+1)^2 ≤
      ∑ p ∈ Nat.primesLE n,(log p)^3/(p : ℝ))
    (hC4 : ∀ a b : ℕ,2≤ a → a≤ b →
      ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,(1 : ℝ)/(p : ℝ) ≤
        log (log b/log a)+C4/log a)
    (hC5 : ∀ a b : ℕ,2≤ a → a≤ b →
      log b - log a - C5 ≤
        ∑ p ∈ Nat.primesLE b \ Nat.primesLE a,log p/(p : ℝ))
    (hm_pos : ∀ i,0< q i*r i)
    (hm_gt : ∀ i,∀ p ∈ (q i*r i).primeFactors,max (a (Fin.last 6)) 10000< p)
    (D : HildebrandData a (fun i => q i*r i))
    (hx_ge : exp 4000≤ x)
    (hMprod_le : ((∏ i : Fin 7,q i*r i : ℕ) : ℝ)≤ x^((7 : ℝ)/200000000))
    (hT_card : (((∏ i : Fin 7,q i*r i).primeFactors.card : ℝ))≤ 20*log (log x))
    (hx_yr : x^((9 : ℝ)/10)≤ x/(2*((Nat.factorial 7*∏ h : Fin 7,(a h)^2 : ℕ) : ℝ) *
      x^((7 : ℝ)/200000000)))
    (hx_Br : 2*x^((1 : ℝ)/1000)+1≤ (x^((9 : ℝ)/10)/2)^((1 : ℝ)/400))
    (hx_Bmin : (6000 : ℝ)+100*(((Nat.factorial 7*∏ h : Fin 7,(a h)^2 : ℕ) : ℝ) *
      x^((7 : ℝ)/200000000))^2≤ x^((1 : ℝ)/1000))
    (hx_logM2 : log (44*((Nat.factorial 7*∏ h : Fin 7,(a h)^2 : ℕ) : ℝ) *
      x^((7 : ℝ)/200000000))≤ ((8 : ℝ)/200000000)*log x)
    (hx_invCP : ((Nat.factorial 7 : ℕ) : ℝ)/cBase (Nat.factorial 7*∏ h : Fin 7,(a h)^2) *
      exp (24*(20*log (log x)+1)^((5 : ℝ)/8))≤ (log x)^((1 : ℝ)/4))
    (hx_M0CP : ((Nat.factorial 7 : ℕ) : ℝ)/cBase (Nat.factorial 7*∏ h : Fin 7,(a h)^2) *
      (K_H*WBase (Nat.factorial 7*∏ h : Fin 7,(a h)^2)*C_exp_tail+1) *
      exp (6024*(20*log (log x)+1)^((5 : ℝ)/8))≤ (log x)^((1 : ℝ)/4))
    (hx_KP0 : KBase (Nat.factorial 7*∏ h : Fin 7,(a h)^2)+189*(20*log (log x)) ≤
      (log x)^((1 : ℝ)/4))
    (hx_logR_M0 : 64*(log x)^((1 : ℝ)/4)≤ (1/10 : ℝ)*log x)
    (hx_Ebin_rest : 64*(200*(28 - 140/9 - J2UbR) +
      200*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
      200*(14*C2+28*C3+7*C4+7*C5+15) +
      2*(7*C4+7*C5+1)+28*7*C2*2+28*8+101) *
      (log x)^((1 : ℝ)/4)≤ ((1/2000 : ℝ)*((1/10 : ℝ)*log x)))
    (hx_Erem : (EremVal C_om (cBase (Nat.factorial 7*∏ h : Fin 7,(a h)^2)*C_exp_tail /
        ((Nat.factorial 7 : ℕ) : ℝ))+1)*((100*56+1 : ℝ)^28) *
      (log x)^((1 : ℝ)/4)≤ (1/800 : ℝ)*x^((1 : ℝ)/1000))
    (hx_sq1 : let C_abs := 400*28*(2 : ℝ)^58 *
        (cBase (Nat.factorial 7*∏ h : Fin 7,(a h)^2)*C_exp_tail/((Nat.factorial 7 : ℕ) : ℝ))
      56*C_abs*(log x)^7≤ x^((1 : ℝ)/1000))
    (hx_sq2 : let C_abs := 400*28*(2 : ℝ)^58 *
        (cBase (Nat.factorial 7*∏ h : Fin 7,(a h)^2)*C_exp_tail/((Nat.factorial 7 : ℕ) : ℝ))
      28*C_abs*(log x)^7 *
        sqrt (44*((Nat.factorial 7*∏ h : Fin 7,(a h)^2 : ℕ) : ℝ) *
          x^((7 : ℝ)/200000000))≤ sqrt (x^((9 : ℝ)/10)/6)) :
    let Ka := Nat.factorial 7*∏ h : Fin 7,(a h)^2
    let C_abs := 400*28*(2 : ℝ)^58*(cBase Ka*C_exp_tail/((Nat.factorial 7 : ℕ) : ℝ))
    let y_r := x/(2*(D.P : ℝ))
    let B_r := ⌊(y_r/2)^((1 : ℝ)/400)⌋₊
    x^((1 : ℝ)/1000)≤ (B_r : ℝ) ∧
    ∃ Usf : Finset ℕ,
      (1/(24*C_abs*(Ka : ℝ)))*(x/(log x)^7) *
        (1/∏ i : Fin 7,((q i*r i : ℕ) : ℝ))≤ (Usf.card : ℝ) ∧
      ∀ t ∈ Usf,B_r^400< t ∧ (t : ℝ)≤ y_r ∧
        (∀ i : Fin 7,1< D.F7.s i*t+D.F7.c i ∧ Squarefree (D.F7.s i*t+D.F7.c i) ∧
          ∀ p ∈ (D.F7.s i*t+D.F7.c i).primeFactors,B_r< p) ∧
        (∑ i : Fin 7,(D.F7.s i*t+D.F7.c i).primeFactors.card)≤ 27 := by
  dsimp only
  let Ka := Nat.factorial 7*∏ h : Fin 7,(a h)^2
  let Mprod := ∏ h : Fin 7,q h*r h
  let T := Mprod.primeFactors
  let Sbad := (Nat.primesLE 60 ∪ Ka.primeFactors) ∪ T
  let C_P_hi := cBase Ka*C_exp_tail/((Nat.factorial 7 : ℕ) : ℝ)
  let C_abs := 400*28*(2 : ℝ)^58*C_P_hi
  let y_r := x/(2*(D.P : ℝ))
  let B_r := ⌊(y_r/2)^((1 : ℝ)/400)⌋₊
  have hfac7_dvd : Nat.factorial 7 ∣ Ka := dvd_mul_right _ _
  have hKa_pos : 0< Ka := Nat.mul_pos (Nat.factorial_pos 7) (prod_pos fun h _ => pow_pos (ha_pos h) 2)
  have hKa_posR : (0 : ℝ)< Ka := by exact_mod_cast hKa_pos
  have hcBase_p : 0< cBase Ka := cBase_pos hfac7_dvd
  have hWBase_p : 0< WBase Ka := WBase_pos Ka
  have hfac7_posR : (0 : ℝ)< ((Nat.factorial 7 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 7)
  have hCP_hi_pos : 0< C_P_hi := div_pos (mul_pos hcBase_p C_exp_tail_pos) hfac7_posR
  have hCabs_pos : 0< C_abs := mul_pos (by norm_num : (0 : ℝ)< 400*28*(2 : ℝ)^58) hCP_hi_pos
  have hx_pos : 0< x := lt_of_lt_of_le (exp_pos 4000) hx_ge
  have hlogx_ge : (4000 : ℝ)≤ log x := by
    rw [← log_exp 4000]; exact log_le_log (exp_pos 4000) hx_ge
  have hlogx_pos : 0< log x := by linarith only [hlogx_ge]
  have hlogx_rpow_ge1 : (1 : ℝ)≤ (log x)^((1 : ℝ)/4) :=
    one_le_rpow (by linarith only [hlogx_ge]) (by norm_num)
  have hP_posR : (0 : ℝ)< D.P := by exact_mod_cast D.hP_pos
  have hP_le : (D.P : ℝ)≤ (Ka : ℝ)*x^((7 : ℝ)/200000000) := by
    rw [D.hP_eq,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hMprod_le hKa_posR.le
  have hyr_ge : x^((9 : ℝ)/10)≤ y_r := by
    refine hx_yr.trans ?_
    dsimp only [y_r]
    apply div_le_div_of_nonneg_left hx_pos.le (mul_pos (by norm_num) hP_posR)
    change 2*(D.P : ℝ)≤ 2*(Ka : ℝ)*x^((7 : ℝ)/200000000)
    linarith only [hP_le]
  have hyr_pos : 0< y_r := lt_of_lt_of_le (rpow_pos_of_pos hx_pos _) hyr_ge
  have hyr_le_x : y_r≤ x := by
    dsimp only [y_r]
    have h2P : (1 : ℝ)≤ 2*(D.P : ℝ) := by
      have : (1 : ℝ)≤ D.P := by exact_mod_cast D.hP_pos
      linarith only [this]
    exact div_le_self hx_pos.le h2P
  have hBr_ge_rpow : x^((1 : ℝ)/1000)≤ (B_r : ℝ) := by
    have h1 : (x^((9 : ℝ)/10)/2)^((1 : ℝ)/400)≤ (y_r/2)^((1 : ℝ)/400) :=
      rpow_le_rpow (div_nonneg (rpow_nonneg hx_pos.le _) (by norm_num))
        (div_le_div_of_nonneg_right hyr_ge (by norm_num)) (by norm_num)
    have hfl : (y_r/2)^((1 : ℝ)/400)< (B_r : ℝ)+1 := Nat.lt_floor_add_one _
    have hx1000_nn : 0≤ x^((1 : ℝ)/1000) := rpow_nonneg hx_pos.le _
    linarith only [hx_Br,h1,hfl,hx1000_nn]
  have hBmin_le_Br : Bmin D.F7≤ B_r := by
    have h1 : (Bmin D.F7 : ℝ)≤ (B_r : ℝ) := by
      calc (Bmin D.F7 : ℝ)≤ (6000 : ℝ)+100*(D.P : ℝ)^2 := by exact_mod_cast D.hBmin_le
        _ ≤ (6000 : ℝ)+100*((Ka : ℝ)*x^((7 : ℝ)/200000000))^2 := by
            have hsq : (D.P : ℝ)^2≤ ((Ka : ℝ)*x^((7 : ℝ)/200000000))^2 :=
              pow_le_pow_left₀ hP_posR.le hP_le 2
            linarith only [hsq]
        _ ≤ x^((1 : ℝ)/1000) := hx_Bmin
        _ ≤ (B_r : ℝ) := hBr_ge_rpow
    exact_mod_cast h1
  have hBr_ge6000 : 6000≤ B_r := (le_max_left _ _).trans hBmin_le_Br
  have hBr_pos : (0 : ℝ)< B_r := by exact_mod_cast (show 0< B_r by omega)
  have hlogR_ge : (1/10 : ℝ)*log x≤ log ((B_r^100 : ℕ) : ℝ) := by
    rw [Nat.cast_pow,log_pow]
    have hlg := log_le_log (rpow_pos_of_pos hx_pos _) hBr_ge_rpow
    rw [log_rpow hx_pos] at hlg
    push_cast; linarith only [hlg]
  have hlogR_pos : 0< log ((B_r^100 : ℕ) : ℝ) := by linarith only [hlogR_ge,hlogx_pos]
  obtain ⟨hS_prime,hS_60,hS_7,hcS_lo,hcS_hi,hMS_hi,hKP0_hi⟩ :=
    hildebrand_Sbad_bounds hmono ha_pos hm_pos hm_gt D
  obtain ⟨hCP_pos_raw,hM0_pos_raw,hCP_lo_cS,hCP_hi_cS,hW_le_MS,hH_raw⟩ :=
    hH_exp D.F7 Sbad hS_prime hS_60 hS_7
  let CE := ∑' d : ℕ,cArith D.F7 d
  let C_P := CE/((Nat.factorial 7 : ℕ) : ℝ)
  let W := ∑' d : ℕ,|cArith D.F7 d| * (d : ℝ)^((1 : ℝ)/4)
  let M0 := K_H*W+1
  have hCP_pos : 0< C_P := hCP_pos_raw
  have hM0_pos : 0< M0 := hM0_pos_raw
  have hH : ∀ u : ℕ,2≤ u → |Hsum D.F7 u - C_P*(log u)^7| ≤ M0*(log u+1)^6 := hH_raw
  have hT_rpow58 : ((T.card : ℝ)+1)^((5 : ℝ)/8)≤ (20*log (log x)+1)^((5 : ℝ)/8) :=
    rpow_le_rpow (add_nonneg (Nat.cast_nonneg _) zero_le_one) (add_le_add hT_card le_rfl) (by norm_num)
  have hx_invCP' : ((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka *
      exp (24*(20*log (log x)+1)^((5 : ℝ)/8))≤ (log x)^((1 : ℝ)/4) := hx_invCP
  have hx_M0CP' : ((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka*(K_H*WBase Ka*C_exp_tail+1) *
      exp (6024*(20*log (log x)+1)^((5 : ℝ)/8))≤ (log x)^((1 : ℝ)/4) := hx_M0CP
  have hx_Erem' : (EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28) *
      (log x)^((1 : ℝ)/4)≤ (1/800 : ℝ)*x^((1 : ℝ)/1000) := hx_Erem
  have hCP_le_hi : C_P≤ C_P_hi := by
    have h1 : (∏ p ∈ Sbad,((1+aArith D.F7 p)*(1 - 1/(p : ℝ))^7))*C_exp_tail /
        ((Nat.factorial 7 : ℕ) : ℝ)≤ C_P_hi := by
      dsimp only [C_P_hi]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcS_hi C_exp_tail_pos.le) hfac7_posR.le
    exact hCP_hi_cS.trans h1
  have hCP_ge_base : cBase Ka*exp (-24*(20*log (log x)+1)^((5 : ℝ)/8)) /
      ((Nat.factorial 7 : ℕ) : ℝ)≤ C_P := by
    have hexp_le : exp (-24*(20*log (log x)+1)^((5 : ℝ)/8)) ≤
        exp (-24*((T.card : ℝ)+1)^((5 : ℝ)/8)) :=
      exp_le_exp.mpr (by linarith only [hT_rpow58])
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hcBase_p.le) hfac7_posR.le).trans
      ((div_le_div_of_nonneg_right hcS_lo hfac7_posR.le).trans hCP_lo_cS)
  have hbase_nn : 0≤ cBase Ka*exp (-24*(20*log (log x)+1)^((5 : ℝ)/8)) /
      ((Nat.factorial 7 : ℕ) : ℝ) :=
    div_nonneg (mul_nonneg hcBase_p.le (exp_pos _).le) hfac7_posR.le
  have hinv_CP_le : 1/C_P≤ (log x)^((1 : ℝ)/4) := by
    rw [div_le_iff₀ hCP_pos]
    have h1 : 1≤ (log x)^((1 : ℝ)/4) *
        (cBase Ka*exp (-24*(20*log (log x)+1)^((5 : ℝ)/8)) /
          ((Nat.factorial 7 : ℕ) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hx_invCP' hbase_nn
      have hcancel : (((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka *
          exp (24*(20*log (log x)+1)^((5 : ℝ)/8))) *
          (cBase Ka*exp (-24*(20*log (log x)+1)^((5 : ℝ)/8)) /
            ((Nat.factorial 7 : ℕ) : ℝ))=1 := by
        have hne1 : ((Nat.factorial 7 : ℕ) : ℝ) ≠ 0 := hfac7_posR.ne'
        have hne2 : cBase Ka ≠ 0 := hcBase_p.ne'
        have hexp1 : exp (24*(20*log (log x)+1)^((5 : ℝ)/8)) *
            exp (-24*(20*log (log x)+1)^((5 : ℝ)/8))=1 := by
          rw [← exp_add]; ring_nf; exact exp_zero
        calc _ = ((((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka)*(cBase Ka/((Nat.factorial 7 : ℕ) : ℝ))) *
              (exp (24*(20*log (log x)+1)^((5 : ℝ)/8)) *
                exp (-24*(20*log (log x)+1)^((5 : ℝ)/8))) := by ring
          _ = 1*1 := by rw [hexp1]; congr 1; field_simp [hne1,hne2]
          _ = 1 := one_mul 1
      rwa [hcancel] at hmul
    exact h1.trans (mul_le_mul_of_nonneg_left hCP_ge_base (rpow_nonneg hlogx_pos.le _))
  have hM0_le_exp : M0≤ (K_H*WBase Ka*C_exp_tail+1) *
      exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) := by
    have hW_hi : W≤ WBase Ka*C_exp_tail *
        exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) := by
      have h1 : exp (6000*((T.card : ℝ)+1)^((5 : ℝ)/8)) ≤
          exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT_rpow58 (by norm_num))
      have hMS_hi' : (∏ p ∈ Sbad,∑ k ∈ Finset.range 9,|cArith D.F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)) ≤
          WBase Ka*exp (6000*((T.card : ℝ)+1)^((5 : ℝ)/8)) := hMS_hi
      calc W≤ (∏ p ∈ Sbad,∑ k ∈ Finset.range 9,|cArith D.F7 (p^k)| * ((p^k : ℕ) : ℝ)^((1 : ℝ)/4)) *
              C_exp_tail := hW_le_MS
        _ ≤ (WBase Ka*exp (6000*((T.card : ℝ)+1)^((5 : ℝ)/8)))*C_exp_tail :=
            mul_le_mul_of_nonneg_right hMS_hi' C_exp_tail_pos.le
        _ = WBase Ka*C_exp_tail*exp (6000*((T.card : ℝ)+1)^((5 : ℝ)/8)) := by ring
        _ ≤ WBase Ka*C_exp_tail*exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hWBase_p.le C_exp_tail_pos.le)
    have hexp_ge1 : (1 : ℝ)≤ exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) :=
      one_le_exp (mul_nonneg (by norm_num) (rpow_nonneg (by
        have hll_nn : 0≤ log (log x) := log_nonneg (by linarith only [hlogx_ge])
        linarith only [hll_nn]) _))
    dsimp only [M0]
    nlinarith only [hKH_pos,hW_hi,hexp_ge1]
  have hM0_div_CP : M0/C_P≤ (log x)^((1 : ℝ)/4) := by
    rw [div_le_iff₀ hCP_pos]
    have h1 : (K_H*WBase Ka*C_exp_tail+1) *
        exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) ≤
        (log x)^((1 : ℝ)/4) *
        (cBase Ka*exp (-24*(20*log (log x)+1)^((5 : ℝ)/8)) /
          ((Nat.factorial 7 : ℕ) : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hx_M0CP' hbase_nn
      have hcancel : (((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka*(K_H*WBase Ka*C_exp_tail+1) *
          exp (6024*(20*log (log x)+1)^((5 : ℝ)/8))) *
          (cBase Ka*exp (-24*(20*log (log x)+1)^((5 : ℝ)/8)) /
            ((Nat.factorial 7 : ℕ) : ℝ)) =
          (K_H*WBase Ka*C_exp_tail+1) *
            exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) := by
        have hne1 : ((Nat.factorial 7 : ℕ) : ℝ) ≠ 0 := hfac7_posR.ne'
        have hne2 : cBase Ka ≠ 0 := hcBase_p.ne'
        have hexp_comb : exp (6024*(20*log (log x)+1)^((5 : ℝ)/8)) *
            exp (-24*(20*log (log x)+1)^((5 : ℝ)/8)) =
            exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) := by
          rw [← exp_add]; congr 1; ring
        calc _ = ((((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka)*(cBase Ka/((Nat.factorial 7 : ℕ) : ℝ))) *
              (K_H*WBase Ka*C_exp_tail+1) *
              (exp (6024*(20*log (log x)+1)^((5 : ℝ)/8)) *
                exp (-24*(20*log (log x)+1)^((5 : ℝ)/8))) := by ring
          _ = 1*(K_H*WBase Ka*C_exp_tail+1) *
              exp (6000*(20*log (log x)+1)^((5 : ℝ)/8)) := by
                rw [hexp_comb]; congr 2; field_simp [hne1,hne2]
          _ = _ := by ring
      rwa [hcancel] at hmul
    exact hM0_le_exp.trans (h1.trans (mul_le_mul_of_nonneg_left hCP_ge_base (rpow_nonneg hlogx_pos.le _)))
  have hKP0_le : KP0constSbad Sbad≤ (log x)^((1 : ℝ)/4) := by
    have h1 : KBase Ka+189*(T.card : ℝ)≤ KBase Ka+189*(20*log (log x)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hT_card (by norm_num))
    exact hKP0_hi.trans (h1.trans hx_KP0)
  have hlogM2_le : log ((2*Msc D.F7 : ℕ) : ℝ)≤ ((8 : ℝ)/200000000)*log x := by
    have hMsc_pos : (0 : ℝ)< ((2*Msc D.F7 : ℕ) : ℝ) := by
      have := Msc_pos D.F7; exact_mod_cast (show 0< 2*Msc D.F7 by omega)
    have hle : ((2*Msc D.F7 : ℕ) : ℝ)≤ 44*(Ka : ℝ)*x^((7 : ℝ)/200000000) := by
      have h1 : ((2*Msc D.F7 : ℕ) : ℝ)≤ 44*(D.P : ℝ) := by
        have := D.hMsc_le; exact_mod_cast (show 2*Msc D.F7≤ 44*D.P by omega)
      nlinarith only [h1,hP_le]
    exact (log_le_log hMsc_pos hle).trans hx_logM2
  have hM0_le_sieve : 64*M0≤ C_P*log ((B_r^100 : ℕ) : ℝ) := by
    have h1 : M0≤ C_P*(log x)^((1 : ℝ)/4) := by rw [mul_comm]; exact (div_le_iff₀ hCP_pos).mp hM0_div_CP
    have h2 : 64*M0≤ C_P*(64*(log x)^((1 : ℝ)/4)) := by linarith only [h1]
    exact h2.trans (mul_le_mul_of_nonneg_left (hx_logR_M0.trans hlogR_ge) hCP_pos.le)
  have hE1_small : (EbinVal D.F7 Sbad C_P M0 C2 C3 C4 C5*2^6+1) /
      log ((B_r^100 : ℕ) : ℝ)≤ (1/800 : ℝ)*C_P := by
    rw [div_le_iff₀ hlogR_pos]
    have hM0_C : M0≤ C_P*(log x)^((1 : ℝ)/4) := by rw [mul_comm]; exact (div_le_iff₀ hCP_pos).mp hM0_div_CP
    have h1_C : (1 : ℝ)≤ C_P*(log x)^((1 : ℝ)/4) := by rw [mul_comm]; exact (div_le_iff₀ hCP_pos).mp hinv_CP_le
    have hCP_rpow : C_P≤ C_P*(log x)^((1 : ℝ)/4) := le_mul_of_one_le_right hCP_pos.le hlogx_rpow_ge1
    have hKP0_C : KP0constSbad Sbad≤ (log x)^((1 : ℝ)/4) := hKP0_le
    have hJ2_nn : 0≤ 28 - 140/9 - J2UbR := J2coeff_pos.le
    have hlu_nn : 0≤ (logUbInt 100 1 : ℝ)/(Dscale : ℝ) := div_nonneg (Nat.cast_nonneg _) (by norm_num [Dscale])
    have hEbin_le : EbinVal D.F7 Sbad C_P M0 C2 C3 C4 C5*2^6+1 ≤
        64*(200*(28 - 140/9 - J2UbR) +
          200*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
          200*(14*C2+28*C3+7*C4+7*C5+15) +
          2*(7*C4+7*C5+1)+28*7*C2*2+28*8+101) *
          (C_P*(log x)^((1 : ℝ)/4)) +
        896*C_P*log ((2*Msc D.F7 : ℕ) : ℝ) := by
      unfold EbinVal
      have ht1 : 100*(2*M0)*(28 - 140/9 - J2UbR) ≤
          200*(28 - 140/9 - J2UbR)*(C_P*(log x)^((1 : ℝ)/4)) := by
        nlinarith only [hM0_C,hJ2_nn]
      have ht2 : 100*(2*M0)*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) ≤
          200*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ)))*(C_P*(log x)^((1 : ℝ)/4)) := by
        nlinarith only [hM0_C,hlu_nn]
      have ht3 : 100*(2*C_P)*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14) ≤
          200*(14*C2+28*C3+7*C4+7*C5+15)*(C_P*(log x)^((1 : ℝ)/4)) := by
        have hA : 14*C2+28*C3+7*C4+7*C5+14 ≤
            (14*C2+28*C3+7*C4+7*C5+14)*(log x)^((1 : ℝ)/4) :=
          le_mul_of_one_le_right (by linarith only [hC2_pos,hC3_pos,hC4_pos,hC5_pos]) hlogx_rpow_ge1
        have hsum : 14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14 ≤
            (14*C2+28*C3+7*C4+7*C5+15)*(log x)^((1 : ℝ)/4) := by
          linarith only [hA,hKP0_C]
        have hm := mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num : (0 : ℝ)≤ 200) hCP_pos.le)
        have heq1 : 100*(2*C_P)*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14) =
            200*C_P*(14*C2+28*C3+7*C4+7*C5+KP0constSbad Sbad+14) := by ring
        have heq2 : 200*C_P*((14*C2+28*C3+7*C4+7*C5+15)*(log x)^((1 : ℝ)/4)) =
            200*(14*C2+28*C3+7*C4+7*C5+15)*(C_P*(log x)^((1 : ℝ)/4)) := by ring
        linarith only [hm,heq1,heq2]
      have ht4 : (2*C_P)*(7*C4+7*C5+1) ≤
          2*(7*C4+7*C5+1)*(C_P*(log x)^((1 : ℝ)/4)) := by
        nlinarith only [hCP_rpow,hC4_pos,hC5_pos]
      have ht5 : 28*7*C2*(2*C_P) ≤
          28*7*C2*2*(C_P*(log x)^((1 : ℝ)/4)) := by
        nlinarith only [hCP_rpow,hC2_pos]
      have ht6 : 28*4*(2*M0)≤ 28*8*(C_P*(log x)^((1 : ℝ)/4)) := by
        linarith only [hM0_C]
      have ht7 : (100 : ℝ)*2^6+1≤ 64*101*(C_P*(log x)^((1 : ℝ)/4)) := by
        linarith only [h1_C]
      linarith only [ht1,ht2,ht3,ht4,ht5,ht6,ht7]
    have hterm_rest : 64*(200*(28 - 140/9 - J2UbR) +
        200*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
        200*(14*C2+28*C3+7*C4+7*C5+15) +
        2*(7*C4+7*C5+1)+28*7*C2*2+28*8+101) *
        (C_P*(log x)^((1 : ℝ)/4)) ≤
        (1/2000 : ℝ)*C_P*log ((B_r^100 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hx_Ebin_rest hCP_pos.le
      have h2 := mul_le_mul_of_nonneg_left hlogR_ge (mul_nonneg (by norm_num : (0 : ℝ)≤ 1/2000) hCP_pos.le)
      have heq1 : C_P*(64*(200*(28 - 140/9 - J2UbR) +
          200*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
          200*(14*C2+28*C3+7*C4+7*C5+15) +
          2*(7*C4+7*C5+1)+28*7*C2*2+28*8+101) *
          (log x)^((1 : ℝ)/4)) =
          64*(200*(28 - 140/9 - J2UbR) +
          200*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
          200*(14*C2+28*C3+7*C4+7*C5+15) +
          2*(7*C4+7*C5+1)+28*7*C2*2+28*8+101) *
          (C_P*(log x)^((1 : ℝ)/4)) := by ring
      have heq2 : C_P*((1/2000 : ℝ)*((1/10 : ℝ)*log x)) =
          (1/2000 : ℝ)*C_P*((1/10 : ℝ)*log x) := by ring
      linarith only [h1,h2,heq1,heq2]
    have hterm_M2 : 896*C_P*log ((2*Msc D.F7 : ℕ) : ℝ) ≤
        (1/2000 : ℝ)*C_P*log ((B_r^100 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlogM2_le (mul_nonneg (by norm_num : (0 : ℝ)≤ 896) hCP_pos.le)
      have h2 : 896*C_P*(((8 : ℝ)/200000000)*log x) ≤
          (1/2000 : ℝ)*C_P*((1/10 : ℝ)*log x) := by
        calc 896*C_P*(((8 : ℝ)/200000000)*log x)
            = ((896 : ℝ)*(8/200000000))*(C_P*log x) := by ring
          _ ≤ ((1/2000 : ℝ)*(1/10))*(C_P*log x) :=
              mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hCP_pos hlogx_pos).le
          _ = (1/2000 : ℝ)*C_P*((1/10 : ℝ)*log x) := by ring
      have h3 := mul_le_mul_of_nonneg_left hlogR_ge (mul_nonneg (by norm_num : (0 : ℝ)≤ 1/2000) hCP_pos.le)
      linarith only [h1,h2,h3]
    linarith only [hEbin_le,hterm_rest,hterm_M2,mul_pos hCP_pos hlogR_pos]
  have hE2_small : (EremVal C_om C_P+1)*(log ((B_r^100 : ℕ) : ℝ)+1)^28 /
      (B_r : ℝ)^16≤ (1/800 : ℝ)*C_P := by
    have hlog28 : (log ((B_r^100 : ℕ) : ℝ)+1)^28 ≤
        ((100*56+1 : ℝ)^28)*(B_r : ℝ)^((1 : ℝ)/2) := by
      have hlogB : log (B_r : ℝ)≤ 56*(B_r : ℝ)^((1 : ℝ)/56) := by
        have h := log_le_sub_one_of_pos (rpow_pos_of_pos hBr_pos (1/56))
        rw [log_rpow hBr_pos] at h; linarith only [h]
      have hB_rpow_ge1 : (1 : ℝ)≤ (B_r : ℝ)^((1 : ℝ)/56) :=
        one_le_rpow (by exact_mod_cast (show 1≤ B_r by omega)) (by norm_num)
      have hR : log ((B_r^100 : ℕ) : ℝ)+1≤ (100*56+1)*(B_r : ℝ)^((1 : ℝ)/56) := by
        rw [Nat.cast_pow,log_pow]; push_cast; nlinarith only [hlogB,hB_rpow_ge1]
      calc (log ((B_r^100 : ℕ) : ℝ)+1)^28
          ≤ ((100*56+1)*(B_r : ℝ)^((1 : ℝ)/56))^28 :=
            pow_le_pow_left₀ (by linarith only [hlogR_pos]) hR 28
        _ = (100*56+1)^28*((B_r : ℝ)^((1 : ℝ)/56))^28 := mul_pow _ _ _
        _ = (100*56+1)^28*(B_r : ℝ)^((1 : ℝ)/2) := by
            congr 1; rw [← rpow_natCast,← rpow_mul hBr_pos.le]; norm_num
    have hB15 : (B_r : ℝ)^((1 : ℝ)/2)*(B_r : ℝ)≤ (B_r : ℝ)^(16 : ℕ) := by
      have hB1' : (1 : ℝ)≤ B_r := by exact_mod_cast (show 1≤ B_r by omega)
      have hsq : (B_r : ℝ)^((1 : ℝ)/2)≤ (B_r : ℝ) := by
        simpa [rpow_one] using rpow_le_rpow_of_exponent_le hB1' (by norm_num : (1 : ℝ)/2≤ 1)
      have h2 : (B_r : ℝ)*(B_r : ℝ)≤ (B_r : ℝ)^(16 : ℕ) := by
        simpa [sq] using pow_le_pow_right₀ hB1' (show 2≤ 16 by norm_num)
      nlinarith only [hsq,h2,hBr_pos]
    have hErem_le : EremVal C_om C_P+1≤ EremVal C_om C_P_hi+1 := by
      unfold EremVal
      have h4 : (2*C_P+1)^4≤ (2*C_P_hi+1)^4 :=
        pow_le_pow_left₀ (by linarith only [hCP_pos]) (by linarith only [hCP_le_hi]) 4
      nlinarith only [hCom_pos,h4]
    have hErem_pos : 0< EremVal C_om C_P_hi+1 := by
      unfold EremVal
      have h1 : 0≤ 58*C_om*(2*C_P_hi+1)^4 :=
        mul_nonneg (mul_nonneg (by norm_num) hCom_pos.le) (pow_nonneg (by linarith only [hCP_hi_pos]) 4)
      linarith only [h1]
    have hErem_nn : 0≤ EremVal C_om C_P+1 := by
      unfold EremVal
      have h1 : 0≤ 58*C_om*(2*C_P+1)^4 :=
        mul_nonneg (mul_nonneg (by norm_num) hCom_pos.le) (pow_nonneg (by linarith only [hCP_pos]) 4)
      linarith only [h1]
    have hC28_pos : (0 : ℝ)< (100*56+1 : ℝ)^28 := pow_pos (by norm_num) 28
    calc (EremVal C_om C_P+1)*(log ((B_r^100 : ℕ) : ℝ)+1)^28/(B_r : ℝ)^16
        ≤ (EremVal C_om C_P_hi+1)*(((100*56+1 : ℝ)^28)*(B_r : ℝ)^((1 : ℝ)/2)) /
            ((B_r : ℝ)^((1 : ℝ)/2)*(B_r : ℝ)) :=
          div_le_div₀ (mul_nonneg hErem_pos.le (mul_nonneg hC28_pos.le (rpow_nonneg hBr_pos.le _)))
            (mul_le_mul hErem_le hlog28 (pow_nonneg (by linarith only [hlogR_pos]) 28) hErem_pos.le)
            (mul_pos (rpow_pos_of_pos hBr_pos _) hBr_pos) hB15
      _ = (EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28)/(B_r : ℝ) := by
          have hrp : (B_r : ℝ)^((1 : ℝ)/2) ≠ 0 := (rpow_pos_of_pos hBr_pos _).ne'
          field_simp
      _ ≤ (EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28)/x^((1 : ℝ)/1000) :=
          div_le_div_of_nonneg_left (mul_nonneg hErem_pos.le hC28_pos.le) (rpow_pos_of_pos hx_pos _) hBr_ge_rpow
      _ ≤ (1/800 : ℝ)*C_P := by
          rw [div_le_iff₀ (rpow_pos_of_pos hx_pos _)]
          have h1 : (1 : ℝ)≤ C_P*(log x)^((1 : ℝ)/4) := by rw [mul_comm]; exact (div_le_iff₀ hCP_pos).mp hinv_CP_le
          have hmul := mul_le_mul_of_nonneg_left hx_Erem' hCP_pos.le
          have h2 : (EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28)*1 ≤
              (EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28)*(C_P*(log x)^((1 : ℝ)/4)) :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hErem_pos.le hC28_pos.le)
          have heq1 : C_P*((EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28)*(log x)^((1 : ℝ)/4)) =
              (EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28)*(C_P*(log x)^((1 : ℝ)/4)) := by ring
          have heq2 : C_P*((1/800 : ℝ)*x^((1 : ℝ)/1000)) =
              (1/800 : ℝ)*C_P*x^((1 : ℝ)/1000) := by ring
          linarith only [hmul,h2,heq1,heq2]
  obtain ⟨U,hU_card_raw,hU_prop⟩ := quantitative_sieve_pow_uniform D.F7 Sbad hS_prime hS_7
    hCom_pos hCP_pos hM0_pos hC2_pos hC3_pos hC4_pos hC5_pos
    (hCom D.F7) hH hC2 hC3 hC4 hC5 hBmin_le_Br hM0_le_sieve hE1_small hE2_small
  have hU_card : ((B_r^400 : ℕ) : ℝ)/(log ((B_r^400 : ℕ) : ℝ))^7 ≤
      C_abs*(U.card : ℝ) := by
    refine hU_card_raw.trans ?_
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    dsimp only [C_abs]
    exact mul_le_mul_of_nonneg_left hCP_le_hi (by norm_num)
  have h2Msc_le : ((2*Msc D.F7 : ℕ) : ℝ)≤ 44*(Ka : ℝ)*x^((7 : ℝ)/200000000) := by
    have h1 : ((2*Msc D.F7 : ℕ) : ℝ)≤ 44*(D.P : ℝ) := by
      have := D.hMsc_le; exact_mod_cast (show 2*Msc D.F7≤ 44*D.P by omega)
    nlinarith only [h1,hP_le]
  obtain ⟨Usf,hstep1,hUsf_prop⟩ := hildebrand_sieve_squarefree_finish D.F7
    hx_pos hlogx_pos hyr_pos hyr_le_x hyr_ge hCabs_pos rfl hBr_ge_rpow hBmin_le_Br
    h2Msc_le hx_sq1 hx_sq2 hU_card hU_prop
  refine ⟨hBr_ge_rpow,Usf,?_,hUsf_prop⟩
  have hyr_eq : y_r/(log x)^7 =
      (1/(2*(Ka : ℝ)))*(x/(log x)^7)*(1/∏ i : Fin 7,((q i*r i : ℕ) : ℝ)) := by
    dsimp only [y_r]
    have hP_eq' : D.P=Ka*∏ i : Fin 7,q i*r i := D.hP_eq
    rw [hP_eq',Nat.cast_mul,Nat.cast_prod]
    have hMne : (∏ i : Fin 7,((q i*r i : ℕ) : ℝ)) ≠ 0 :=
      (prod_pos fun i _ => by exact_mod_cast hm_pos i).ne'
    field_simp [hKa_posR.ne',hMne,(pow_pos hlogx_pos 7).ne']
  rw [hyr_eq] at hstep1
  have hdiv := div_le_div_of_nonneg_right hstep1 (mul_nonneg (by norm_num : (0 : ℝ)≤ 12) hCabs_pos.le)
  have hrhs : (12*C_abs)*(Usf.card : ℝ)/(12*C_abs)=(Usf.card : ℝ) := by
    field_simp [hCabs_pos.ne']
  have hlhs : (1/(2*(Ka : ℝ)))*(x/(log x)^7) *
      (1/∏ i : Fin 7,((q i*r i : ℕ) : ℝ))/(12*C_abs) =
      (1/(24*C_abs*(Ka : ℝ)))*(x/(log x)^7) *
      (1/∏ i : Fin 7,((q i*r i : ℕ) : ℝ)) := by ring
  change (1/(24*C_abs*(Ka : ℝ)))*(x/(log x)^7) *
    (1/∏ i : Fin 7,((q i*r i : ℕ) : ℝ))≤ (Usf.card : ℝ)
  linarith only [hdiv,hlhs,hrhs]

set_option maxHeartbeats 1600000 in
theorem erdos_946_hildebrand_main :
    (fun x => x/(x.log.log)^3) =O[atTop] Erdos946.erdos946Count := by
  classical
  obtain ⟨a,hmono,ha_pos,hkey⟩ := HeathBrownSeven.seven
  let Ka : ℕ := Nat.factorial 7*∏ h : Fin 7,(a h)^2
  have hKa_pos : 0< Ka :=
    Nat.mul_pos (Nat.factorial_pos 7) (prod_pos fun h _ => pow_pos (ha_pos h) 2)
  have hKa_posR : (0 : ℝ)< Ka := by exact_mod_cast hKa_pos
  have hfac7_dvd : Nat.factorial 7 ∣ Ka := dvd_mul_right _ _
  have ha_top : ∀ i : Fin 7,a i≤ a (Fin.last 6) := fun i => hmono.monotone (Fin.le_last i)
  let z : ℕ := max (a (Fin.last 6)) 10000
  let pq : Fin 7 → ℕ := fun i => Nat.nth Nat.Prime (z+i.val+1)
  have hpq_prime : ∀ i,(pq i).Prime := fun i =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hpq_inj : Function.Injective pq := by
    intro i j heq
    have h := Nat.nth_injective Nat.infinite_setOfPred_prime heq
    exact Fin.ext (by omega)
  have hpq_mono : StrictMono pq := by
    intro i j hij
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have hpq_gt_z : ∀ i,z< pq i := by
    intro i
    have h : z+i.val+1≤ pq i :=
      Nat.le_nth (fun hf => (Nat.infinite_setOfPred_prime hf).elim)
    omega
  let D_sigma : ℕ := ∏ h : Fin 7,σ 0 (a h)
  have hsig_pos : ∀ i,0< σ 0 (a i) := fun i => ArithmeticFunction.sigma_pos 0 (a i) (ha_pos i).ne'
  have hD_pos : 0< D_sigma := prod_pos fun h _ => hsig_pos h
  have hsig_dvd_D : ∀ i,σ 0 (a i) ∣ D_sigma := fun i =>
    Finset.dvd_prod_of_mem (fun h : Fin 7 => σ 0 (a h)) (mem_univ i)
  let q : Fin 7 → ℕ := fun i => (pq i)^(D_sigma/σ 0 (a i) - 1)
  have hq_pos : ∀ i,0< q i := fun i => pow_pos (hpq_prime i).pos _
  have hD_bal : ∀ i,σ 0 (a i)*σ 0 (q i)=D_sigma := by
    intro i
    have hq_sig : σ 0 (q i)=D_sigma/σ 0 (a i) := by
      dsimp only [q]
      rw [ArithmeticFunction.sigma_zero_apply_prime_pow (hpq_prime i)]
      have hge1 : 1≤ D_sigma/σ 0 (a i) :=
        Nat.div_pos (Nat.le_of_dvd hD_pos (hsig_dvd_D i)) (hsig_pos i)
      omega
    rw [hq_sig]
    exact Nat.mul_div_cancel' (hsig_dvd_D i)
  have hq_pf : ∀ i,(q i).primeFactors ⊆ {pq i} := fun i p hp => by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have heq := (Nat.prime_dvd_prime_iff_eq hprime (hpq_prime i)).mp (hprime.dvd_of_dvd_pow hdvd)
    exact mem_singleton.mpr heq
  have hq_cop : ∀ i j : Fin 7,i ≠ j → Nat.Coprime (q i) (q j) := fun i j hij =>
    (((Nat.coprime_primes (hpq_prime i) (hpq_prime j)).mpr (fun h => hij (hpq_inj h))).pow_left _).pow_right _
  let z' : ℕ := pq (Fin.last 6)
  have hz'_gt_z : z< z' := hpq_gt_z (Fin.last 6)
  have hz'_ge10000 : 10000≤ z' := by dsimp only [z] at hz'_gt_z; omega
  have hpq_le_z' : ∀ i,pq i≤ z' := fun i => hpq_mono.monotone (Fin.le_last i)
  let Qmax : ℕ := Finset.univ.sup q
  have hq_le_Qmax : ∀ i,q i≤ Qmax := fun i => le_sup (f := q) (mem_univ i)
  have hQmax_pos : 0< Qmax := lt_of_lt_of_le (hq_pos 0) (hq_le_Qmax 0)
  have hQmax_posR : (0 : ℝ)< Qmax := Nat.cast_pos.mpr hQmax_pos
  let Qprod : ℕ := ∏ i : Fin 7,q i
  have hQprod_pos : 0< Qprod := prod_pos fun i _ => hq_pos i
  have hQprod_posR : (0 : ℝ)< Qprod := Nat.cast_pos.mpr hQprod_pos
  obtain ⟨C_om,hCom_pos,hCom⟩ := omegaD_le_const_rpow_uniform
  obtain ⟨K_H,hKH_pos,hH_exp⟩ := Hsum_asymp_explicit
  obtain ⟨C1,hC1_pos,hC1⟩ := mertens_first
  obtain ⟨C2,hC2_pos,hC2⟩ := sum_log_sq_div_p_le
  obtain ⟨C3,hC3_pos,hC3⟩ := sum_log_cube_div_p_ge
  obtain ⟨C4,hC4_pos,hC4⟩ := sum_inv_p_Ioc_le
  obtain ⟨C4_ge,hC4ge_pos,hC4_ge⟩ := sum_inv_p_Ioc_ge
  obtain ⟨C5,hC5_pos,hC5⟩ := sum_log_div_p_Ioc_ge
  let C_P_hi : ℝ := cBase Ka*C_exp_tail/((Nat.factorial 7 : ℕ) : ℝ)
  have hfac7_posR : (0 : ℝ)< ((Nat.factorial 7 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos 7)
  have hCP_hi_pos : 0< C_P_hi := div_pos (mul_pos (cBase_pos hfac7_dvd) C_exp_tail_pos) hfac7_posR
  let C_abs : ℝ := 400*28*(2 : ℝ)^58*C_P_hi
  have hCabs_pos : 0< C_abs := mul_pos (by norm_num : (0 : ℝ)< 400*28*(2 : ℝ)^58) hCP_hi_pos
  let δ : ℝ := 1/200000000
  let C_L_lo : ℝ := log (4/δ)+log (log (z' : ℝ))+C4_ge/log (z' : ℝ)
  let c_eL : ℝ := exp (-C_L_lo)
  have hc_eL_pos : 0< c_eL := exp_pos _
  let c_final : ℝ := (1/(24*C_abs*(Ka : ℝ))) *
    ((1/(Qprod : ℝ))*((1/4 : ℝ)*(2/45 : ℝ)^7*c_eL^7/8))
  have hc_final_pos : 0< c_final :=
    mul_pos (div_pos one_pos (mul_pos (mul_pos (by norm_num) hCabs_pos) hKa_posR))
      (mul_pos (div_pos one_pos (by exact_mod_cast hQprod_pos))
        (div_pos (mul_pos (by norm_num) (pow_pos hc_eL_pos 7)) (by norm_num)))
  have hlogz'_pos : 0< log (z' : ℝ) := log_pos (by exact_mod_cast (show 1< z' by omega))
  have h_ev1 : ∀ᶠ x : ℝ in atTop,
      exp 4000≤ x ∧
      100≤ log (log x) ∧
      2*(Qmax : ℝ)*((z' : ℝ)+10)^3≤ x^δ ∧
      (4 : ℝ)*(Qmax : ℝ)≤ x^(δ/4) ∧
      log (4*(Qmax : ℝ))≤ (δ/12)*log x ∧
      2*C1≤ (δ/4)*log x ∧
      16+C_L_lo≤ log (log x) ∧
      C4/log (z' : ℝ)≤ log (log x) ∧
      (7 : ℝ)≤ log (log x) := by
    have hδ_pos : 0< δ := by dsimp only [δ]; norm_num
    have hlog_atTop : Tendsto log atTop atTop := Real.tendsto_log_atTop
    have hloglog_atTop : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    have hrpow_d : Tendsto (fun x : ℝ => x^δ) atTop atTop := tendsto_rpow_atTop hδ_pos
    have hrpow_d4 : Tendsto (fun x : ℝ => x^(δ/4)) atTop atTop := tendsto_rpow_atTop (div_pos hδ_pos (by norm_num))
    filter_upwards [eventually_ge_atTop (exp 4000),
      hloglog_atTop.eventually_ge_atTop (max 100 (max (16+C_L_lo) (max (C4/log (z' : ℝ)) 7))),
      hrpow_d.eventually_ge_atTop (2*(Qmax : ℝ)*((z' : ℝ)+10)^3),
      hrpow_d4.eventually_ge_atTop (4*(Qmax : ℝ)),
      hlog_atTop.eventually_ge_atTop (max (log (4*(Qmax : ℝ))/(δ/12)) (2*C1/(δ/4)))]
      with x hx1 hx2 hx3 hx4 hx5
    have h12 : log (4*(Qmax : ℝ))≤ (δ/12)*log x := by
      have h := (le_max_left _ _).trans hx5
      rw [div_le_iff₀ (div_pos hδ_pos (by norm_num))] at h
      linarith only [h]
    have hC1' : 2*C1≤ (δ/4)*log x := by
      have h := (le_max_right _ _).trans hx5
      rw [div_le_iff₀ (div_pos hδ_pos (by norm_num))] at h
      linarith only [h]
    exact ⟨hx1,(le_max_left _ _).trans hx2,hx3,hx4,h12,hC1',
      (le_max_left _ _).trans ((le_max_right _ _).trans hx2),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx2)),
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx2))⟩
  have h_ev2 : ∀ᶠ x : ℝ in atTop,
      x^((9 : ℝ)/10)≤ x/(2*(Ka : ℝ)*x^((7 : ℝ)/200000000)) ∧
      2*x^((1 : ℝ)/1000)+1≤ (x^((9 : ℝ)/10)/2)^((1 : ℝ)/400) ∧
      (6000 : ℝ)+100*((Ka : ℝ)*x^((7 : ℝ)/200000000))^2≤ x^((1 : ℝ)/1000) ∧
      x^δ< x^((1 : ℝ)/1000) ∧
      log (44*(Ka : ℝ)*x^((7 : ℝ)/200000000))≤ ((8 : ℝ)/200000000)*log x := by
    have hlog_atTop : Tendsto log atTop atTop := Real.tendsto_log_atTop
    have hr1 : Tendsto (fun x : ℝ => x^((1 : ℝ)/20)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have hr2 : Tendsto (fun x : ℝ => x^((1 : ℝ)/1000)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have hr3 : Tendsto (fun x : ℝ => x^((1 : ℝ)/2000)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop (exp 4000),
      hr1.eventually_ge_atTop (2*(Ka : ℝ)),
      hr2.eventually_ge_atTop (max 24000 (max 1 (4*(2 : ℝ)^((1 : ℝ)/400)))),
      hr3.eventually_ge_atTop (200*(Ka : ℝ)^2),
      hlog_atTop.eventually_ge_atTop (log (44*(Ka : ℝ))*200000000)]
      with x hx0 hx1 hx2 hx3 hx4
    have hx_pos : 0< x := lt_of_lt_of_le (exp_pos 4000) hx0
    have hx1_gt : (1 : ℝ)< x := lt_of_lt_of_le (by linarith only [add_one_le_exp (4000 : ℝ)]) hx0
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hKa_posR) (rpow_pos_of_pos hx_pos _))]
      have hpow : x^((9 : ℝ)/10)*x^((7 : ℝ)/200000000)*x^((1 : ℝ)/20)≤ x := by
        rw [← rpow_add hx_pos,← rpow_add hx_pos]
        simpa [rpow_one] using rpow_le_rpow_of_exponent_le hx1_gt.le (by norm_num :
          (9 : ℝ)/10+7/200000000+1/20≤ 1)
      have hmul := mul_le_mul_of_nonneg_left hx1
        (mul_nonneg (rpow_nonneg hx_pos.le ((9 : ℝ)/10)) (rpow_nonneg hx_pos.le ((7 : ℝ)/200000000)))
      linarith only [hpow,hmul]
    · have hx_1000_ge1 : (1 : ℝ)≤ x^((1 : ℝ)/1000) := (le_max_left _ _).trans ((le_max_right _ _).trans hx2)
      have h4_le : 4*(2 : ℝ)^((1 : ℝ)/400)≤ x^((1 : ℝ)/1000) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hx2)
      have hlhs_le : 2*x^((1 : ℝ)/1000)+1≤ 4*x^((1 : ℝ)/1000) := by linarith only [hx_1000_ge1]
      have hrhs_ge : 4*x^((1 : ℝ)/1000)≤ (x^((9 : ℝ)/10)/2)^((1 : ℝ)/400) := by
        rw [div_rpow (rpow_nonneg hx_pos.le _) (by norm_num),
          le_div_iff₀ (rpow_pos_of_pos (by norm_num) _),← rpow_mul hx_pos.le]
        have hexp : x^((1 : ℝ)/1000)*x^((1 : ℝ)/1000)≤ x^((9 : ℝ)/10*(1/400)) := by
          rw [← rpow_add hx_pos]
          exact rpow_le_rpow_of_exponent_le hx1_gt.le (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left h4_le (rpow_nonneg hx_pos.le ((1 : ℝ)/1000))
        linarith only [hexp,hmul]
      exact hlhs_le.trans hrhs_ge
    · have h6000 : (6000 : ℝ)≤ (1/2 : ℝ)*x^((1 : ℝ)/1000) := by
        have h := (le_max_left _ _).trans hx2; linarith only [h]
      have h100 : 100*((Ka : ℝ)*x^((7 : ℝ)/200000000))^2≤ (1/2 : ℝ)*x^((1 : ℝ)/1000) := by
        have hsq_x : (x^((7 : ℝ)/200000000))^(2 : ℕ)=x^((14 : ℝ)/200000000) := by
          rw [← rpow_natCast,← rpow_mul hx_pos.le]; norm_num
        have hsq : ((Ka : ℝ)*x^((7 : ℝ)/200000000))^2=(Ka : ℝ)^2*x^((14 : ℝ)/200000000) := by
          rw [mul_pow,hsq_x]
        rw [hsq]
        have hpow : x^((1 : ℝ)/2000)*x^((14 : ℝ)/200000000)≤ x^((1 : ℝ)/1000) := by
          rw [← rpow_add hx_pos]
          exact rpow_le_rpow_of_exponent_le hx1_gt.le (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right hx3 (rpow_nonneg hx_pos.le ((14 : ℝ)/200000000))
        linarith only [hpow,hmul]
      linarith only [h6000,h100]
    · exact rpow_lt_rpow_of_exponent_lt hx1_gt (by dsimp only [δ]; norm_num)
    · rw [log_mul (mul_pos (by norm_num) hKa_posR).ne' (rpow_pos_of_pos hx_pos _).ne',log_rpow hx_pos]
      linarith only [hx4]
  have h_ev3 : ∀ᶠ x : ℝ in atTop,
      ((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka *
        exp (24*(20*log (log x)+1)^((5 : ℝ)/8))≤ (log x)^((1 : ℝ)/4) ∧
      ((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka*(K_H*WBase Ka*C_exp_tail+1) *
        exp (6024*(20*log (log x)+1)^((5 : ℝ)/8))≤ (log x)^((1 : ℝ)/4) ∧
      KBase Ka+189*(20*log (log x))≤ (log x)^((1 : ℝ)/4) ∧
      64*(log x)^((1 : ℝ)/4)≤ (1/10 : ℝ)*log x ∧
      64*(200*(28 - 140/9 - J2UbR) +
        200*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
        200*(14*C2+28*C3+7*C4+7*C5+15) +
        2*(7*C4+7*C5+1)+28*7*C2*2+28*8+101) *
        (log x)^((1 : ℝ)/4)≤ ((1/2000 : ℝ)*((1/10 : ℝ)*log x)) ∧
      (EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28) *
        (log x)^((1 : ℝ)/4)≤ (1/800 : ℝ)*x^((1 : ℝ)/1000) ∧
      56*C_abs*(log x)^7≤ x^((1 : ℝ)/1000) ∧
      28*C_abs*(log x)^7*sqrt (44*(Ka : ℝ)*x^((7 : ℝ)/200000000)) ≤
        sqrt (x^((9 : ℝ)/10)/6) := by
    let M_c1 : ℝ := ((Nat.factorial 7 : ℕ) : ℝ)/cBase Ka
    let M_c2 : ℝ := M_c1*(K_H*WBase Ka*C_exp_tail+1)
    let M_ebin : ℝ := 64*(200*(28 - 140/9 - J2UbR) +
      200*(7*(1+(logUbInt 100 1 : ℝ)/(Dscale : ℝ))) +
      200*(14*C2+28*C3+7*C4+7*C5+15) +
      2*(7*C4+7*C5+1)+28*7*C2*2+28*8+101)
    let M_erem : ℝ := (EremVal C_om C_P_hi+1)*((100*56+1 : ℝ)^28)
    obtain ⟨CL1_18,hCL1_pos,hCL1⟩ := log_pow_le_const_rpow_gen 1 (r := 1/8) (by norm_num)
    obtain ⟨CL7_2000,hCL7a_pos,hCL7a⟩ := log_pow_le_const_rpow_gen 7 (r := 1/2000) (by norm_num)
    obtain ⟨CL1_2000,hCL1a_pos,hCL1a⟩ := log_pow_le_const_rpow_gen 1 (r := 1/2000) (by norm_num)
    have hlog18_atTop : Tendsto (fun x : ℝ => (log x)^((1 : ℝ)/8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
    have hlog34_atTop : Tendsto (fun x : ℝ => (log x)^((3 : ℝ)/4)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
    have hr2000 : Tendsto (fun x : ℝ => x^((1 : ℝ)/2000)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    have hr10 : Tendsto (fun x : ℝ => x^((1 : ℝ)/10)) atTop atTop := tendsto_rpow_atTop (by norm_num)
    filter_upwards [eventually_ge_atTop (exp 4000),
      eventually_exp_rpow_58_le (A := 24) (by norm_num),
      eventually_exp_rpow_58_le (A := 6024) (by norm_num),
      hlog18_atTop.eventually_ge_atTop (max M_c1 (max M_c2 (KBase Ka+3780*CL1_18))),
      hlog34_atTop.eventually_ge_atTop (max 640 (20000*M_ebin)),
      hr2000.eventually_ge_atTop (max (800*M_erem*(CL1_2000+1)) (56*C_abs*CL7_2000)),
      hr10.eventually_ge_atTop (28*C_abs*CL7_2000*sqrt (44*(Ka : ℝ))*sqrt 6)]
      with x hx0 he24 he6024 hlg18 hlg34 hx2000 hx10
    have hx_pos : 0< x := lt_of_lt_of_le (exp_pos 4000) hx0
    have hx1 : (1 : ℝ)≤ x := le_trans (by linarith only [add_one_le_exp (4000 : ℝ)]) hx0
    have hlogx_ge : (4000 : ℝ)≤ log x := by
      rw [← log_exp 4000]; exact log_le_log (exp_pos 4000) hx0
    have hlogx_pos : 0< log x := by linarith only [hlogx_ge]
    have hsplit14 : (log x)^((1 : ℝ)/8)*(log x)^((1 : ℝ)/8) =
        (log x)^((1 : ℝ)/4) := by
      rw [← rpow_add hlogx_pos]; norm_num
    have hsplit1 : (log x)^((3 : ℝ)/4)*(log x)^((1 : ℝ)/4)=log x := by
      rw [← rpow_add hlogx_pos]; norm_num
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · have hMc1 : M_c1≤ (log x)^((1 : ℝ)/8) := (le_max_left _ _).trans hlg18
      calc M_c1*exp (24*(20*log (log x)+1)^((5 : ℝ)/8))
          ≤ (log x)^((1 : ℝ)/8)*(log x)^((1 : ℝ)/8) :=
            mul_le_mul hMc1 he24 (exp_pos _).le (rpow_nonneg hlogx_pos.le _)
        _ = (log x)^((1 : ℝ)/4) := hsplit14
    · have hMc2 : M_c2≤ (log x)^((1 : ℝ)/8) := (le_max_left _ _).trans ((le_max_right _ _).trans hlg18)
      calc M_c2*exp (6024*(20*log (log x)+1)^((5 : ℝ)/8))
          ≤ (log x)^((1 : ℝ)/8)*(log x)^((1 : ℝ)/8) :=
            mul_le_mul hMc2 he6024 (exp_pos _).le (rpow_nonneg hlogx_pos.le _)
        _ = (log x)^((1 : ℝ)/4) := hsplit14
    · have hll := hCL1 (log x) (by linarith only [hlogx_ge])
      simp only [pow_one] at hll
      have hK_le : KBase Ka+3780*CL1_18≤ (log x)^((1 : ℝ)/8) :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hlg18)
      have h18_ge1 : (1 : ℝ)≤ (log x)^((1 : ℝ)/8) :=
        one_le_rpow (by linarith only [hlogx_ge]) (by norm_num)
      calc KBase Ka+189*(20*log (log x))
          ≤ KBase Ka*(log x)^((1 : ℝ)/8) +
              3780*(CL1_18*(log x)^((1 : ℝ)/8)) := by
            have h1 := le_mul_of_one_le_right (KBase_nonneg Ka) h18_ge1
            linarith only [h1,hll]
        _ = (KBase Ka+3780*CL1_18)*(log x)^((1 : ℝ)/8) := by ring
        _ ≤ (log x)^((1 : ℝ)/8)*(log x)^((1 : ℝ)/8) :=
            mul_le_mul_of_nonneg_right hK_le (rpow_nonneg hlogx_pos.le _)
        _ = (log x)^((1 : ℝ)/4) := hsplit14
    · have h640 : (640 : ℝ)≤ (log x)^((3 : ℝ)/4) := (le_max_left _ _).trans hlg34
      have hmul := mul_le_mul_of_nonneg_right h640 (rpow_nonneg hlogx_pos.le ((1 : ℝ)/4))
      linarith only [hmul,hsplit1]
    · change M_ebin*(log x)^((1 : ℝ)/4)≤ (1/2000 : ℝ)*((1/10 : ℝ)*log x)
      have hMe : 20000*M_ebin≤ (log x)^((3 : ℝ)/4) := (le_max_right _ _).trans hlg34
      have hmul := mul_le_mul_of_nonneg_right hMe (rpow_nonneg hlogx_pos.le ((1 : ℝ)/4))
      linarith only [hmul,hsplit1]
    · change M_erem*(log x)^((1 : ℝ)/4)≤ (1/800 : ℝ)*x^((1 : ℝ)/1000)
      have hlog14_le : (log x)^((1 : ℝ)/4)≤ (CL1_2000+1)*x^((1 : ℝ)/2000) := by
        have h1 := hCL1a x hx1; simp only [pow_one] at h1
        have h2 : (log x)^((1 : ℝ)/4)≤ log x := by
          simpa [rpow_one] using rpow_le_rpow_of_exponent_le (by linarith only [hlogx_ge]) (by norm_num : (1 : ℝ)/4≤ 1)
        have h3 : (0 : ℝ)≤ x^((1 : ℝ)/2000) := rpow_nonneg hx_pos.le _
        linarith only [h1,h2,h3]
      have hEr_le : 800*M_erem*(CL1_2000+1)≤ x^((1 : ℝ)/2000) := (le_max_left _ _).trans hx2000
      have hpow : x^((1 : ℝ)/2000)*x^((1 : ℝ)/2000)=x^((1 : ℝ)/1000) := by
        rw [← rpow_add hx_pos]; norm_num
      have hMerem_nn : 0≤ M_erem := by
        dsimp only [M_erem,EremVal]
        exact mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCom_pos.le)
          (pow_nonneg (by linarith only [hCP_hi_pos]) 4)) zero_le_one) zero_le_one)
          (pow_nonneg (by norm_num) 28)
      have hmul := mul_le_mul_of_nonneg_left hlog14_le (mul_nonneg (by norm_num : (0 : ℝ)≤ 800) hMerem_nn)
      rw [← mul_assoc] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hEr_le (rpow_nonneg hx_pos.le ((1 : ℝ)/2000))
      linarith only [hmul,hmul2,hpow]
    · have h7 := hCL7a x hx1
      have h56 : 56*C_abs*CL7_2000≤ x^((1 : ℝ)/2000) := (le_max_right _ _).trans hx2000
      have hpow : x^((1 : ℝ)/2000)*x^((1 : ℝ)/2000)=x^((1 : ℝ)/1000) := by
        rw [← rpow_add hx_pos]; norm_num
      have h1 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (by norm_num : (0 : ℝ)≤ 56) hCabs_pos.le)
      rw [← mul_assoc] at h1
      have h2 := mul_le_mul_of_nonneg_right h56 (rpow_nonneg hx_pos.le ((1 : ℝ)/2000))
      linarith only [h1,h2,hpow]
    · have h7 := hCL7a x hx1
      have hsqrt_x : sqrt (44*(Ka : ℝ)*x^((7 : ℝ)/200000000)) =
          sqrt (44*(Ka : ℝ))*sqrt (x^((7 : ℝ)/200000000)) :=
        sqrt_mul (mul_nonneg (by norm_num) hKa_posR.le) _
      rw [hsqrt_x,sqrt_div (rpow_nonneg hx_pos.le _),le_div_iff₀ (sqrt_pos.mpr (by norm_num))]
      have hsqrt_pow1 : sqrt (x^((7 : ℝ)/200000000))=x^((7 : ℝ)/400000000) := by
        rw [sqrt_eq_rpow,← rpow_mul hx_pos.le]; norm_num
      have hsqrt_pow2 : sqrt (x^((9 : ℝ)/10))=x^((9 : ℝ)/20) := by
        rw [sqrt_eq_rpow,← rpow_mul hx_pos.le]; norm_num
      rw [hsqrt_pow1,hsqrt_pow2]
      have hpow_comb : x^((1 : ℝ)/10)*x^((1 : ℝ)/2000)*x^((7 : ℝ)/400000000) ≤
          x^((9 : ℝ)/20) := by
        rw [← rpow_add hx_pos,← rpow_add hx_pos]
        exact rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      calc 28*C_abs*(log x)^7*(sqrt (44*(Ka : ℝ))*x^((7 : ℝ)/400000000))*sqrt 6
          ≤ 28*C_abs*(CL7_2000*x^((1 : ℝ)/2000)) *
              (sqrt (44*(Ka : ℝ))*x^((7 : ℝ)/400000000))*sqrt 6 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h7 (mul_nonneg (by norm_num) hCabs_pos.le))
                (mul_nonneg (sqrt_nonneg _) (rpow_nonneg hx_pos.le _)))
              (sqrt_nonneg _)
        _ = (28*C_abs*CL7_2000*sqrt (44*(Ka : ℝ))*sqrt 6) *
              (x^((1 : ℝ)/2000)*x^((7 : ℝ)/400000000)) := by ring
        _ ≤ x^((1 : ℝ)/10)*(x^((1 : ℝ)/2000)*x^((7 : ℝ)/400000000)) :=
              mul_le_mul_of_nonneg_right hx10
                (mul_nonneg (rpow_nonneg hx_pos.le _) (rpow_nonneg hx_pos.le _))
        _ = x^((1 : ℝ)/10)*x^((1 : ℝ)/2000)*x^((7 : ℝ)/400000000) := by ring
        _ ≤ x^((9 : ℝ)/20) := hpow_comb
  refine Asymptotics.isBigO_iff.mpr ⟨49/c_final,?_⟩
  filter_upwards [h_ev1,h_ev2,h_ev3] with x hev1 hev2 hev3
  obtain ⟨hx_exp4000,hllx_ge100,hx_z'3,hx_Q4,hlog4Q,h2C1,h16_CL,hC4_ll,h7_ll⟩ := hev1
  obtain ⟨hx_yr,hx_Br,hx_Bmin,hxd_lt_1000,hx_logM2⟩ := hev2
  obtain ⟨hx_invCP,hx_M0CP,hx_KP0,hx_logR_M0,hx_Ebin_rest,hx_Erem,hx_sq1,hx_sq2⟩ := hev3
  have hx_pos : 0< x := lt_of_lt_of_le (exp_pos 4000) hx_exp4000
  have hlogx_ge : (4000 : ℝ)≤ log x := by
    rw [← log_exp 4000]; exact log_le_log (exp_pos 4000) hx_exp4000
  have hlogx_pos : 0< log x := by linarith only [hlogx_ge]
  have hllx_pos : 0< log (log x) := by linarith only [hllx_ge100]
  let X' : ℕ := ⌊x^δ/(Qmax : ℝ)⌋₊
  let Y : ℕ := ⌊(X' : ℝ)^((1 : ℝ)/3)⌋₊
  let P_set : Finset ℕ := Nat.primesLE Y \ Nat.primesLE z'
  have hX'_le : (X' : ℝ)≤ x^δ/(Qmax : ℝ) :=
    Nat.floor_le (div_nonneg (rpow_nonneg hx_pos.le _) hQmax_posR.le)
  have hX'_ge : (1/2 : ℝ)*(x^δ/(Qmax : ℝ))≤ (X' : ℝ) := by
    have hfl : x^δ/(Qmax : ℝ)< (X' : ℝ)+1 := Nat.lt_floor_add_one _
    have hge2 : (2 : ℝ)≤ x^δ/(Qmax : ℝ) := by
      rw [le_div_iff₀ hQmax_posR]
      have h1 : (1 : ℝ)≤ ((z' : ℝ)+10)^3 := by
        have hge : (1 : ℝ)≤ (z' : ℝ)+10 := by linarith only [Nat.cast_nonneg (α := ℝ) z']
        exact one_le_pow₀ hge
      nlinarith only [hx_z'3,hQmax_posR,h1]
    linarith only [hfl,hge2]
  have hY3_le : Y^3≤ X' := by
    have h1 : (Y : ℝ)≤ (X' : ℝ)^((1 : ℝ)/3) := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
    have h2 : ((Y^3 : ℕ) : ℝ)≤ ((X' : ℝ)^((1 : ℝ)/3))^(3 : ℕ) := by
      rw [Nat.cast_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg Y) h1 3
    have h3 : ((X' : ℝ)^((1 : ℝ)/3))^(3 : ℕ)=(X' : ℝ) := by
      rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg X')]; norm_num
    rw [h3] at h2; exact_mod_cast h2
  have hY_ge_z' : z'≤ Y := by
    have h1 : (z' : ℝ)+10≤ (X' : ℝ)^((1 : ℝ)/3) := by
      have hcube : ((z' : ℝ)+10)^3≤ (X' : ℝ) := by
        have hdiv : ((z' : ℝ)+10)^3≤ (1/2 : ℝ)*(x^δ/(Qmax : ℝ)) := by
          rw [mul_div_assoc',le_div_iff₀ hQmax_posR]
          linarith only [hx_z'3]
        exact hdiv.trans hX'_ge
      have hz10_nn : 0≤ (z' : ℝ)+10 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
      calc (z' : ℝ)+10=(((z' : ℝ)+10)^(3 : ℕ))^((1 : ℝ)/3) := by
            rw [← rpow_natCast,← rpow_mul hz10_nn]; norm_num
        _ ≤ (X' : ℝ)^((1 : ℝ)/3) := rpow_le_rpow (pow_nonneg hz10_nn 3) hcube (by norm_num)
    have hfl : (X' : ℝ)^((1 : ℝ)/3)< (Y : ℝ)+1 := Nat.lt_floor_add_one _
    have hle : (z' : ℝ)≤ (Y : ℝ) := by linarith only [h1,hfl]
    exact_mod_cast hle
  have hY2 : 2≤ Y := le_trans (by omega : 2≤ z') hY_ge_z'
  have hY_pos : (0 : ℝ)< Y := by exact_mod_cast (show 0< Y by omega)
  have hhalf_xd_nn : 0≤ (1/2 : ℝ)*(x^δ/(Qmax : ℝ)) :=
    mul_nonneg (by norm_num) (div_nonneg (rpow_nonneg hx_pos.le _) hQmax_posR.le)
  have hY_ge_rpow : (1/2 : ℝ)*((1/2 : ℝ)*(x^δ/(Qmax : ℝ)))^((1 : ℝ)/3)≤ (Y : ℝ) := by
    have h1 : ((1/2 : ℝ)*(x^δ/(Qmax : ℝ)))^((1 : ℝ)/3)≤ (X' : ℝ)^((1 : ℝ)/3) :=
      rpow_le_rpow hhalf_xd_nn hX'_ge (by norm_num)
    have hfl : (X' : ℝ)^((1 : ℝ)/3)< (Y : ℝ)+1 := Nat.lt_floor_add_one _
    have hY_ge2 : (2 : ℝ)≤ (Y : ℝ) := by exact_mod_cast hY2
    linarith only [h1,hfl,hY_ge2]
  have hlogY_ge : (δ/4)*log x≤ log (Y : ℝ) := by
    have hpow_le : (1/4 : ℝ)*(x^δ/(4*(Qmax : ℝ)))≤ (Y : ℝ)^(3 : ℕ) := by
      have h1 : ((1/2 : ℝ)*((1/2 : ℝ)*(x^δ/(Qmax : ℝ)))^((1 : ℝ)/3))^(3 : ℕ)≤ (Y : ℝ)^(3 : ℕ) :=
        pow_le_pow_left₀ (mul_nonneg (by norm_num) (rpow_nonneg hhalf_xd_nn _)) hY_ge_rpow 3
      have hcube_r : (((1/2 : ℝ)*(x^δ/(Qmax : ℝ)))^((1 : ℝ)/3))^(3 : ℕ) =
          (1/2 : ℝ)*(x^δ/(Qmax : ℝ)) := by
        rw [← rpow_natCast,← rpow_mul hhalf_xd_nn]; norm_num
      rw [mul_pow,hcube_r] at h1
      have heq : (1/4 : ℝ)*(x^δ/(4*(Qmax : ℝ))) =
          (1/2 : ℝ)^(3 : ℕ)*((1/2 : ℝ)*(x^δ/(Qmax : ℝ))) := by ring
      rw [heq]; exact h1
    have h4Q_pos : 0< 4*(Qmax : ℝ) := mul_pos (by norm_num) hQmax_posR
    have hdiv_pos : 0< x^δ/(4*(Qmax : ℝ)) := div_pos (rpow_pos_of_pos hx_pos _) h4Q_pos
    have hlg := log_le_log (mul_pos (by norm_num) hdiv_pos) hpow_le
    rw [log_pow,log_mul (by norm_num) hdiv_pos.ne',
      log_div (rpow_pos_of_pos hx_pos _).ne' h4Q_pos.ne',
      log_rpow hx_pos] at hlg
    have hlog14 : -log 4≤ log (1/4 : ℝ) := by
      rw [one_div,log_inv]
    have hlog4_le : log 4≤ log (4*(Qmax : ℝ)) := by
      have h1Q : (1 : ℝ)≤ Qmax := by exact_mod_cast hQmax_pos
      exact log_le_log (by norm_num) (by linarith only [h1Q])
    push_cast at hlg
    dsimp only [δ] at hlog4Q hlg ⊢
    linarith only [hlg,hlog4Q,hlog14,hlog4_le,hlogx_pos]
  have hlogY_le : log (Y : ℝ)≤ log x := by
    have hY_le_x : (Y : ℝ)≤ x := by
      have h1 : (Y : ℝ)≤ (X' : ℝ) := by
        have hY3 := hY3_le
        have hnat : Y≤ Y^3 := Nat.le_self_pow (by decide : 3 ≠ 0) Y
        exact_mod_cast hnat.trans hY3
      have h2 : (X' : ℝ)≤ x^δ := hX'_le.trans (div_le_self (rpow_nonneg hx_pos.le _) (by exact_mod_cast hQmax_pos))
      have h3 : x^δ≤ x := by
        simpa [rpow_one] using rpow_le_rpow_of_exponent_le
          (le_trans (by linarith only [add_one_le_exp (4000 : ℝ)]) hx_exp4000) (by dsimp only [δ]; norm_num : δ≤ 1)
      exact h1.trans (h2.trans h3)
    exact log_le_log hY_pos hY_le_x
  have hlogY_pos : 0< log (Y : ℝ) := by
    have hδ_pos : 0< δ := by dsimp only [δ]; norm_num
    nlinarith only [hlogY_ge,hlogx_pos,hδ_pos]
  let L : ℝ := ∑ p ∈ P_set,(1 : ℝ)/(p : ℝ)
  have hP_prime : ∀ p ∈ P_set,p.Prime := fun p hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
  have hB2 : ∑ p ∈ P_set,(1 : ℝ)/(p : ℝ)^2≤ 1/10000 := by
    have hsub : P_set ⊆ Ioc z' Y := fun p hp => by
      obtain ⟨hpY,hpnot⟩ := Finset.mem_sdiff.mp hp
      have h1 := Nat.mem_primesLE.mp hpY
      have hgt : z'< p := by
        by_contra! hle
        exact hpnot (Nat.mem_primesLE.mpr ⟨hle,h1.2⟩)
      exact mem_Ioc.mpr ⟨hgt,h1.1⟩
    calc ∑ p ∈ P_set,(1 : ℝ)/(p : ℝ)^2
        ≤ ∑ p ∈ Ioc z' Y,(1 : ℝ)/(p : ℝ)^2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => div_nonneg zero_le_one (sq_nonneg _)
      _ ≤ 1/(z' : ℝ) := SquareFactorCount.inverse_square_tail_le z' Y (by omega)
      _ ≤ 1/10000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz'_ge10000)
  have hlog_sum : ∑ p ∈ P_set,log (p : ℝ)/(p : ℝ)≤ (3/2 : ℝ)*log (Y : ℝ) := by
    have h1 : ∑ p ∈ P_set,log (p : ℝ)/(p : ℝ) ≤
        ∑ p ∈ Nat.primesLE Y,log (p : ℝ)/(p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun p hp _ =>
        div_nonneg (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)) (Nat.cast_nonneg p)
    have h2 := (abs_le.mp (hC1 Y (by omega))).2
    linarith only [h1,h2,h2C1,hlogY_ge]
  have hL_ge_ll : log (log x) - C_L_lo≤ L := by
    have h1 := hC4_ge z' Y (by omega) hY_ge_z'
    have hlog_ratio : log (log x) - log (4/δ)≤ log (log (Y : ℝ)) := by
      have hδ_pos : 0< δ := by dsimp only [δ]; norm_num
      have h4d_pos : 0< 4/δ := div_pos (by norm_num) hδ_pos
      have hdiv : log x/(4/δ)≤ log (Y : ℝ) := by
        have heq : log x/(4/δ)=(δ/4)*log x := by field_simp [hδ_pos.ne']
        linarith only [heq,hlogY_ge]
      have hlg := log_le_log (div_pos hlogx_pos h4d_pos) hdiv
      rwa [log_div hlogx_pos.ne' h4d_pos.ne'] at hlg
    rw [log_div hlogY_pos.ne' hlogz'_pos.ne'] at h1
    dsimp only [C_L_lo]
    change log (log x) - (log (4/δ)+log (log (z' : ℝ))+C4_ge/log (z' : ℝ)) ≤
      ∑ p ∈ Nat.primesLE Y \ Nat.primesLE z',(1 : ℝ)/(p : ℝ)
    linarith only [h1,hlog_ratio]
  have hL_ge16 : 16≤ L := by linarith only [hL_ge_ll,h16_CL]
  have hL_le_2ll : L≤ 2*log (log x) := by
    have h1 := hC4 z' Y (by omega) hY_ge_z'
    have h2 : log (log (Y : ℝ)/log (z' : ℝ))≤ log (log x) := by
      rw [log_div hlogY_pos.ne' hlogz'_pos.ne']
      have hll_le : log (log (Y : ℝ))≤ log (log x) := log_le_log hlogY_pos hlogY_le
      have hllz'_nn : 0≤ log (log (z' : ℝ)) := by
        apply log_nonneg
        have h3 : exp 1< 3 := exp_one_lt_d9.trans (by norm_num)
        rw [← log_exp 1]
        exact log_le_log (exp_pos 1) (by
          have h3z : (3 : ℝ)≤ (z' : ℝ) := by exact_mod_cast (show 3≤ z' by omega)
          linarith only [h3,h3z])
      linarith only [hll_le,hllz'_nn]
    change ∑ p ∈ Nat.primesLE Y \ Nat.primesLE z',(1 : ℝ)/(p : ℝ)≤ 2*log (log x)
    linarith only [h1,h2,hC4_ll]
  have hexpL_ge : c_eL*log x≤ exp L := by
    have h1 := exp_le_exp.mpr hL_ge_ll
    rw [exp_sub,exp_log hlogx_pos,div_eq_mul_inv,← exp_neg,mul_comm] at h1
    exact h1
  obtain ⟨Mr,hMr_mass,hMr_prop⟩ :=
    good7_total_mass_ge P_set hP_prime hY2 hY3_le hL_ge16 hB2 hlog_sum
  have hMr_valid : ∀ r ∈ Mr,
      (∀ i,0< q i*r i) ∧
      (∀ i,∀ p ∈ (q i*r i).primeFactors,max (a (Fin.last 6)) 10000< p) ∧
      (∀ i j : Fin 7,i ≠ j → Nat.Coprime (q i*r i) (q j*r j)) ∧
      ((∏ i : Fin 7,q i*r i : ℕ) : ℝ)≤ x^((7 : ℝ)/200000000) ∧
      (((∏ i : Fin 7,q i*r i).primeFactors.card : ℝ))≤ 20*log (log x) ∧
      (∀ i,Nat.Coprime (q i) (r i)) ∧
      (∀ i,((q i*r i : ℕ) : ℝ)≤ x^δ) := by
    intro r hr
    obtain ⟨hri,hrcop,⟨k,hkL,hrcard⟩⟩ := hMr_prop r hr
    have hr_gt_z' : ∀ i,∀ p ∈ (r i).primeFactors,z'< p := by
      intro i p hp
      have hpP : p ∈ P_set := (hri i).2.2.2 hp
      obtain ⟨hpY,hnot⟩ := Finset.mem_sdiff.mp hpP
      have hprime := (Nat.mem_primesLE.mp hpY).2
      by_contra! hle
      exact hnot (Nat.mem_primesLE.mpr ⟨hle,hprime⟩)
    have hq_cop_r : ∀ i j : Fin 7,Nat.Coprime (q i) (r j) := by
      intro i j
      apply Nat.coprime_of_dvd; intro p hp hpq hpr
      have hp_eq : p=pq i := mem_singleton.mp (hq_pf i (Nat.mem_primeFactors.mpr ⟨hp,hpq,(hq_pos i).ne'⟩))
      have hgt := hr_gt_z' j p (Nat.mem_primeFactors.mpr ⟨hp,hpr,(hri j).1.ne'⟩)
      have hle := hpq_le_z' i
      omega
    have hm_le_xd : ∀ i,((q i*r i : ℕ) : ℝ)≤ x^δ := by
      intro i
      have h1 : q i*r i≤ Qmax*X' := Nat.mul_le_mul (hq_le_Qmax i) (hri i).2.1
      calc ((q i*r i : ℕ) : ℝ)≤ (Qmax : ℝ)*(X' : ℝ) := by exact_mod_cast h1
        _ ≤ (Qmax : ℝ)*(x^δ/(Qmax : ℝ)) := mul_le_mul_of_nonneg_left hX'_le (Nat.cast_nonneg _)
        _ = x^δ := mul_div_cancel₀ _ (by exact_mod_cast hQmax_pos.ne')
    refine ⟨fun i => Nat.mul_pos (hq_pos i) (hri i).1,?_,?_,?_,?_,fun i => hq_cop_r i i,hm_le_xd⟩
    · intro i p hp
      rw [Nat.primeFactors_mul (hq_pos i).ne' (hri i).1.ne'] at hp
      rcases mem_union.mp hp with hpq | hpr
      · have hp_eq : p=pq i := mem_singleton.mp (hq_pf i hpq)
        rw [hp_eq]; exact hpq_gt_z i
      · exact hz'_gt_z.trans (hr_gt_z' i p hpr)
    · intro i j hij
      exact ((hq_cop i j hij).mul_right (hq_cop_r i j)).mul_left
        ((hq_cop_r j i).symm.mul_right (hrcop i j hij))
    · calc ((∏ i : Fin 7,q i*r i : ℕ) : ℝ)
          = ∏ i : Fin 7,((q i*r i : ℕ) : ℝ) := Nat.cast_prod _ _
        _ ≤ ∏ _i : Fin 7,x^δ := prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun i _ => hm_le_xd i
        _ = (x^δ)^(7 : ℕ) := by simp
        _ = x^((7 : ℝ)/200000000) := by
            rw [← rpow_natCast,← rpow_mul hx_pos.le]; dsimp only [δ]; congr 1; norm_num
    · have hsub : (∏ i : Fin 7,q i*r i).primeFactors ⊆
          (Finset.univ : Finset (Fin 7)).biUnion (fun i => {pq i} ∪ (r i).primeFactors) := by
        intro p hp
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        rw [hprime.prime.dvd_finsetProd_iff] at hdvd
        obtain ⟨i,_,hi⟩ := hdvd
        refine mem_biUnion.mpr ⟨i,mem_univ i,?_⟩
        rcases hprime.dvd_mul.mp hi with hpq | hpr
        · exact mem_union_left _ (hq_pf i (Nat.mem_primeFactors.mpr ⟨hprime,hpq,(hq_pos i).ne'⟩))
        · exact mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime,hpr,(hri i).1.ne'⟩)
      have hcard_le : (∏ i : Fin 7,q i*r i).primeFactors.card≤ 7+7*k := by
        calc (∏ i : Fin 7,q i*r i).primeFactors.card
            ≤ ((Finset.univ : Finset (Fin 7)).biUnion (fun i => {pq i} ∪ (r i).primeFactors)).card :=
              card_le_card hsub
          _ ≤ ∑ i : Fin 7,({pq i} ∪ (r i).primeFactors).card := card_biUnion_le
          _ ≤ ∑ _i : Fin 7,(1+k) := sum_le_sum fun i _ => by
              have h1 := card_union_le {pq i} (r i).primeFactors
              rw [card_singleton,hrcard i] at h1; exact h1
          _ = 7+7*k := by simp; ring
      have hcardR : ((∏ i : Fin 7,q i*r i).primeFactors.card : ℝ)≤ 7+7*(k : ℝ) := by
        exact_mod_cast hcard_le
      linarith only [hcardR,hkL,hL_le_2ll,h7_ll]
  have hbuild : ∀ r : Fin 7 → ℕ,r ∈ Mr →
      ∃ (D : HildebrandData a (fun i => q i*r i)) (Usf : Finset ℕ),
        let y_r := x/(2*(D.P : ℝ))
        let B_r := ⌊(y_r/2)^((1 : ℝ)/400)⌋₊
        x^((1 : ℝ)/1000)≤ (B_r : ℝ) ∧
        (1/(24*C_abs*(Ka : ℝ)))*(x/(log x)^7) *
          (1/∏ i : Fin 7,((q i*r i : ℕ) : ℝ))≤ (Usf.card : ℝ) ∧
        ∀ t ∈ Usf,B_r^400< t ∧ (t : ℝ)≤ y_r ∧
          (∀ i : Fin 7,1< D.F7.s i*t+D.F7.c i ∧ Squarefree (D.F7.s i*t+D.F7.c i) ∧
            ∀ p ∈ (D.F7.s i*t+D.F7.c i).primeFactors,B_r< p) ∧
          (∑ i : Fin 7,(D.F7.s i*t+D.F7.c i).primeFactors.card)≤ 27 := by
    intro r hr
    obtain ⟨hm_pos,hm_gt,hm_cop,hMp_le,hTc,_,_⟩ := hMr_valid r hr
    have hD_ne := build_hildebrand_data hmono ha_pos (fun i j hij => (hkey i j hij).1) hm_pos hm_gt hm_cop
    let D := Classical.choice hD_ne
    obtain ⟨hBr,Usf,hUsf_card,hUsf_prop⟩ := hildebrand_sieve_for_tuple
      hmono ha_pos hCom_pos hKH_pos hC2_pos hC3_pos hC4_pos hC5_pos
      hCom hH_exp hC2 hC3 hC4 hC5 hm_pos hm_gt D
      hx_exp4000 hMp_le hTc hx_yr hx_Br hx_Bmin hx_logM2 hx_invCP hx_M0CP hx_KP0
      hx_logR_M0 hx_Ebin_rest hx_Erem hx_sq1 hx_sq2
    exact ⟨D,Usf,hBr,hUsf_card,hUsf_prop⟩
  let D_of (r : Mr) : HildebrandData a (fun i => q i*r.1 i) :=
    Classical.choose (hbuild r.1 r.2)
  let Usf_of (r : Mr) : Finset ℕ :=
    Classical.choose (Classical.choose_spec (hbuild r.1 r.2))
  have hspec (r : Mr) := Classical.choose_spec (Classical.choose_spec (hbuild r.1 r.2))
  let V_x : Finset ℕ := (Finset.range (⌊x⌋₊+1)).filter (fun n => σ 0 n=σ 0 (n+1))
  let AllPairs : Finset (Σ _r : Mr,ℕ) := (Finset.univ : Finset Mr).sigma Usf_of
  have hget : ∀ p : AllPairs,
      ∃ i j : Fin 7,i< j ∧
        ((D_of p.1.1).n0+a i+p.1.2*(D_of p.1.1).P)/(a j - a i) ∈ V_x := by
    intro p
    let r := p.1.1
    let t := p.1.2
    have ht : t ∈ Usf_of r := (mem_sigma.mp p.2).2
    let D := D_of r
    obtain ⟨hBr,_,hUsf_prop⟩ := hspec r
    obtain ⟨hgt_B400,ht_le_yr,hparts,hsum27⟩ := hUsf_prop t ht
    obtain ⟨hm_pos,hm_gt,_,_,_,hq_cop_r,hm_le_xd⟩ := hMr_valid r.1 r.2
    obtain ⟨hri,_,⟨k,_,hrcard⟩⟩ := hMr_prop r.1 r.2
    let v : Fin 7 → ℕ := fun i => D.F7.s i*t+D.F7.c i
    have hv_pos : ∀ i,0< v i := fun i => lt_trans Nat.zero_lt_one (hparts i).1
    have hv_card_pos : ∀ i,0< (v i).primeFactors.card := fun i =>
      card_pos.mpr (Nat.nonempty_primeFactors.mpr (hparts i).1)
    obtain ⟨i,j,hij,hcard_eq⟩ := pair (fun i => (v i).primeFactors.card) hv_card_pos hsum27
    have hv_tau : σ 0 (v i)=σ 0 (v j) := by
      rw [square_tau (hparts i).2.1,square_tau (hparts j).2.1,hcard_eq]
    have ha_cop_m : ∀ h : Fin 7,Nat.Coprime (a h) (q h*r.1 h) := by
      intro h
      apply Nat.coprime_of_dvd; intro pr hpr hpa hpm
      have hle : pr≤ a (Fin.last 6) := (Nat.le_of_dvd (ha_pos h) hpa).trans (ha_top h)
      have hgt := hm_gt h pr (Nat.mem_primeFactors.mpr ⟨hpr,hpm,(hm_pos h).ne'⟩)
      have : max (a (Fin.last 6)) 10000 ≥ a (Fin.last 6) := le_max_left _ _
      omega
    have ham_cop_v : ∀ h : Fin 7,Nat.Coprime (a h*(q h*r.1 h)) (v h) := by
      intro h
      apply Nat.coprime_of_dvd; intro pr hpr hpam hpv
      have hp_gt_Br : (⌊(x/(2*(D.P : ℝ))/2)^((1 : ℝ)/400)⌋₊ : ℝ)< (pr : ℝ) :=
        Nat.cast_lt.mpr ((hparts h).2.2 pr (Nat.mem_primeFactors.mpr ⟨hpr,hpv,(hv_pos h).ne'⟩))
      have hp_gt_xd : x^δ< (pr : ℝ) := hxd_lt_1000.trans (hBr.trans_lt hp_gt_Br)
      rcases hpr.dvd_mul.mp hpam with hpa | hpm
      · have hle_z : pr≤ z := by
          have := (Nat.le_of_dvd (ha_pos h) hpa).trans (ha_top h)
          dsimp only [z]; omega
        have hz_le_xd : (z : ℝ)≤ x^δ := by
          have h1 : (z : ℝ)≤ (z' : ℝ)+10 := by exact_mod_cast (show z≤ z'+10 by omega)
          have hz10_nn : (0 : ℝ)≤ (z' : ℝ)+10 := add_nonneg (Nat.cast_nonneg _) (by norm_num)
          have h2 : (z' : ℝ)+10≤ ((z' : ℝ)+10)^3 := by
            have hge1 : (1 : ℝ)≤ (z' : ℝ)+10 := by linarith only [Nat.cast_nonneg (α := ℝ) z']
            calc (z' : ℝ)+10=((z' : ℝ)+10)^1 := (pow_one _).symm
              _ ≤ ((z' : ℝ)+10)^3 := pow_le_pow_right₀ hge1 (by norm_num)
          have h3 : (1 : ℝ)≤ 2*(Qmax : ℝ) := by
            have h1Q : (1 : ℝ)≤ Qmax := by exact_mod_cast hQmax_pos
            linarith only [h1Q]
          have h4 : ((z' : ℝ)+10)^3≤ 2*(Qmax : ℝ)*((z' : ℝ)+10)^3 :=
            le_mul_of_one_le_left (pow_nonneg hz10_nn 3) h3
          linarith only [h1,h2,h4,hx_z'3]
        have hpr_le : (pr : ℝ)≤ (z : ℝ) := by exact_mod_cast hle_z
        linarith only [hp_gt_xd,hz_le_xd,hpr_le]
      · have hpr_le : (pr : ℝ)≤ ((q h*r.1 h : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd (hm_pos h) hpm
        linarith only [hp_gt_xd,hpr_le,hm_le_xd h]
    have htau := hildebrand_adjacent_tau hmono ha_pos hkey hD_pos hD_bal
      (fun h => (hri h).2.2.1) hrcard hq_cop_r ha_cop_m ham_cop_v
      (fun h => D.hform h t) hij hv_tau
    let N := (D.n0+a i+t*D.P)/(a j - a i)
    have hN_le_x : (N : ℝ)≤ x := by
      have h1 : N≤ D.n0+a i+t*D.P := Nat.div_le_self _ _
      have hai_le_P : a i≤ D.P := by
        have h1' : a i ∣ Ka := (dvd_pow_self (a i) (by decide : 2 ≠ 0)).trans
          (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun h : Fin 7 => (a h)^2) (mem_univ i)) _)
        have h2' : a i≤ Ka := Nat.le_of_dvd hKa_pos h1'
        have h3' : Ka≤ D.P := by
          rw [D.hP_eq]
          exact Nat.le_mul_of_pos_right Ka (prod_pos fun h _ => hm_pos h)
        exact h2'.trans h3'
      have ht_ge2 : 2≤ t := by
        have hBr2 : 2≤ ⌊(x/(2*(D.P : ℝ))/2)^((1 : ℝ)/400)⌋₊ := by
          have h2 : ((2 : ℕ) : ℝ)≤ x^((1 : ℝ)/1000) := by
            have h1' : (2 : ℝ)≤ exp 4 := by
              have h4e : (4 : ℝ)+1≤ exp 4 := add_one_le_exp 4
              linarith only [h4e]
            calc ((2 : ℕ) : ℝ)=(2 : ℝ) := by norm_num
              _ ≤ exp 4 := h1'
              _ = (exp 4000)^((1 : ℝ)/1000) := by rw [← exp_mul]; norm_num
              _ ≤ x^((1 : ℝ)/1000) := rpow_le_rpow (exp_pos _).le hx_exp4000 (by norm_num)
          exact Nat.cast_le.mp (h2.trans hBr)
        have hpow_ge2 : 2≤ ⌊(x/(2*(D.P : ℝ))/2)^((1 : ℝ)/400)⌋₊^400 :=
          le_trans hBr2 (Nat.le_self_pow (by decide : 400 ≠ 0) _)
        exact hpow_ge2.trans hgt_B400.le
      have h2_le : D.n0+a i+t*D.P≤ 2*t*D.P := by
        have hlt := D.hn0_lt
        nlinarith only [hlt,hai_le_P,ht_ge2]
      calc (N : ℝ)≤ ((2*t*D.P : ℕ) : ℝ) := by exact_mod_cast h1.trans h2_le
        _ = 2*(t : ℝ)*(D.P : ℝ) := by push_cast; ring
        _ ≤ 2*(x/(2*(D.P : ℝ)))*(D.P : ℝ) := by
            have hP_posR : (0 : ℝ)< D.P := Nat.cast_pos.mpr D.hP_pos
            nlinarith only [ht_le_yr,hP_posR]
        _ = x := by
            have hP_ne : (D.P : ℝ) ≠ 0 := (Nat.cast_pos.mpr D.hP_pos).ne'
            field_simp [hP_ne]
    refine ⟨i,j,hij,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hN_le_x)),htau⟩⟩
  choose I J hIJ hmem using hget
  let map (p : AllPairs) : Fin 7 × Fin 7 × V_x :=
    (I p,J p,⟨((D_of p.1.1).n0+a (I p)+p.1.2*(D_of p.1.1).P)/(a (J p) - a (I p)),hmem p⟩)
  have hinj : Function.Injective map := by
    intro u w heq
    have hi : I u=I w := congrArg Prod.fst heq
    have hj : J u=J w := congrArg (fun z => z.2.1) heq
    have hN : ((D_of u.1.1).n0+a (I u)+u.1.2*(D_of u.1.1).P)/(a (J u) - a (I u)) =
        ((D_of w.1.1).n0+a (I w)+w.1.2*(D_of w.1.1).P)/(a (J w) - a (I w)) :=
      congrArg (fun z => z.2.2.val) heq
    rw [hi,hj] at hN
    let i := I w
    let j := J w
    have hij : i< j := hIJ w
    have hd_pos : 0< a j - a i := Nat.sub_pos_of_lt (hmono hij)
    have hd_ai : a j - a i ∣ a i := by simpa only [(hkey i j hij).1] using Nat.gcd_dvd_left (a i) (a j)
    obtain ⟨hm_pos_u,_,_,_,_,_,hm_le_u⟩ := hMr_valid u.1.1.1 u.1.1.2
    obtain ⟨hm_pos_w,_,_,_,_,_,hm_le_w⟩ := hMr_valid w.1.1.1 w.1.1.2
    obtain ⟨hBr_u,_,hprop_u⟩ := hspec u.1.1
    obtain ⟨hBr_w,_,hprop_w⟩ := hspec w.1.1
    obtain ⟨_,_,hparts_u,_⟩ := hprop_u u.1.2 (mem_sigma.mp u.2).2
    obtain ⟨_,_,hparts_w,_⟩ := hprop_w w.1.2 (mem_sigma.mp w.2).2
    have huniq := hildebrand_unique_r (Bcut := x^δ) ha_pos hq_pos hm_pos_u hm_pos_w
      (fun h => lt_trans Nat.zero_lt_one (hparts_u h).1)
      (fun h => lt_trans Nat.zero_lt_one (hparts_w h).1)
      hm_le_u hm_le_w
      (fun h pr hpr => hxd_lt_1000.trans (hBr_u.trans_lt (Nat.cast_lt.mpr ((hparts_u h).2.2 pr hpr))))
      (fun h pr hpr => hxd_lt_1000.trans (hBr_w.trans_lt (Nat.cast_lt.mpr ((hparts_w h).2.2 pr hpr))))
      (fun h => (D_of u.1.1).hform h u.1.2)
      (fun h => (D_of w.1.1).hform h w.1.2)
      hd_pos hd_ai hN
    have hr_sub : u.1.1=w.1.1 := Subtype.ext huniq.1
    have ht_eq : u.1.2=w.1.2 := by
      have hbase := huniq.2
      rw [hr_sub] at hbase
      have hmul : u.1.2*(D_of w.1.1).P=w.1.2*(D_of w.1.1).P := by omega
      exact Nat.eq_of_mul_eq_mul_right (D_of w.1.1).hP_pos hmul
    apply Subtype.ext
    exact Sigma.ext hr_sub (by simp [ht_eq])
  have hcard_le_49 : (AllPairs.card : ℝ)≤ 49*Erdos946.erdos946Count x := by
    have hnn := Fintype.card_le_of_injective map hinj
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hnn
    change (AllPairs.card : ℝ)≤ 49*(V_x.card : ℝ)
    exact_mod_cast (show AllPairs.card≤ 49*V_x.card by omega)
  have hAll_ge : c_final*(x/(log (log x))^3)≤ (AllPairs.card : ℝ) := by
    have hcard_sum : (AllPairs.card : ℝ)=∑ r : Mr,((Usf_of r).card : ℝ) := by
      dsimp only [AllPairs]
      rw [card_sigma,Nat.cast_sum]
    rw [hcard_sum]
    have hsum1 : (1/(24*C_abs*(Ka : ℝ)))*(x/(log x)^7) *
        (∑ r ∈ Mr,(1 : ℝ)/∏ i : Fin 7,((q i*r i : ℕ) : ℝ)) ≤
        ∑ r : Mr,((Usf_of r).card : ℝ) := by
      rw [← sum_coe_sort Mr (fun r => (1 : ℝ)/∏ i : Fin 7,((q i*r i : ℕ) : ℝ)),Finset.mul_sum]
      exact sum_le_sum fun r _ => (hspec r).2.1
    have hq_fact : ∑ r ∈ Mr,(1 : ℝ)/∏ i : Fin 7,((q i*r i : ℕ) : ℝ) =
        (1/(Qprod : ℝ))*∑ r ∈ Mr,(1 : ℝ)/∏ i : Fin 7,(r i : ℝ) := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun r _ => ?_
      have hprod : ∏ i : Fin 7,((q i*r i : ℕ) : ℝ)=(Qprod : ℝ)*∏ i : Fin 7,(r i : ℝ) := by
        dsimp only [Qprod]
        rw [Nat.cast_prod,← prod_mul_distrib]
        refine prod_congr rfl fun i _ => by push_cast; rfl
      rw [hprod]; ring
    have hmass_ll : ((1/4 : ℝ)*(2/45 : ℝ)^7*c_eL^7/8) *
        ((log x)^7/(log (log x))^3) ≤
        (1/4 : ℝ)*(2/45 : ℝ)^7*(exp L)^7/L^3 := by
      have hnum : (c_eL*log x)^7≤ (exp L)^7 :=
        pow_le_pow_left₀ (mul_nonneg hc_eL_pos.le hlogx_pos.le) hexpL_ge 7
      have hden : L^3≤ (2*log (log x))^3 :=
        pow_le_pow_left₀ (by linarith only [hL_ge16]) hL_le_2ll 3
      have hdiv : (c_eL*log x)^7/(2*log (log x))^3≤ (exp L)^7/L^3 :=
        div_le_div₀ (pow_nonneg (exp_pos _).le 7) hnum (pow_pos (by linarith only [hL_ge16]) 3) hden
      have hrew : ((1/4 : ℝ)*(2/45 : ℝ)^7*c_eL^7/8) *
          ((log x)^7/(log (log x))^3) =
          (1/4 : ℝ)*(2/45 : ℝ)^7*((c_eL*log x)^7/(2*log (log x))^3) := by
        rw [mul_pow,mul_pow]; ring
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hdiv (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) 7) :
        (0 : ℝ)≤ (1/4 : ℝ)*(2/45 : ℝ)^7)
      have heq : (1/4 : ℝ)*(2/45 : ℝ)^7*((exp L)^7/L^3) =
          (1/4 : ℝ)*(2/45 : ℝ)^7*(exp L)^7/L^3 := by ring
      linarith only [hmul,heq]
    have hmass_prod : (1/(Qprod : ℝ))*(((1/4 : ℝ)*(2/45 : ℝ)^7*c_eL^7/8) *
        ((log x)^7/(log (log x))^3)) ≤
        ∑ r ∈ Mr,(1 : ℝ)/∏ i : Fin 7,((q i*r i : ℕ) : ℝ) := by
      rw [hq_fact]
      exact mul_le_mul_of_nonneg_left (hmass_ll.trans hMr_mass) (div_nonneg zero_le_one hQprod_posR.le)
    have hcancel : c_final*(x/(log (log x))^3) =
        (1/(24*C_abs*(Ka : ℝ)))*(x/(log x)^7) *
          ((1/(Qprod : ℝ))*(((1/4 : ℝ)*(2/45 : ℝ)^7*c_eL^7/8) *
            ((log x)^7/(log (log x))^3))) := by
      dsimp only [c_final]
      field_simp [(pow_pos hlogx_pos 7).ne']
    rw [hcancel]
    exact (mul_le_mul_of_nonneg_left hmass_prod
      (mul_nonneg (div_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hCabs_pos.le) hKa_posR.le))
        (div_nonneg hx_pos.le (pow_nonneg hlogx_pos.le 7)))).trans hsum1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hx_pos.le (pow_nonneg hllx_pos.le 3)),
    abs_of_nonneg (show 0≤ Erdos946.erdos946Count x by unfold Erdos946.erdos946Count; exact Nat.cast_nonneg _)]
  have hcomb : c_final*(x/(log (log x))^3)≤ 49*Erdos946.erdos946Count x :=
    hAll_ge.trans hcard_le_49
  have hdiv := div_le_div_of_nonneg_right hcomb hc_final_pos.le
  have hlhs : c_final*(x/(log (log x))^3)/c_final=x/(log (log x))^3 := by
    field_simp [hc_final_pos.ne']
  have hrhs : 49*Erdos946.erdos946Count x/c_final=49/c_final*Erdos946.erdos946Count x := by ring
  linarith only [hdiv,hlhs,hrhs]

end

end Erdos946Hildebrand

theorem OMA.solution : type_of% @Erdos946.erdos_946.variants.hildebrand_lower_bound :=
  Erdos946Hildebrand.erdos_946_hildebrand_main
