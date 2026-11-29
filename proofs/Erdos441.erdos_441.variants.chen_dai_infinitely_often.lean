import FormalConjectures.ErdosProblems.«441»
import Mathlib.NumberTheory.Primorial

/-! Chen and Dai's bounded least-common-multiple construction, with a scaled primorial. -/

open Finset Filter
open scoped BigOperators

namespace OMA.E441

def aq (d : ℕ) : ℕ := 4 * primorial (2*d-1)

theorem bf (d : ℕ) : 0 < aq d := by
  unfold aq
  exact Nat.mul_pos (by decide) (primorial_pos _)

theorem bg {d : ℕ} (hd : 2 ≤ d) : 4*d ≤ aq d := by
  exact Nat.mul_le_mul_left _ ((show d ≤ 2*d-1 by omega).trans le_primorial_self)

theorem bh (d : ℕ) (hd : 2 ≤ d) : aq d ≤ 4^(2*d) := by
  have h := Nat.mul_le_mul_left 4 (primorial_le_four_pow (2*d-1))
  rw [← pow_succ'] at h
  simpa [aq, show 2*d-1+1=2*d by omega] using h

theorem an {p d : ℕ} (hp : p.Prime) (h : p ≤ 2*d-1) :
    p ∣ aq d :=
  dvd_mul_of_dvd_right (hp.dvd_primorial_iff.mpr h) _

def bk : ℕ → ℕ
  | 0 => 2
  | n+1 => bk n + aq (bk n)

theorem ar : StrictMono bk :=
  strictMono_nat_of_lt_succ (fun n => by
    change bk n < bk n + aq (bk n)
    have := bf (bk n)
    omega)

theorem av (n : ℕ) : n+2 ≤ bk n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : bk n < bk (n+1) := ar (Nat.lt_succ_self n)
    change n+1+2 ≤ bk (n+1)
    omega

theorem ba (n : ℕ) : 2 ∣ bk n := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2 ∣ bk n + aq (bk n)
    exact dvd_add ih (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)

def bj (n : ℕ) : ℕ := aq (bk n) - bk n

def bi (n : ℕ) : ℕ := 2 * bj n ^ 2

theorem ao (n : ℕ) : 3*bk n ≤ bj n := by
  have h := bg (show 2 ≤ bk n by have := av n; omega)
  unfold bj
  omega

theorem az (n : ℕ) : 0 < bj n := by
  have h := ao n
  have := av n
  omega

theorem ae (n : ℕ) : bj n + bk n = aq (bk n) := by
  have h := bg (show 2 ≤ bk n by have := av n; omega)
  unfold bj
  omega

theorem au (n : ℕ) : 2 ∣ bj n :=
  Nat.dvd_sub (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) (ba n)

theorem ac {p i n : ℕ} (hp : p.Prime) (hpi : p ≤ 2*bk i-1) (hin : i ≤ n) :
    bk n ≡ bk i [MOD p] := by
  induction n, hin using Nat.le_induction with
  | base => rfl
  | succ n h hmod =>
    have hd := ar.monotone h
    have hdiv := an hp (show p ≤ 2*bk n-1 by omega)
    change bk n + aq (bk n) ≡ bk i [MOD p]
    simpa using hmod.add (Nat.modEq_zero_iff_dvd.mpr hdiv)

theorem ai {p i n : ℕ} (hp : p.Prime) (hpi : p ≤ 2*bk i-1) (hin : i ≤ n) :
    p ∣ bj n + bk i := by
  have hd := ar.monotone hin
  have hdiv := an hp (show p ≤ 2*bk n-1 by omega)
  have hsum : bj n + bk n ≡ 0 [MOD p] :=
    Nat.modEq_zero_iff_dvd.mpr (ae n ▸ hdiv)
  exact Nat.modEq_zero_iff_dvd.mp (((ac hp hpi hin).add_left (bj n)).symm.trans hsum)

theorem aa {a b D N : ℕ} (ha : 0 < a) (hDa : D ∣ a) (hDb : D ∣ b)
    (hprod : a*b ≤ D*N) (hD : 0 < D) : a.lcm b ≤ N := by
  have hG : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hDg : D ≤ a.gcd b := Nat.le_of_dvd hG (Nat.dvd_gcd hDa hDb)
  have h := (Nat.mul_le_mul_left (a.lcm b) hDg).trans
    (show a.lcm b * a.gcd b ≤ N*D by rw [mul_comm (a.lcm b), Nat.gcd_mul_lcm, mul_comm N]; exact hprod)
  exact Nat.le_of_mul_le_mul_right h hD

theorem bc {k a : ℕ} (hk : 0 < k) :
    a ∈ Erdos441.erdosConstruction (2*k^2) ↔
      (1 ≤ a ∧ a ≤ k) ∨ ∃ b, 1 ≤ b ∧ b ≤ k ∧ a = 2*b := by
  simp only [Erdos441.erdosConstruction, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨ha,_⟩,h | ⟨he,h⟩⟩
    · exact Or.inl ⟨ha,by
        by_contra! hbad
        have hp := Nat.pow_lt_pow_left hbad (by decide : (2:ℕ) ≠ 0)
        omega⟩
    · obtain ⟨b,rfl⟩ := he
      refine Or.inr ⟨b,by omega,?_ ,rfl⟩
      by_contra! hb
      have hp := Nat.pow_lt_pow_left hb (by decide : (2:ℕ) ≠ 0)
      simp only [mul_pow] at h
      norm_num at h
      omega
  · rintro (⟨ha,hak⟩ | ⟨b,hb,hbk,rfl⟩)
    · have H := Nat.pow_le_pow_left hak 2
      exact ⟨⟨ha,by nlinarith⟩,Or.inl (Nat.mul_le_mul_left 2 H)⟩
    · have H := Nat.pow_le_pow_left hbk 2
      exact ⟨⟨by omega,by nlinarith⟩,Or.inr ⟨dvd_mul_right _ _,by nlinarith⟩⟩

theorem af {k a : ℕ} (hk : 0 < k) (h : a ∈ Erdos441.erdosConstruction (2*k^2)) :
    ∃ b, 1 ≤ b ∧ b ≤ k ∧ a ∣ 2*b := by
  rcases (bc hk).mp h with ⟨ha,hak⟩ | ⟨b,hb,hbk,rfl⟩
  · exact ⟨a,ha,hak,dvd_mul_left _ _⟩
  · exact ⟨b,hb,hbk,dvd_refl _⟩

theorem ad {a b c d : ℕ} (ha : a ∣ c) (hb : b ∣ d) :
    a.lcm b ∣ c.lcm d :=
  Nat.lcm_dvd (ha.trans (Nat.dvd_lcm_left _ _)) (hb.trans (Nat.dvd_lcm_right _ _))

theorem bb {n a b : ℕ}
    (ha : a ∈ Erdos441.erdosConstruction (bi n))
    (hb : b ∈ Erdos441.erdosConstruction (bi n)) :
    a.lcm b ≤ bi n := by
  obtain ⟨u,_,hu,hua⟩ := af (az n) ha
  obtain ⟨v,_,hv,hvb⟩ := af (az n) hb
  have hpos : 0 < (2*u).lcm (2*v) := Nat.lcm_pos (by positivity) (by positivity)
  apply (Nat.le_of_dvd hpos (ad hua hvb)).trans
  rw [bi,Nat.lcm_mul_left]
  have H := Nat.mul_le_mul hu hv
  exact Nat.mul_le_mul_left _ ((Nat.lcm_le_mul (by omega) (by omega)).trans (by simpa [pow_two] using H))

theorem ay {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    (2*(bj n+bk i)).lcm (2*(bj n+bk j)) ≤ bi n := by
  rw [bi,Nat.lcm_mul_left]
  apply Nat.mul_le_mul_left
  have h₁ := ar.monotone hi
  have h₂ := ar.monotone hj
  have h3 := ao n
  have hsq := Nat.pow_le_pow_left
    (show 3*(bj n+bk n) ≤ 4*bj n by omega) 2
  have hbound : (bj n+bk n)^2 ≤ 2*bj n^2 := by
    simp only [mul_pow] at hsq
    norm_num at hsq
    omega
  refine aa (D := 2) (by have := az n; omega)
    (dvd_add (au n) (ba i)) (dvd_add (au n) (ba j)) ?_ (by decide)
  calc
    _ ≤ (bj n+bk n)^2 := by
      simpa [pow_two] using Nat.mul_le_mul (Nat.add_le_add_left h₁ (bj n))
        (Nat.add_le_add_left h₂ (bj n))
    _ ≤ _ := hbound

theorem aw {n i a : ℕ} (hi : i ≤ n)
    (ha : a ∈ Erdos441.erdosConstruction (bi n)) :
    (2*(bj n+bk i)).lcm a ≤ bi n := by
  obtain ⟨b,hb,hbk,hab⟩ := af (az n) ha
  have hp : 0 < (2*(bj n+bk i)).lcm (2*b) :=
    Nat.lcm_pos (by have := az n; omega) (by omega)
  apply (Nat.le_of_dvd hp (ad (dvd_refl _) hab)).trans
  rw [bi,Nat.lcm_mul_left]
  apply Nat.mul_le_mul_left
  let k := bj n
  let d := bk i
  let j := k-b
  have hj : b+j = k := by omega
  have hd : 2 ≤ d := by have := av i; omega
  have hdk : 3*d ≤ k := (Nat.mul_le_mul_left 3 (ar.monotone hi)).trans (ao n)
  change (k+d).lcm b ≤ k^2
  by_cases hFar : d ≤ j
  · apply (Nat.lcm_le_mul (by omega) (by omega)).trans
    have H : b+d ≤ k := by omega
    have hM := Nat.mul_le_mul_left (k+d) H
    nlinarith
  · obtain ⟨p,hp,hdiv⟩ := (d+j).exists_prime_and_dvd (by omega)
    have hpp : p ≤ 2*d-1 := by
      have h := Nat.le_of_dvd (show 0 < d+j by omega) hdiv
      omega
    have hp₁ : p ∣ k+d := ai hp hpp hi
    have hp₂ : p ∣ b := by
      have h := Nat.dvd_sub hp₁ hdiv
      rwa [show k+d-(d+j)=b by omega] at h
    refine aa (by omega) hp₁ hp₂ ?_ hp.pos
    have H := Nat.mul_le_mul_left (k+d) hbk
    have hp2 : 2 ≤ p := hp.two_le
    have hM := Nat.mul_le_mul_right (k^2) hp2
    have hD : d ≤ k := by omega
    have hP := Nat.mul_le_mul_right k hD
    nlinarith

def bl (n : ℕ) : Finset ℕ :=
  (range (n+1)).image (fun i => 2*(bj n+bk i))

theorem ax (n : ℕ) : (bl n).card = n+1 := by
  unfold bl
  rw [card_image_of_injective,card_range]
  intro i j h
  change 2*(bj n+bk i) = 2*(bj n+bk j) at h
  apply ar.injective
  omega

theorem aj (n : ℕ) : Disjoint (Erdos441.erdosConstruction (bi n)) (bl n) := by
  refine disjoint_left.mpr ?_
  intro a ha hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have hd := av i
  rcases (bc (az n)).mp ha with h | ⟨b,_,hb,he⟩
  · omega
  · omega

theorem ak {n a : ℕ} (ha : a ∈ bl n) : a ∈ Icc 1 (bi n) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hin : i ≤ n := by have := mem_range.mp hi; omega
  have hd := ar.monotone hin
  have hk := ao n
  have hs := av n
  rw [mem_Icc,bi]
  constructor <;> nlinarith

theorem ah (n : ℕ) :
    (Erdos441.erdosConstruction (bi n)).card + (n+1) ≤ Erdos441.g (bi n) := by
  classical
  let B := Erdos441.erdosConstruction (bi n)
  let A := B ∪ bl n
  unfold Erdos441.g
  apply le_csSup ?_ ?_
  · refine ⟨(bi n),?_⟩
    rintro k ⟨S,hS,_,rfl⟩
    have h := card_le_card hS
    simpa using h
  have hc : A.card = B.card+(n+1) := by
    dsimp [A,B]
    rw [card_union_of_disjoint (aj n),ax]
  refine ⟨A,?_,?_,hc⟩
  · intro a ha
    rcases mem_union.mp ha with hb | hx
    · exact (mem_filter.mp hb).1
    · exact ak hx
  · intro a ha b hb
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact bb ha hb
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      rw [Nat.lcm_comm]
      exact aw (Nat.le_of_lt_succ (mem_range.mp hj)) ha
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      exact aw (Nat.le_of_lt_succ (mem_range.mp hi)) hb
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
      exact ay (Nat.le_of_lt_succ (mem_range.mp hi)) (Nat.le_of_lt_succ (mem_range.mp hj))

noncomputable def bm : ℕ → ℝ
  | 0 => 1
  | n+1 => Real.exp (bm n)

theorem al {x : ℝ} {h : ℕ} (hx : x ≤ bm h) :
    ∃ k ≤ h, Real.log^[k] x ≤ 1 := by
  induction h generalizing x with
  | zero => exact ⟨0,le_rfl,hx⟩
  | succ h ih =>
    by_cases xle : x ≤ 1
    · exact ⟨0,Nat.zero_le _,xle⟩
    have xpos : 0 < x := by linarith
    have logle : Real.log x ≤ bm h := (Real.log_le_iff_le_exp xpos).mpr hx
    obtain ⟨k,hk,hw⟩ := ih logle
    exact ⟨k+1,Nat.succ_le_succ hk,by rwa [Function.iterate_succ_apply]⟩

theorem be (d : ℕ) (hd : 2 ≤ d) :
    Real.log (aq d : ℝ) ≤ 4*(d : ℝ)*Real.log 2 := by
  have hpos : 0 < (aq d : ℝ) := by exact_mod_cast bf d
  have h := Real.log_le_log hpos
    (show (aq d : ℝ) ≤ (4 : ℝ)^(2*d : ℕ) by exact_mod_cast bh d hd)
  rw [Real.log_pow, show Real.log 4 = 2*Real.log 2 by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num] at h
  push_cast at h
  nlinarith only [h]

theorem ap : Real.log 12 < 2.6 := by
  rw [show (12 : ℝ) = 8*(3/2) by norm_num,Real.log_mul (by norm_num) (by norm_num),
    show (8 : ℝ)=2^3 by norm_num, Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<3/2 by norm_num)
  linarith only [Real.log_two_lt_d9,h]

theorem ag (n : ℕ) :
    Real.log (6*(bk (n+1) : ℝ)) ≤ 6*(bk n : ℝ) := by
  have hd : 2 ≤ bk n := by have := av n; omega
  have hP := bg hd
  have hle : 6*bk (n+1) ≤ 12*aq (bk n) := by
    change 6*(bk n+aq (bk n)) ≤ _
    omega
  have hpos : (0:ℝ) < 6*(bk (n+1) : ℝ) := by
    have H := av (n+1)
    exact_mod_cast (show 0 < 6*bk (n+1) by omega)
  have h := Real.log_le_log hpos (show 6*(bk (n+1) : ℝ) ≤
    12*(aq (bk n) : ℝ) by exact_mod_cast hle)
  rw [Real.log_mul (x := 12) (y := (aq (bk n) : ℝ))
    (by norm_num) (by exact_mod_cast (bf (bk n)).ne')] at h
  have hlog := be (bk n) hd
  have hd' : (2:ℝ) ≤ bk n := by exact_mod_cast hd
  have hm : 4*(bk n : ℝ)*Real.log 2 ≤ 4*(bk n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (show (0:ℝ) ≤ 4*(bk n : ℝ) by positivity)
  linarith only [h,hlog,ap,hd',hm]

theorem ab (n : ℕ) : 6*(bk n : ℝ) ≤ bm (n+2) := by
  induction n with
  | zero =>
    norm_num [bk,bm]
    apply (Real.log_le_iff_le_exp (by norm_num)).mp
    linarith only [ap, Real.exp_one_gt_d9]
  | succ n ih =>
    change 6*(bk (n+1) : ℝ) ≤ Real.exp (bm (n+2))
    apply (Real.log_le_iff_le_exp ?_).mp ((ag n).trans ih)
    have H := av (n+1)
    exact_mod_cast (show 0 < 6*bk (n+1) by omega)

theorem bd (n : ℕ) : Real.log (bi n : ℝ) ≤ 6*(bk n : ℝ) := by
  have hn : 2 ≤ bk n := by have := av n; omega
  have hnr : (2:ℝ) ≤ bk n := by exact_mod_cast hn
  have hk : 0 < (bj n : ℝ) := by exact_mod_cast az n
  have hle : (bj n : ℝ) ≤ aq (bk n) := by
    exact_mod_cast (Nat.sub_le (aq (bk n)) (bk n))
  have h := (Real.log_le_log hk hle).trans (be (bk n) hn)
  unfold bi
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  norm_num
  have hm : (8*(bk n : ℝ)+1)*Real.log 2 ≤ (8*(bk n : ℝ)+1)*0.7 :=
    mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9]) (by positivity)
  linarith only [h, hm, hnr]

theorem am (n : ℕ) : Real.iteratedLog (bi n : ℝ) ≤ n+3 := by
  have ht : (bi n : ℝ) ≤ bm (n+3) := by
    apply (Real.log_le_iff_le_exp ?_).mp ((bd n).trans (ab n))
    unfold bi
    exact_mod_cast (show 0 < 2*bj n ^ 2 from Nat.mul_pos (by decide) (Nat.pow_pos (az n)))
  obtain ⟨k,hk,hw⟩ := al ht
  exact (Nat.sInf_le hw).trans hk

end OMA.E441

theorem OMA.solution : type_of% @Erdos441.erdos_441.variants.chen_dai_infinitely_often := by
  rw [frequently_atTop]
  intro N
  refine ⟨OMA.E441.bi N,?_ ,?_⟩
  · have h := OMA.E441.ao N
    have hl := OMA.E441.av N
    unfold OMA.E441.bi
    nlinarith
  · have h := OMA.E441.ah N
    have ht := OMA.E441.am N
    omega