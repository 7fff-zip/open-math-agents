import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2
import Mathlib

/-! Removing small prime digit failures uniformly over smooth progressions. -/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2

open Finset
open scoped BigOperators Classical

/-- Primes in one band have disjoint sets of positive multiples up to its largest member. -/
private theorem reciprocal_band (P : Finset ℕ) (T d : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p^(d+1) ≤ T ∧ T < p^(d+2)) :
    (∑ p ∈ P, (1:ℚ)/p) ≤ 2 := by
  classical
  by_cases hP : P.Nonempty
  · let U := P.max' hP
    have hUm : U ∈ P := P.max'_mem hP
    have hU : 0 < U := (hp U hUm).1.pos
    have upper (p : ℕ) (h : p ∈ P) : p ≤ U := P.le_max' p h
    have gap (p : ℕ) (h : p ∈ P) : U < p*p := by
      by_contra! hu
      have lo : p^(d+2) ≤ U^(d+1) := calc
        _ ≤ p^(2*(d+1)) := Nat.pow_le_pow_right (hp p h).1.pos (by omega)
        _ = (p*p)^(d+1) := by rw [pow_mul, pow_two]
        _ ≤ _ := Nat.pow_le_pow_left hu _
      exact (not_lt_of_ge (lo.trans (hp U hUm).2.1)) (hp p h).2.2
    let F := fun p : ℕ => (range U).filter (fun a => p ∣ a+1)
    have dis : (P : Set ℕ).PairwiseDisjoint F := by
      intro p hpin q hqin hne
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨hx, hpx⟩ := mem_filter.mp ha
      have hqx := (mem_filter.mp hb).2
      have hd := Nat.Prime.dvd_mul_of_dvd_ne hne (hp p hpin).1 (hp q hqin).1 hpx hqx
      have lim : p*q ≤ U := (Nat.le_of_dvd (Nat.succ_pos a) hd).trans (by
        have hx' := mem_range.mp hx
        omega)
      rcases le_total p q with h | h
      · exact (not_lt_of_ge ((Nat.mul_le_mul_left p h).trans lim)) (gap p hpin)
      · exact (not_lt_of_ge ((Nat.mul_le_mul_right q h).trans lim)) (gap q hqin)
    have count : (∑ p ∈ P, U/p) ≤ U := calc
      _ = ∑ p ∈ P, (F p).card := Finset.sum_congr rfl (fun p _ => (Nat.card_multiples U p).symm)
      _ = (P.biUnion F).card := (Finset.card_biUnion dis).symm
      _ ≤ (range U).card := Finset.card_le_card (by
        intro a ha
        obtain ⟨p, _, hv⟩ := mem_biUnion.mp ha
        exact (mem_filter.mp hv).1)
      _ = U := card_range U
    have countQ : (∑ p ∈ P, ((U/p:ℕ):ℚ)) ≤ (U:ℚ) := by exact_mod_cast count
    have each (p : ℕ) (h : p ∈ P) : (U:ℚ)*(1/(p:ℚ)) ≤ 2*((U/p:ℕ):ℚ) := by
      have hpos := (hp p h).1.pos
      have qpos : 1 ≤ U/p := (Nat.le_div_iff_mul_le hpos).mpr (by simpa using upper p h)
      have re := Nat.mod_lt U hpos
      have eq := Nat.mod_add_div U p
      have pq : p ≤ p*(U/p) := by simpa using Nat.mul_le_mul_left p qpos
      have ub : U ≤ (2*(U/p))*p := by nlinarith only [re,eq,pq]
      have ubQ : (U:ℚ) ≤ (2*((U/p:ℕ):ℚ))*(p:ℚ) := by exact_mod_cast ub
      rw [←mul_div_assoc, mul_one]
      exact (div_le_iff₀ (by exact_mod_cast hpos)).mpr ubQ
    have weighted : (U:ℚ)*(∑ p ∈ P, (1:ℚ)/p) ≤ (U:ℚ)*2 := calc
      _ = ∑ p ∈ P, (U:ℚ)*(1/(p:ℚ)) := Finset.mul_sum ..
      _ ≤ ∑ p ∈ P, 2*((U/p:ℕ):ℚ) := sum_le_sum each
      _ = 2*(∑ p ∈ P, ((U/p:ℕ):ℚ)) := (Finset.mul_sum ..).symm
      _ ≤ 2*(U:ℚ) := mul_le_mul_of_nonneg_left countQ (by norm_num)
      _ = _ := mul_comm _ _
    exact (mul_le_mul_iff_right₀ (by exact_mod_cast hU : 0 < (U:ℚ))).mp weighted
  · simp [Finset.not_nonempty_iff_eq_empty.mp hP]

private theorem geometric_bound (D n : ℕ) :
    (∑ e ∈ range n, (2/3:ℚ)^(D+e)) ≤ 3*(2/3:ℚ)^D := by
  have aux := geom_sum_mul (2/3:ℚ) n
  have pos : (0:ℚ) ≤ (2/3:ℚ)^n := by positivity
  have lim : (∑ e ∈ range n, (2/3:ℚ)^e) ≤ 3 := by linarith
  simp_rw [pow_add]
  rw [← Finset.mul_sum, mul_comm 3]
  exact mul_le_mul_of_nonneg_left lim (by positivity)

/-- Sum the exceptional indices over primes of comparable digit length, then over digit lengths. -/
private theorem collect_bands (T D n : ℕ) (C : ℚ) (hc : 0 ≤ C)
    (P : ℕ → Finset ℕ) (S : ℕ → Finset ℕ)
    (bands : ∀ e ∈ range n, ∀ p ∈ P e, p.Prime ∧ p^(D+e+1) ≤ T ∧ T < p^(D+e+2))
    (localCount : ∀ e ∈ range n, ∀ p ∈ P e,
      ((S p).card:ℚ) ≤ (C*(2/3:ℚ)^(D+e))*(1/(p:ℚ))) :
    (((range n).biUnion (fun e => (P e).biUnion S)).card:ℚ) ≤ 6*C*(2/3:ℚ)^D := by
  classical
  have oneBand (e : ℕ) (he : e ∈ range n) :
      (((P e).biUnion S).card:ℚ) ≤ (2*C)*(2/3:ℚ)^(D+e) := calc
    _ ≤ ∑ p ∈ P e, ((S p).card:ℚ) := by exact_mod_cast (Finset.card_biUnion_le (s:=P e) (t:=S))
    _ ≤ ∑ p ∈ P e, (C*(2/3:ℚ)^(D+e))*(1/(p:ℚ)) := sum_le_sum (localCount e he)
    _ = (C*(2/3:ℚ)^(D+e))*(∑ p ∈ P e, 1/(p:ℚ)) := (Finset.mul_sum ..).symm
    _ ≤ (C*(2/3:ℚ)^(D+e))*2 :=
      mul_le_mul_of_nonneg_left (reciprocal_band (P e) T (D+e) (bands e he)) (by positivity)
    _ = _ := by ring
  calc
    _ ≤ ∑ e ∈ range n, (((P e).biUnion S).card:ℚ) := by
      exact_mod_cast (Finset.card_biUnion_le (s:=range n) (t:=fun e => (P e).biUnion S))
    _ ≤ ∑ e ∈ range n, (2*C)*(2/3:ℚ)^(D+e) := sum_le_sum oneBand
    _ = (2*C)*(∑ e ∈ range n, (2/3:ℚ)^(D+e)) := (Finset.mul_sum ..).symm
    _ ≤ (2*C)*(3*(2/3:ℚ)^D) := mul_le_mul_of_nonneg_left (geometric_bound D n) (by positivity)
    _ = _ := by ring

/-- Single-prime digit count. In each complete block modulo p^(d+1), the first digit
is fixed by a shift and the next d digits each have at most (p+1)/2 choices. -/
def H1 : Prop :=
  ∀ k M T p d : ℕ, p.Prime → 2 < p → k < p → k+1 < M → ¬ p ∣ M → p^(d+1) ≤ T →
    let S := (range T).filter (fun t =>
      (∃ i ≤ k, p ∣ M*(t+1)-1-i) ∧ ∀ r : ℕ, 2*(((M*(t+1)-1)/p^r)%p) < p)
    (S.card : ℚ) ≤ (2*((k:ℚ)+1)*(T:ℚ)*(2/3:ℚ)^d)*(1/(p:ℚ))

/-- Joint density for the large primes on the given progression. The cutoff exponent
is independent of M. The explicit margin covers every smaller prime at once. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k+1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, 0 < T ∧
      let A := (range T).filter (fun t => ∀ p : ℕ, p.Prime → B < p → T < p^(D+1) →
        ∀ i ≤ k, p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p))
      (((k+1)*(T/B + Nat.sqrt (M*T) + 1) : ℕ):ℚ) +
        12*((k:ℚ)+1)*(T:ℚ)*(2/3:ℚ)^D < (A.card:ℚ)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2.H3 := by
  classical
  intro h1 h2 _ _ _ _ k
  obtain ⟨D,B,hB,hk,rough⟩ := h2 k
  refine ⟨B,hB,hk,?_⟩
  intro M hM smooth
  obtain ⟨T,hT,mass⟩ := rough M hM smooth
  let S (p : ℕ) := (range T).filter (fun t =>
    (∃ i ≤ k, p ∣ M*(t+1)-1-i) ∧ ∀ r : ℕ, 2*(((M*(t+1)-1)/p^r)%p) < p)
  let P (e : ℕ) := (range (T+1)).filter (fun p =>
    B < p ∧ p.Prime ∧ p^(D+e+1) ≤ T ∧ T < p^(D+e+2))
  let E := (range (T+1)).biUnion (fun e => (P e).biUnion S)
  let A := (range T).filter (fun t => ∀ p : ℕ, p.Prime → B < p → T < p^(D+1) →
    ∀ i ≤ k, p ∣ M*(t+1)-1-i → ∃ r : ℕ, p ≤ 2*(((M*(t+1)-1)/p^r)%p))
  have bands : ∀ e ∈ range (T+1), ∀ p ∈ P e, p.Prime ∧ p^(D+e+1) ≤ T ∧ T < p^(D+e+2) := by
    intro e _ p hp
    exact (mem_filter.mp hp).2.2
  have count : ∀ e ∈ range (T+1), ∀ p ∈ P e, ((S p).card:ℚ) ≤
      (2*((k:ℚ)+1)*(T:ℚ)*(2/3:ℚ)^(D+e))*(1/(p:ℚ)) := by
    intro e _ p hp
    obtain ⟨_, hbp, pp, hpow, _⟩ := mem_filter.mp hp
    exact h1 k M T p (D+e) pp (lt_of_le_of_lt hB hbp) (hk.trans hbp) hM
      (fun hd => (not_lt_of_ge (smooth p pp hd)) hbp) hpow
  have err : (E.card:ℚ) ≤ 12*((k:ℚ)+1)*(T:ℚ)*(2/3:ℚ)^D := calc
    _ ≤ 6*(2*((k:ℚ)+1)*(T:ℚ))*(2/3:ℚ)^D :=
      collect_bands T D (T+1) _ (by positivity) P S bands count
    _ = _ := by ring
  let G := A \ E
  refine ⟨T,G,?_,?_,?_⟩
  · intro t ht
    exact (mem_filter.mp (mem_sdiff.mp ht).1).1
  · change (((k+1)*(T/B+Nat.sqrt (M*T)+1):ℕ):ℚ) + _ < (A.card:ℚ) at mass
    have rem : (A.card:ℚ) ≤ (G.card:ℚ)+(E.card:ℚ) := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card (s:=A) (t:=E))
    have ll : (((k+1)*(T/B+Nat.sqrt (M*T)+1):ℕ):ℚ) < (G.card:ℚ) := by linarith
    exact_mod_cast ll
  · intro t ht p pp pb i hi hd
    obtain ⟨hta,hout⟩ := mem_sdiff.mp ht
    obtain ⟨htr,good⟩ := mem_filter.mp hta
    by_cases hlarge : T < p^(D+1)
    · exact good p pp pb hlarge i hi hd
    by_contra miss
    apply hout
    let j := Nat.log p T
    have hD : D+1 ≤ j := Nat.le_log_of_pow_le pp.one_lt (le_of_not_gt hlarge)
    let e := j-(D+1)
    have heq : D+e+1 = j := by dsimp [e]; omega
    have heq' : D+e+2 = j+1 := by omega
    have hle : j ≤ T := Nat.log_le_self p T
    have hin : e ∈ range (T+1) := mem_range.mpr (by dsimp [e]; omega)
    have hlow : p^j ≤ T := Nat.pow_log_le_self p hT.ne'
    have hup : T < p^(j+1) := Nat.lt_pow_succ_log_self pp.one_lt T
    have pT : p ≤ T := calc
      p = p^1 := (pow_one p).symm
      _ ≤ p^j := Nat.pow_le_pow_right pp.pos (by omega)
      _ ≤ T := hlow
    have pin : p ∈ P e := mem_filter.mpr ⟨mem_range.mpr (by omega),pb,pp,
      (by simpa only [heq] using hlow),(by simpa only [heq'] using hup)⟩
    refine mem_biUnion.mpr ⟨e,hin,mem_biUnion.mpr ⟨p,pin,?_⟩⟩
    exact mem_filter.mpr ⟨htr,⟨i,hi,hd⟩,fun r => lt_of_not_ge (fun hc => miss ⟨r,hc⟩)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R2_H3_R2
