import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Index the long-run departures in increasing order. The product of the
preceding multipliers times the current prime equals the initial prime plus
the sum of all proper prefix products. In particular this translated sum is
nonzero modulo 7 and 17. Encode the two changes of prefix sum across each
gap by a number from 0 to 118. A nonzero signature cannot persist for 17
gaps. Any stretch without zero signatures or strict ascents therefore has
bounded length. A four-edge long exit also rules out zero drift for nearby
marked positions. The open estimates concern the sparse exceptional gap
patterns and use the original balance equation. Simultaneous zero drift is
impossible through five edges; it first becomes possible at distance six.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators Classical

/-- Bound long gaps returning to the same prefix sum in both prime fields. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    let E := (range L).filter (fun i => i+3<L ∧ M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3))
    ∀ x : ℕ → ℕ, (∀ j<E.card, x j ∈ E) → (∀ i j : ℕ, i<j → j<E.card → x i<x j) →
    let S₀ (j : ℕ) := ∑ t∈range (x j), ∏ h∈range t, M h
    let d (j : ℕ) := (((S₀ (j+1) : ZMod 7) - S₀ j).val) +
      7*(((S₀ (j+1) : ZMod 17) - S₀ j).val)
    ((range (E.card-1)).filter (fun j => x j+6≤x (j+1) ∧ d j=0)).card ≤ K

/-- Bound strict ascents between two successive nonzero gap signatures. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors,(1+p^b.factorization p)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    let E := (range L).filter (fun i => i+3<L ∧ M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3))
    ∀ x : ℕ → ℕ, (∀ j<E.card, x j ∈ E) → (∀ i j : ℕ, i<j → j<E.card → x i<x j) →
    let S₀ (j : ℕ) := ∑ t∈range (x j), ∏ h∈range t, M h
    let d (j : ℕ) := (((S₀ (j+1) : ZMod 7) - S₀ j).val) +
      7*(((S₀ (j+1) : ZMod 17) - S₀ j).val)
    ((range (E.card-2)).filter (fun j => 0<d j ∧ d j<d (j+1))).card ≤ K

theorem prefix_identity (g M : ℕ → ℕ) (L : ℕ)
    (edges : ∀ i < L, 1+g i=M i*g (i+1)) :
    (∏ t ∈ range L, M t)*g L = g 0 + ∑ i ∈ range L, ∏ t ∈ range i, M t := by
  induction L with
  | zero => simp
  | succ L ih =>
    have prior := ih (fun i hi => edges i (by omega))
    rw [prod_range_succ,sum_range_succ]
    nlinarith only [prior,congrArg (fun n : ℕ => (∏ i∈range L,M i)*n) (edges L (by omega))]

theorem prefix_gap (M : ℕ → ℕ) (s k : ℕ) :
    (∑ i∈range (s+k), ∏ j∈range i, M j) =
      (∑ i∈range s, ∏ j∈range i, M j) +
      (∏ j∈range s,M j)*(∑ i∈range k, ∏ j∈range i, M (s+j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,sum_range_succ,ih,sum_range_succ,prod_range_add M s k]
    ring

theorem small_gap {M : ℕ → ℕ} {s k : ℕ} (hk : 0<k) (short : k≤5)
    (letters : (M s=128 ∧ M (s+3)=2048) ∨ (M s=2048 ∧ M (s+3)=128))
    (same₁ : M (s+1)=M s) (same₂ : M (s+2)=M s) :
    (((∑ i∈range k, ∏ j∈range i, M (s+j)) : ℕ) : ZMod 17) ≠ 0 := by
  interval_cases k <;> rcases letters with ⟨a,b⟩|⟨a,b⟩ <;>
    simp only [sum_range_succ,prod_range_succ,sum_range_zero,prod_range_zero,Nat.add_zero,same₁,same₂,a,b] <;> decide

theorem six_edge_return : (1+2048+2048^2+2048^3+2048^3*128+2048^3*128^2 : ℕ)%119=0 := by decide

theorem visits_zero {p : ℕ} [Fact p.Prime] (v : ℕ → ZMod p) (d : ZMod p) (hd : d≠0)
    (step : ∀ i<p, v (i+1)=v i+d) : ∃ i<p, v i=0 := by
  have orbit (i : ℕ) (hi : i≤p) : v i=v 0+i*d := by
    induction i with
    | zero => simp
    | succ i ih => rw [step i (by omega),ih (by omega),Nat.cast_succ]; ring
  let t : ZMod p := -(v 0)/d
  have small := ZMod.val_lt t
  refine ⟨t.val,small,?_⟩
  rw [orbit _ small.le,ZMod.natCast_zmod_val]
  dsimp [t]
  rw [div_mul_cancel₀ _ hd,add_neg_cancel]

theorem signature_count (n : ℕ) (x : ℕ → ZMod 7) (y : ℕ → ZMod 17)
    (a : ZMod 7) (b : ZMod 17)
    (nz : ∀ i<n, a+x i≠0 ∧ b+y i≠0) :
    let d (i : ℕ) := (x (i+1)-x i).val+7*(y (i+1)-y i).val
    ∀ K J : ℕ, ((range (n-1)).filter (fun i => d i=0)).card ≤ K →
      ((range (n-2)).filter (fun i => 0<d i ∧ d i<d (i+1))).card ≤ J →
      n ≤ 2024*(K+J+1) := by
  classical
  intro d K J hzero hrise
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have digit (i : ℕ) : d i<119 := by
    have xsmall := ZMod.val_lt (x (i+1)-x i)
    have ysmall := ZMod.val_lt (y (i+1)-y i)
    dsimp [d]; omega
  have noflat (s : ℕ) (room : s+17≤n-1) (nonzero : 0<d s)
      (flat : ∀ j<17, d (s+j)=d s) : False := by
    let h := x (s+1)-x s
    let k := y (s+1)-y s
    have coords (j : ℕ) (hj : j<17) :
        x (s+j+1)-x (s+j)=h ∧ y (s+j+1)-y (s+j)=k := by
      have eq := flat j hj
      change (x (s+j+1)-x (s+j)).val+7*(y (s+j+1)-y (s+j)).val=h.val+7*k.val at eq
      have u := ZMod.val_lt (x (s+j+1)-x (s+j))
      have v := ZMod.val_lt h
      constructor
      · apply ZMod.val_injective 7
        omega
      · apply ZMod.val_injective 17
        omega
    by_cases hh : h=0
    · have kk : k≠0 := by
        intro eq
        change 0<h.val+7*k.val at nonzero
        simp [hh,eq] at nonzero
      obtain ⟨j,hj,zero⟩ := visits_zero (fun j => b+y (s+j)) k kk (fun j hj => by
        have move := sub_eq_iff_eq_add.mp (coords j hj).2
        rw [show s+(j+1)=s+j+1 by omega,move]; ring)
      exact (nz (s+j) (by omega)).2 zero
    · obtain ⟨j,hj,zero⟩ := visits_zero (fun j => a+x (s+j)) h hh (fun j hj => by
        have move := sub_eq_iff_eq_add.mp (coords j (by omega)).1
        rw [show s+(j+1)=s+j+1 by omega,move]; ring)
      exact (nz (s+j) (by omega)).1 zero
  let bad (i : ℕ) := d i=0 ∨ (i+1<n-1 ∧ 0<d i ∧ d i<d (i+1))
  have budget : ((range (n-1)).filter bad).card ≤ K+J := by
    have sub : (range (n-1)).filter bad ⊆ (range (n-1)).filter (fun i => d i=0) ∪
        (range (n-2)).filter (fun i => 0<d i ∧ d i<d (i+1)) := by
      intro i hi
      obtain ⟨mem,tag⟩ := mem_filter.mp hi
      rcases tag with tag|⟨room,tag⟩
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,tag⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),tag⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add hzero hrise))
  by_contra! large
  have size : 2024*(K+J+1) ≤ n-1 := by omega
  obtain ⟨s,room,clean⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.clean_block bad (by decide : 0<2024)
    ((card_le_card (filter_subset_filter bad (range_mono size))).trans budget)
  have down (i : ℕ) (hi : i+1<2024) : d (s+i+1) ≤ d (s+i) := by
    by_contra! up
    have live : 0<d (s+i) := Nat.pos_of_ne_zero (fun eq => clean i (by omega) (Or.inl eq))
    exact clean i (by omega) (Or.inr ⟨by omega,live,up⟩)
  have stretch (i j : ℕ) (hj : i+j<2024) : d (s+i+j) ≤ d (s+i) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      exact (show d (s+i+j+1) ≤ d (s+i+j) by simpa only [Nat.add_assoc] using down (i+j) (by omega)).trans (ih (by omega))
  have drop (u : ℕ) (hu : u<119) : d (s+17*(u+1)) < d (s+17*u) := by
    by_contra! retain
    have flat (j : ℕ) (hj : j<17) : d (s+17*u+j)=d (s+17*u) := by
      have left := stretch (17*u) j (by omega)
      have right := stretch (17*u+j) (17-j) (by omega)
      rw [show s+(17*u+j)+(17-j)=s+17*(u+1) by omega,
          show s+(17*u+j)=s+17*u+j by omega] at right
      exact le_antisymm left (retain.trans right)
    exact noflat (s+17*u) (by omega) (Nat.pos_of_ne_zero (fun eq => clean (17*u) (by omega) (Or.inl eq))) flat
  have decrease (u : ℕ) (hu : u≤119) : d (s+17*u)+u≤d s := by
    induction u with
    | zero => simp
    | succ u ih =>
      have strict := drop u (by omega)
      have prev := ih (by omega)
      omega
  have contra := decrease 119 le_rfl
  have small := digit s
  omega

theorem binary_prefix_unit {p : ℕ} [Fact p.Prime] (p2 : p≠2) (M : ℕ → ℕ)
    (s : ℕ) (low : ∀ i<s, M i=128 ∨ M i=2048) : (((∏ i∈range s, M i) : ℕ) : ZMod p) ≠ 0 := by
  rw [Nat.cast_prod]
  apply prod_ne_zero_iff.mpr
  intro i hi zero
  have dvd := (ZMod.natCast_eq_zero_iff _ p).mp zero
  have prime : p.Prime := Fact.out
  have two : ¬p ∣ 2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  rcases low i (mem_range.mp hi) with h|h
  · rw [h] at dvd
    exact two (prime.dvd_of_dvd_pow (show p ∣ 2^7 from dvd))
  · rw [h] at dvd
    exact two (prime.dvd_of_dvd_pow (show p ∣ 2^11 from dvd))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro zeroBound riseBound c odd powerful
  obtain ⟨K,zeros⟩ := zeroBound c odd powerful
  obtain ⟨J,rises⟩ := riseBound c odd powerful
  refine ⟨2024*(K+J+1),?_⟩
  intro a S b u a5 four sub prime balance L g M member chain
  let E := (range L).filter (fun i => i+3<L ∧ M i=M (i+1) ∧ M (i+1)=M (i+2) ∧ M (i+2)≠M (i+3))
  let pos (i : ℕ) := if h : i<E.card then E.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have selected (i : ℕ) (hi : i<E.card) : pos i∈E := by
    simpa only [pos,dif_pos hi] using orderEmbOfFin_mem E rfl ⟨i,hi⟩
  have increasing (i j : ℕ) (hij : i<j) (hj : j<E.card) : pos i<pos j := by
    have hi := hij.trans hj
    simp only [pos,dif_pos hi,dif_pos hj]
    exact (E.orderEmbOfFin rfl).strictMono hij
  let prefixSum (s : ℕ) := ∑ i∈range s, ∏ t∈range i, M t
  let x (i : ℕ) : ZMod 7 := prefixSum (pos i)
  let y (i : ℕ) : ZMod 17 := prefixSum (pos i)
  let d (i : ℕ) := (x (i+1)-x i).val+7*(y (i+1)-y i).val
  have nz {p : ℕ} [Fact p.Prime] (p2 : p≠2) (small : p<223) (i : ℕ) (hi : i<E.card) :
      (g 0 : ZMod p) + (prefixSum (pos i) : ZMod p) ≠ 0 := by
    have ins := (mem_filter.mp (selected i hi)).1
    have live := mem_range.mp ins
    have pr := (prime _ (member (pos i) live.le)).1
    have res := (chain (pos i) live).1
    have pp : p.Prime := Fact.out
    have unit : ((g (pos i) : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have same := (Nat.prime_dvd_prime_iff_eq pp pr).mp ((ZMod.natCast_eq_zero_iff _ p).mp h)
      omega
    have quantity := prefix_identity g M (pos i) (fun j hj => (chain j (hj.trans live)).2.1)
    change (∏ t∈range (pos i), M t)*g (pos i) = g 0+prefixSum (pos i) at quantity
    have cast := congrArg (Nat.cast : ℕ → ZMod p) quantity
    rw [Nat.cast_mul,Nat.cast_add] at cast
    rw [←cast]
    exact mul_ne_zero (binary_prefix_unit p2 M _ (fun j hj => (chain j (hj.trans live)).2.2)) unit
  have longGap (i : ℕ) (hi : i<E.card-1) (zero : d i=0) : pos i+6 ≤ pos (i+1) := by
    by_contra! near
    have first := selected i (by omega)
    obtain ⟨ins,gap,t₀,t₁,t₂⟩ := mem_filter.mp first
    have live := mem_range.mp ins
    have lt := increasing i (i+1) (by omega) (by omega)
    let k := pos (i+1)-pos i
    have positive : 0<k := by dsimp [k]; omega
    have short : k≤5 := by dsimp [k]; omega
    have letters : (M (pos i)=128 ∧ M (pos i+3)=2048) ∨ (M (pos i)=2048 ∧ M (pos i+3)=128) := by
      rcases (chain _ live).2.2 with a|a <;> rcases (chain _ gap).2.2 with b|b <;> omega
    have offset := small_gap positive short letters t₀.symm (t₀.trans t₁).symm
    have scale := binary_prefix_unit (p:=17) (by decide) M (pos i) (fun j hj => (chain j (hj.trans live)).2.2)
    have bzero : (y (i+1)-y i).val=0 := by dsimp [d] at zero; omega
    have same := sub_eq_zero.mp ((ZMod.val_eq_zero _).mp bzero)
    change ((prefixSum (pos (i+1)) : ℕ) : ZMod 17) = (prefixSum (pos i) : ZMod 17) at same
    have step := prefix_gap M (pos i) k
    change prefixSum (pos i+k)=prefixSum (pos i)+_ at step
    rw [show pos i+k=pos (i+1) by dsimp [k]; omega] at step
    have cast := congrArg (Nat.cast : ℕ → ZMod 17) step
    rw [Nat.cast_add,Nat.cast_mul,same] at cast
    exact (mul_ne_zero scale offset) (by linear_combination -cast)
  have zeroCounts := zeros a S a5 four sub prime balance L g M member chain pos selected increasing
  have riseCounts := rises a S a5 four sub prime balance L g M member chain pos selected increasing
  have fewer : ((range (E.card-1)).filter (fun i => d i=0)).card ≤ K := by
    apply le_trans _ zeroCounts
    apply card_le_card
    intro i h
    obtain ⟨hi,z⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hi,longGap i (mem_range.mp hi) z,z⟩
  apply signature_count E.card x y (g 0) (g 0)
    (fun i hi => ⟨nz (p:=7) (by decide) (by decide) i hi,nz (p:=17) (by decide) (by decide) i hi⟩) K J fewer riseCounts

theorem estimates_of_target (target : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  classical
  constructor <;> intro c odd powerful <;> obtain ⟨K,cap⟩ := target c odd powerful <;>
    refine ⟨K,?_⟩ <;> intro a S b u a5 four sub prime balance L g M member chain E pos selected increasing sums d
  all_goals
    have original := cap a S a5 four sub prime balance L g M member chain
    change E.card ≤ K at original
    exact (card_filter_le ..).trans ((card_range _).le.trans ((Nat.sub_le _ _).trans original))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1
