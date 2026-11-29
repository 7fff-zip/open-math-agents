import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-!
For a fixed prime divisor r of a large binary exponent, let p be the least prime
factor of 2^r - 1. Represent each prime vertex by its residue minus one modulo p.
Every edge whose exponent is divisible by r raises this representative by exactly
one as an integer. A wrap on that edge would require its prime source to be a
multiple of p, although the source exceeds p.

List the marked exits in increasing order. The last edge before each exit is
divisible, so a failure of the representatives at consecutive exits to increase
requires a strict drop before the last edge. When the total exponent before
that edge is divisible by r, the intervening multiplier is one modulo p. In
that case a drop requires the sum of the intervening prefix multipliers to
carry across p. The two estimates below count these carries and the drops
with nondivisible total exponent. Bounds A and B give at most p*(A+B+1) exits.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1

open Nat Finset
open scoped BigOperators Classical

/-- Bound the gaps with divisible total exponent in which the affine offset causes a carry. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ r : ℕ, r.Prime → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)) →
      (∀ i < L, f i%480=223 ∧ f (i+1)%480=223 ∧ (1+f i).factorization 2 % 4 = 3) →
      let e (i : ℕ) := (1+f i).factorization 2
      let E := (range L).filter (fun j => ¬ r ∣ e j ∧
        ∃ i < j, (32768 ∣ 1+f i ∧ (e i).minFac=r) ∧ ∀ k : ℕ, i ≤ k → k < j → r ∣ e k)
      ∀ x : ℕ → ℕ, (∀ i < E.card, x i ∈ E) →
      (∀ i j : ℕ, i < j → j < E.card → x i < x j) →
      let p := (2^r-1).minFac
      let v (s : ℕ) := (f s + (p-1)) % p
      let n (i : ℕ) := x (i+1)-1-x i
      let W (i k : ℕ) := ∑ j ∈ range k, e (x i+j)
      let C (i : ℕ) := ∑ j ∈ range (n i), 2^(W i j)
      ((range (E.card-1)).filter (fun i =>
        r ∣ W i (n i) ∧ p ≤ v (x i) + C i % p)).card ≤ K

/-- Bound strict drops before the final divisible edge when the intervening total exponent is nondivisible. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ r : ℕ, r.Prime → ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)) →
      (∀ i < L, f i%480=223 ∧ f (i+1)%480=223 ∧ (1+f i).factorization 2 % 4 = 3) →
      let e (i : ℕ) := (1+f i).factorization 2
      let E := (range L).filter (fun j => ¬ r ∣ e j ∧
        ∃ i < j, (32768 ∣ 1+f i ∧ (e i).minFac=r) ∧ ∀ k : ℕ, i ≤ k → k < j → r ∣ e k)
      ∀ x : ℕ → ℕ, (∀ i < E.card, x i ∈ E) →
      (∀ i j : ℕ, i < j → j < E.card → x i < x j) →
      let p := (2^r-1).minFac
      let v (s : ℕ) := (f s + (p-1)) % p
      let n (i : ℕ) := x (i+1)-1-x i
      let W (i k : ℕ) := ∑ j ∈ range k, e (x i+j)
      ((range (E.card-1)).filter (fun i =>
        ¬ r ∣ W i (n i) ∧ v (x (i+1)-1) < v (x i))).card ≤ K

theorem unit_power {p r k : ℕ} (unit : 2^r ≡ 1 [MOD p])
    (divides : r ∣ k) : 2^k ≡ 1 [MOD p] := by
  obtain ⟨t,rfl⟩ := divides
  simpa only [pow_mul,one_pow] using unit.pow t

theorem shifted_rise {p r e a b : ℕ} (hp : p.Prime) (ha : a.Prime) (hb : b.Prime)
    (small : p ≤ 2^r-1) (unit : 2^r ≡ 1 [MOD p])
    (pos : 0 < e) (divides : r ∣ e) (edge : 1+a = 2^e*b) :
    (b+(p-1))%p = (a+(p-1))%p+1 := by
  have powBound := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_dvd pos divides)
  have big := Nat.mul_le_mul_left (2^e) hb.two_le
  rw [←edge] at big
  have pp := hp.pos
  have nonzero : a%p ≠ 0 := fun h => OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.avoids
    hp.one_lt ha (by omega) (Nat.dvd_of_mod_eq_zero h)
  have bounded := Nat.mod_lt a pp
  have advance : b ≡ 1+a [MOD p] := by
    rw [edge]
    simpa only [one_mul] using ((unit_power unit divides).mul_right b).symm
  have shift := advance.add_right (p-1)
  change (b+(p-1))%p = (1+a+(p-1))%p at shift
  rw [show 1+a+(p-1) = a+p by omega,Nat.add_mod_right] at shift
  rw [shift,← Nat.mod_add_mod a p (p-1),
      show a%p+(p-1) = (a%p-1)+p by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (show a%p-1 < p by omega)]
  omega

/-- Compose the edges on a gap. The affine offset is the sum of the preceding powers of two. -/
theorem gap_identity (f e : ℕ → ℕ) (s n : ℕ)
    (edges : ∀ j < n, 1+f (s+j) = 2^(e (s+j))*f (s+j+1)) :
    f s + (∑ j ∈ range n, 2^(∑ k ∈ range j, e (s+k))) =
      2^(∑ k ∈ range n, e (s+k))*f (s+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun j hj => edges j (by omega))
    rw [sum_range_succ, ←Nat.add_assoc, prev, sum_range_succ, pow_add]
    have step := congrArg (fun z : ℕ => 2^(∑ k ∈ range n, e (s+k))*z) (edges n (by omega))
    rw [show s+(n+1)=s+n+1 by omega]
    simpa only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.add_comm] using step

theorem carry_of_drop {p a c b : ℕ} (additive : a+c ≡ b [MOD p])
    (drop : (b+(p-1))%p < (a+(p-1))%p) : p ≤ (a+(p-1))%p + c%p := by
  have shifted := additive.add_right (p-1)
  change (a+c+(p-1))%p = (b+(p-1))%p at shifted
  rw [show a+c+(p-1)=a+(p-1)+c by omega, Nat.add_mod] at shifted
  by_contra! below
  rw [Nat.mod_eq_of_lt below] at shifted
  omega

theorem count_exits {p K n : ℕ} (pp : 0<p) (v : ℕ → ℕ) (bounded : ∀ i < n, v i < p)
    (budget : ((range (n-1)).filter (fun i => v (i+1) ≤ v i)).card ≤ K) :
    n ≤ p*(K+1) := by
  by_contra! many
  let bad (i : ℕ) := v (i+1) ≤ v i
  have size : p*(K+1) ≤ n-1 := by omega
  obtain ⟨s,room,clear⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1.clean_block bad pp
    ((card_le_card (filter_subset_filter bad (range_mono size))).trans budget)
  have climb (j : ℕ) (hj : j≤p) : j ≤ v (s+j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have before := ih (by omega)
      have next : v (s+j) < v (s+j+1) := Nat.lt_of_not_ge (clear j (by omega))
      rw [show s+(j+1)=s+j+1 by omega]
      omega
  have last := climb p le_rfl
  have limit := bounded (s+p) (by omega)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro carries drops c odd factors r hr
  obtain ⟨A,carryBound⟩ := carries c odd factors r hr
  obtain ⟨B,dropBound⟩ := drops c odd factors r hr
  let p := (2^r-1).minFac
  have four : 4 ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr.two_le
  have hp : p.Prime := Nat.minFac_prime (by omega : 2^r-1 ≠ 1)
  have small : p ≤ 2^r-1 := Nat.minFac_le (by omega)
  have unit : 2^r ≡ 1 [MOD p] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^r)).mpr (Nat.minFac_dvd _)).symm
  refine ⟨p*(A+B+1),?_⟩
  intro a S b u ha hs inside prime balance L f member jump residues
  let e (i : ℕ) := (1+f i).factorization 2
  let E := (range L).filter (fun j => ¬ r ∣ e j ∧
    ∃ i < j, (32768 ∣ 1+f i ∧ (e i).minFac=r) ∧ ∀ k : ℕ, i ≤ k → k < j → r ∣ e k)
  let x (i : ℕ) := if h : i<E.card then E.orderEmbOfFin rfl ⟨i,h⟩ else 0
  have selected (i : ℕ) (hi : i<E.card) : x i∈E := by
    simpa only [x,dif_pos hi] using orderEmbOfFin_mem E rfl ⟨i,hi⟩
  have increasing (i j : ℕ) (less : i<j) (hj : j<E.card) : x i<x j := by
    simp only [x,dif_pos (less.trans hj),dif_pos hj]
    exact (E.orderEmbOfFin rfl).strictMono less
  let v (s : ℕ) := (f s+(p-1))%p
  let n (i : ℕ) := x (i+1)-1-x i
  let W (i k : ℕ) := ∑ j ∈ range k, e (x i+j)
  let C (i : ℕ) := ∑ j ∈ range (n i), 2^(W i j)
  have edge (k : ℕ) (hk : k<L) : 1+f k = 2^(e k)*f (k+1) := by
    rw [←(jump k hk).2]
    exact (Nat.ordProj_mul_ordCompl_eq_self (1+f k) 2).symm
  have rise (j : ℕ) (hj : j∈E) : v j = v (j-1)+1 := by
    obtain ⟨mem,_,i,ij,_,aligned⟩ := mem_filter.mp hj
    have live := mem_range.mp mem
    have pre : j-1<L := by omega
    have back : j-1+1=j := by omega
    have five : 5 ≤ e (j-1) :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+f (j-1) ≠ 0)).mp (jump _ pre).1
    have source := (prime _ (member (j-1) pre.le)).1
    have dest := (prime _ (member (j-1+1) (by omega))).1
    simpa only [v,back] using shifted_rise hp source dest small unit (by omega : 0<e (j-1))
      (aligned (j-1) (by omega) (by omega)) (edge (j-1) pre)
  let neutral (i : ℕ) := r ∣ W i (n i) ∧ p ≤ v (x i)+C i%p
  let changing (i : ℕ) := ¬r ∣ W i (n i) ∧ v (x (i+1)-1)<v (x i)
  have cover : (range (E.card-1)).filter (fun i => v (x (i+1)) ≤ v (x i)) ⊆
      (range (E.card-1)).filter neutral ∪ (range (E.card-1)).filter changing := by
    intro i hi
    obtain ⟨mem,stalled⟩ := mem_filter.mp hi
    have room := mem_range.mp mem
    have later := selected (i+1) (by omega)
    have laterLive := mem_range.mp (mem_filter.mp later).1
    have last := rise _ later
    have drop : v (x (i+1)-1) < v (x i) := by omega
    by_cases divisible : r ∣ W i (n i)
    · apply mem_union_left
      refine mem_filter.mpr ⟨mem,divisible,?_⟩
      have ordered := increasing i (i+1) (by omega) (by omega)
      have dest : x i+n i = x (i+1)-1 := by dsimp only [n]; omega
      have identity := gap_identity f e (x i) (n i) (fun j hj => edge _ (by omega))
      change f (x i)+C i=2^(W i (n i))*f (x i+n i) at identity
      rw [dest] at identity
      apply carry_of_drop (b:=f (x (i+1)-1)) _ drop
      rw [identity]
      simpa only [one_mul] using (unit_power unit divisible).mul_right (f (x (i+1)-1))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,divisible,drop⟩)
  have first := carryBound a S ha hs inside prime balance L f member jump residues x selected increasing
  have second := dropBound a S ha hs inside prime balance L f member jump residues x selected increasing
  exact count_exits hp.pos (fun i => v (x i)) (fun _ _ => Nat.mod_lt _ hp.pos)
    ((card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add first second)))

/-- Each estimate is necessary as well, since it counts a subset of the gaps between exits. -/
theorem cases_of_exits (bound : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1.H2) : H1 ∧ H2 := by
  constructor <;> intro c odd factors r hr <;>
    obtain ⟨K,exits⟩ := bound c odd factors r hr <;> refine ⟨K,?_⟩ <;>
    intro a S b u ha hs inside prime balance L f member jump residues e E x _ _ <;>
    exact (card_filter_le ..).trans ((card_range _).le.trans ((Nat.sub_le ..).trans
      (exits a S ha hs inside prime balance L f member jump residues)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H1_R1_H2_R1
