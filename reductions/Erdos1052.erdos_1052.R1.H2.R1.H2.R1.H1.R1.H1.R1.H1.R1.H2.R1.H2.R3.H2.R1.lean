import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3

/-!
# Moving repeated support for even unitary perfect numbers

An unbounded family has a pointwise-stable subsequence of odd prime
valuations. Its stable repeated core has fewer than 44 bases. Uniform
control of the abundance factors in the tails gives a limiting Euler
product of exactly 2. After finite repeated factors are removed, the
infinite simple-prime support has an explicitly determined rational product.
H1 asks whether finitely many simple divisors bound the valuation of a
fixed repeated prime whose exponent diverges. When every stable repeated
exponent is finite, H2 asks for a finite obstruction among the Mersenne
primes if infinitely many persist. With only finitely many such primes,
the stable simple support is a finite set together with at least two
disjoint infinite prime chains. H3 asks for a finite obstruction on
their initial segments, using a quantitative bound on their joint growth.

The simple-prime count uses Graham's decreasing chains and the accepted
polylogarithmic bound. See @futurum-dev's PR #50626 for concentration on
bounded intervals and @manolosake's PR #50276 for the fixed-powered-core
limit and the multiple-ray theorem used below. The variable-core analysis
in @anuragbhatnagar's VariableCoreLimit (commit 2588ec22) bounds the number
of prime factors of the core counted with multiplicity.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

-- The cardinality ceiling is from sepivip's merged reduction, PR 51580.
theorem support_card_le {S : Finset ℕ}
    (admissible : ∀ z ∈ S, S.card+3 ≤ z)
    (upper : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (thick : 5001/5000 < ∏ z∈S, (1+5/(z:ℚ))) : S.card ≤ 44 := by
  classical
  by_contra! high
  have big : (48:ℚ) ≤ (S.card:ℚ)+3 := by exact_mod_cast (show 48 ≤ S.card+3 by omega)
  let v := fun z : ℕ => ((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))-1
  have base (z) (hz : z∈S) : (S.card:ℚ)+3 ≤ z := by exact_mod_cast admissible z hz
  have pos (z) (hz : z∈S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by linarith [base z hz]
  have eq (z) (hz : z∈S) : v z = ((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) := by
    dsimp [v]
    field_simp [(pos z hz).ne']
    ring
  have nonneg (z) (hz : z∈S) : 0 ≤ v z := by rw [eq z hz]; exact div_nonneg (by positivity) (pos z hz).le
  have each (z) (hz : z∈S) : 1+5/(z:ℚ) ≤ 1+(5/48)*v z := by
    rw [eq z hz, ← mul_div_assoc]
    apply add_le_add le_rfl
    calc
      5/(z:ℚ) ≤ 5/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_left (by norm_num) (pos z hz) (by
          have h : (0:ℚ) ≤ S.card := by positivity
          linarith only [h])
      _ ≤ 5/48*((S.card:ℚ)+3)/((z:ℚ)-2-(S.card:ℚ)) :=
        div_le_div_of_nonneg_right (by linarith) (pos z hz).le
  have hp := Finset.prod_le_prod (s:=S) (fun z (_ : z∈S) => (show (0:ℚ) ≤ 1+5/(z:ℚ) by positivity)) each
  have step := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.prod_one_add_mul_le S v (5/48) (by norm_num) (by norm_num) nonneg
  have heq : (∏ z∈S, (1+v z)) = ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) :=
    Finset.prod_congr rfl (fun z _ => by dsimp [v]; ring)
  rw [heq] at step
  linarith [hp.trans step]

set_option maxHeartbeats 800000 in
theorem moving_physical {U S : Finset ℕ} {n : ℕ} (data :
      U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
          (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
          (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
          (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
          (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
          (4 ∣ padicValNat 2 n) ∧
          (3 ∣ n) ∧
          (5 ∣ n) ∧
          (7 ∣ n) ∧
          (19 ∣ n) ∧
          (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
          (16 ∣ padicValNat 2 n) ∧
          (padicValNat 2 n % 64 ≠ 32) ∧
          (31 ∣ n) ∧
          (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
          (223 ∣ n) ∧
          (607 ∣ n) ∧
          (48 ≤ padicValNat 2 n) ∧
          (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
          (2 ≤ S.card) ∧
          (padicValNat 2 n % 128 = 64) ∧
          (¬ 274177 ^ 2 ∣ n) ∧
          (137089 ^ 2 ∣ n) ∧
          (n.factorization 137089 % 4 ≠ 2) ∧
          (n.factorization 137089 % 8 ≠ 4) ∧
          (n.factorization 137089 % 32 ≠ 16) ∧
          (n.factorization 137089 % 256 ≠ 128))) :
    Erdos1052.IsUnitaryPerfect n ∧ 2∣n ∧ n.factorization 3=1 ∧ n.factorization 5=1 ∧
      (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card≤44 := by
  obtain ⟨_,hn,_,spec,size,upper,_,three,five,_,_,_,_,_,_,_,_,_,a48,thick,_⟩ := data
  have two : 2∣n := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by
    rw [Nat.factorization_def n Nat.prime_two]; exact (by decide : 1≤48).trans a48)
  have one (p : ℕ) (prime : p.Prime) (ne : p≠2) (div : p∣n) (lt : p<128) :
      n.factorization p=1 := by
    have low := prime.factorization_pos_of_dvd hn.2.ne' div
    have small : ¬ 2≤n.factorization p := fun high =>
      lt.not_ge (size p ((spec p).mpr ⟨prime,ne,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr high⟩)).1
    exact le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge small)) low
  exact ⟨hn,two,one 3 (by decide) (by decide) three (by decide),
    one 5 (by decide) (by decide) five (by decide),spec,
    support_card_le (fun z h => (size z h).2) upper thick⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Remove the finitely many repeated-prime factors from a limiting product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem simple_profile_hasProd {T : Finset ℕ} {E : ℕ → Option ℕ} {F : ℕ → ℝ}
    (oddT : ∀ p∈T, p.Prime ∧ p≠2)
    (cover : ∀ p e : ℕ, p.Prime → p≠2 → 2≤e → E p=some e → p∈T)
    (formula : ∀ p : ℕ, F p = if p.Prime ∧ p≠2 then
      (match E p with | some (k+1) => 1+1/(p:ℝ)^(k+1) | _ => 1) else 1)
    (full : HasProd F 2) :
    HasProd (fun p => if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1)
      (2 / ∏ p∈T.filter (fun p => 2≤(E p).getD 0), (1+1/(p:ℝ)^(E p).getD 0)) := by
  let V := T.filter (fun p => 2≤(E p).getD 0)
  let g (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
  have memV {p : ℕ} : p∈V ↔ p∈T ∧ ∃ e≥2, E p=some e := by
    rw [show p∈V ↔ p∈T ∧ 2≤(E p).getD 0 from mem_filter]
    cases E p <;> simp
  have value (p : ℕ) (hp : p∈V) : F p=1+1/(p:ℝ)^(E p).getD 0 := by
    obtain ⟨pt,e,high,eq⟩ := memV.mp hp
    cases e with
    | zero => omega
    | succ k => simp [formula,oddT p pt,eq]
  have nonzero (p : ℕ) (hp : p∈V) : F p≠0 := by rw [value p hp]; positivity
  have removed (p : ℕ) (hp : p∈V) : g p=1 := by
    obtain ⟨_,e,high,eq⟩ := memV.mp hp
    have ne : e≠1 := by omega
    simp [g,eq,ne]
  have agrees (p : ℕ) (out : p∉V) : F p=g p := by
    by_cases odd : p.Prime ∧ p≠2
    · cases eq : E p with
      | none => simp [formula,odd,eq,g]
      | some e =>
        cases e with
        | zero => simp [formula,odd,eq,g]
        | succ k =>
          cases k with
          | zero => simp [formula,odd,eq,g]
          | succ k =>
            have high : 2≤k+1+1 := by omega
            exact (out (memV.mpr ⟨cover p _ odd.1 odd.2 high eq,_,high,eq⟩)).elim
    · have no : ¬(p.Prime ∧ p≠2 ∧ E p=some 1) := fun h => odd ⟨h.1,h.2.1⟩
      simp [formula,odd,g,no]
  have extracted := full.congr_cofinite₀ nonzero agrees
  have num : (∏ p∈V,g p)=1 := Finset.prod_eq_one removed
  have den : (∏ p∈V,F p)=∏ p∈V,(1+1/(p:ℝ)^(E p).getD 0) := Finset.prod_congr rfl value
  rw [num,den,mul_one_div] at extracted
  exact extracted

theorem simple_profile_target_cast :
    let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
    let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
    ∀ (T : Finset ℕ) (E : ℕ → Option ℕ),
    (simpleProfileTarget T E : ℝ)=2 / ∏p∈activeRepeated T E,(1+1/(p:ℝ)^(E p).getD 0) := by
  classical
  let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
  let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
  have reduced (T : Finset ℕ) (E : ℕ → Option ℕ) : (simpleProfileTarget T E : ℝ)=2 / ∏p∈activeRepeated T E,(1+1/(p:ℝ)^(E p).getD 0) := by
    dsimp only [simpleProfileTarget]
    push_cast
    rfl
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1
open _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

def H1 : Prop := ∀ (U T : Finset ℕ) (E : ℕ → Option ℕ),
    let L := {p : ℕ | p.Prime ∧ p≠2 ∧ E p=some 1}
    (∀ p∈U, p≤(25005*(44+1))^(2^44)) →
    (5001/5000 < ∏p∈U,(1+5/(p:ℚ))) →
    (∀ W : Finset ℕ, W ⊂ U → ∏p∈W,(1+5/(p:ℚ))≤5001/5000) →
    U⊆T → T.card<44 →
    (∀p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃j, 2≤j ∧ E p=some j)) →
    L.Infinite →
    HasProd (fun p : ℕ => if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1)
      ((2 / ∏p∈T.filter (fun r => 2≤(E r).getD 0), (1+1/(p:ℚ)^(E p).getD 0) : ℚ) : ℝ) →
    (137089∈T ∧ 274177∉T ∧ 274177∈L ∧ ∀p<2100, (p∈L ↔ p∈({3,5,7,19,31,223,607}:Finset ℕ))) →
    ∀s∈T, E s=none →
    ∃ (D : Finset ℕ) (B : ℕ), (D : Set ℕ)⊆L ∧
      ∀ (n : ℕ) (S : Finset ℕ), (Erdos1052.IsUnitaryPerfect n ∧ 2∣n ∧ n.factorization 3=1 ∧ n.factorization 5=1 ∧
        (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card≤44) →
      (let a := padicValNat 2 n
       let t := n.factorization 137089
       let g (N : Finset ℕ) := ∏p∈N,((p:ℚ)+1)/((p:ℚ)-2-N.card)
       let ok (N : Finset ℕ) := ∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p
       a%128=64 ∧ 137089^2∣n ∧ ¬274177^2∣n ∧ t%4≠2 ∧ t%8≠4 ∧ t%32≠16 ∧ t%256≠128 ∧
       (∀p : ℕ,p.Prime → p<2100 → (p∣n ↔ p∈({2,3,5,7,19,31,223,607}:Finset ℕ))) ∧
       ok S ∧ g S≤2101/2097 ∧ (∀N,S⊆N → ok N → g N≤2101/2097 →
         (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) ∧
       5001/5000 < ∏p∈S,(1+5/(p:ℚ)) ∧ 2≤S.card ∧ ¬Squarefree (n/2^a)) →
      T⊆S → T.card<S.card → (∀p∈S \ T, B<p) → B<padicValNat 2 n →
      (∀p∈D, n.factorization p=1) → n.factorization s≤B

def H2 : Prop := ∀ (U T : Finset ℕ) (E : ℕ → Option ℕ),
    let L := {p : ℕ | p.Prime ∧ p≠2 ∧ E p=some 1}
    (∀ p∈U, p≤(25005*(44+1))^(2^44)) →
    (5001/5000 < ∏p∈U,(1+5/(p:ℚ))) →
    (∀ W : Finset ℕ, W ⊂ U → ∏p∈W,(1+5/(p:ℚ))≤5001/5000) →
    U⊆T → T.card<44 →
    (∀p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃j, 2≤j ∧ E p=some j)) →
    L.Infinite →
    HasProd (fun p : ℕ => if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1)
      ((2 / ∏p∈T.filter (fun r => 2≤(E r).getD 0), (1+1/(p:ℚ)^(E p).getD 0) : ℚ) : ℝ) →
    (137089∈T ∧ 274177∉T ∧ 274177∈L ∧ ∀p<2100, (p∈L ↔ p∈({3,5,7,19,31,223,607}:Finset ℕ))) →
    (∀p∈T, E p≠none) →
    ({p : ℕ | p∈L ∧ ∃j : ℕ, 1+p=2^j}).Infinite →
    ∃ (D : Finset ℕ) (B : ℕ), (D : Set ℕ)⊆{p : ℕ | p∈L ∧ ∃j : ℕ, 1+p=2^j} ∧
      ∀ (n : ℕ) (S : Finset ℕ), (Erdos1052.IsUnitaryPerfect n ∧ 2∣n ∧ n.factorization 3=1 ∧ n.factorization 5=1 ∧
        (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card≤44) →
      (let a := padicValNat 2 n
       let t := n.factorization 137089
       let g (N : Finset ℕ) := ∏p∈N,((p:ℚ)+1)/((p:ℚ)-2-N.card)
       let ok (N : Finset ℕ) := ∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p
       a%128=64 ∧ 137089^2∣n ∧ ¬274177^2∣n ∧ t%4≠2 ∧ t%8≠4 ∧ t%32≠16 ∧ t%256≠128 ∧
       (∀p : ℕ,p.Prime → p<2100 → (p∣n ↔ p∈({2,3,5,7,19,31,223,607}:Finset ℕ))) ∧
       ok S ∧ g S≤2101/2097 ∧ (∀N,S⊆N → ok N → g N≤2101/2097 →
         (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) ∧
       5001/5000 < ∏p∈S,(1+5/(p:ℚ)) ∧ 2≤S.card ∧ ¬Squarefree (n/2^a)) →
      T⊆S → T.card<S.card → (∀p∈S \ T, B<p) → (∀p∈T, n.factorization p=(E p).getD 0) →
      (∀p∈D, n.factorization p=1) → padicValNat 2 n≤B

def H3 : Prop := ∀ (U T : Finset ℕ) (E : ℕ → Option ℕ),
    let L := {p : ℕ | p.Prime ∧ p≠2 ∧ E p=some 1}
    (∀ p∈U, p≤(25005*(44+1))^(2^44)) →
    (5001/5000 < ∏p∈U,(1+5/(p:ℚ))) →
    (∀ W : Finset ℕ, W ⊂ U → ∏p∈W,(1+5/(p:ℚ))≤5001/5000) →
    U⊆T → T.card<44 →
    (∀p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃j, 2≤j ∧ E p=some j)) →
    L.Infinite →
    HasProd (fun p : ℕ => if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1)
      ((2 / ∏p∈T.filter (fun r => 2≤(E r).getD 0), (1+1/(p:ℚ)^(E p).getD 0) : ℚ) : ℝ) →
    (137089∈T ∧ 274177∉T ∧ 274177∈L ∧ ∀p<2100, (p∈L ↔ p∈({3,5,7,19,31,223,607}:Finset ℕ))) →
    (∀p∈T, E p≠none) →
    ({p : ℕ | p∈L ∧ ∃j : ℕ, 1+p=2^j}).Finite →
    ∀ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2≤I.card →
    L=(D:Set ℕ)∪{p | ∃i∈I, p∈Set.range (Q i)} →
    (∀r∈I, ∀j, Q r j∉D) →
    (∀r∈I, ∀s∈I, r≠s → Disjoint (Set.range (Q r)) (Set.range (Q s))) →
    (∀r∈I, StrictMono (Q r) ∧ ∀j, (Q r j).Prime ∧ 0<e r j ∧
      Q r (j+1)+1=2^(e r j)*Q r j) →
    (∃ C : ℕ, ∀cut : ℕ → ℕ, ∃r∈I, Q r (cut r+1)≤C*(∏j∈I, Q j (cut j))) →
    ∃ J B : ℕ, ∀ (n : ℕ) (S : Finset ℕ), (Erdos1052.IsUnitaryPerfect n ∧ 2∣n ∧ n.factorization 3=1 ∧ n.factorization 5=1 ∧
        (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card≤44) →
      (let a := padicValNat 2 n
       let t := n.factorization 137089
       let g (N : Finset ℕ) := ∏p∈N,((p:ℚ)+1)/((p:ℚ)-2-N.card)
       let ok (N : Finset ℕ) := ∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p
       a%128=64 ∧ 137089^2∣n ∧ ¬274177^2∣n ∧ t%4≠2 ∧ t%8≠4 ∧ t%32≠16 ∧ t%256≠128 ∧
       (∀p : ℕ,p.Prime → p<2100 → (p∣n ↔ p∈({2,3,5,7,19,31,223,607}:Finset ℕ))) ∧
       ok S ∧ g S≤2101/2097 ∧ (∀N,S⊆N → ok N → g N≤2101/2097 →
         (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) ∧
       5001/5000 < ∏p∈S,(1+5/(p:ℚ)) ∧ 2≤S.card ∧ ¬Squarefree (n/2^a)) →
      T⊆S → T.card<S.card → (∀p∈S \ T, B<p) → (∀p∈T, n.factorization p=(E p).getD 0) →
      (∀r∈I, ∀j≤J, n.factorization (Q r j)=1) → padicValNat 2 n≤B

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1

/- Uniform separation of bounded-length odd-denominator unitary Euler products. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter Finset
open scoped Topology Pointwise

private theorem odd_atom_compact :
    ∃ C : Set ℝ, IsCompact C ∧ 1∈C ∧
      (∀ v : ℕ, Odd v → 1+1/(v:ℝ)∈C) ∧
      ∀ x∈C, ∃ u v : ℕ, Odd v ∧ x=(u:ℝ)/v := by
  let f := fun k : ℕ => (1:ℝ)+1/((2*k+1:ℕ):ℝ)
  have grow : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop.mpr (fun b => eventually_atTop.mpr ⟨b,fun k hk => by omega⟩)
  have lim : Tendsto f atTop (𝓝 1) := by
    simpa [f,Function.comp_def] using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).comp grow)
  refine ⟨insert 1 (Set.range f),lim.isCompact_insert_range,Set.mem_insert _ _,?_,?_⟩
  · rintro v ⟨k,rfl⟩
    exact Set.mem_insert_of_mem _ ⟨k,rfl⟩
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | ⟨k,rfl⟩
    · exact ⟨1,1,by decide,by norm_num⟩
    · refine ⟨2*k+2,2*k+1,⟨k,rfl⟩,?_⟩
      dsimp [f]
      push_cast
      field_simp
      ring

private theorem odd_window_compact (K : ℕ) :
    ∃ D : Set ℝ, IsCompact D ∧
      (∀ x∈D, ∃ u v : ℕ, Odd v ∧ x=(u:ℝ)/v) ∧
      ∀ (T : Finset ℕ) (v : ℕ → ℕ), T.card≤K → (∀ p∈T, Odd (v p)) →
        (∏ p∈T, (1+1/(v p:ℝ))) ∈ D := by
  classical
  obtain ⟨C,compactC,one,atoms,reprC⟩ := odd_atom_compact
  induction K with
  | zero =>
    refine ⟨{1},isCompact_singleton,?_,?_⟩
    · intro x hx
      exact ⟨1,1,by decide,by simpa using hx⟩
    · intro T v zero _
      have : T=∅ := Finset.card_eq_zero.mp (by omega)
      simp [this]
  | succ K ih =>
    obtain ⟨D,compactD,reprD,inside⟩ := ih
    refine ⟨C*D,compactC.mul compactD,?_,?_⟩
    · rintro _ ⟨c,hc,d,hd,rfl⟩
      obtain ⟨u,v,ov,cu⟩ := reprC c hc
      obtain ⟨w,z,oz,dw⟩ := reprD d hd
      exact ⟨u*w,v*z,ov.mul oz,by rw [cu,dw]; push_cast; ring⟩
    · intro T v count odd
      rcases T.eq_empty_or_nonempty with empty | ⟨p,hp⟩
      · subst T
        exact ⟨1,one,1,by simpa using inside ∅ v (by simp) (by simp),by simp⟩
      · have cut := inside (T.erase p) v
          (by rw [Finset.card_erase_of_mem hp]; omega)
          (fun q hq => odd q (Finset.mem_of_mem_erase hq))
        exact ⟨_,atoms _ (odd p hp),_,cut,Finset.mul_prod_erase T (fun q => 1+1/(v q:ℝ)) hp⟩

/-- For any bounded number of odd prime-power components, the odd product with
the two simple factors at 3 and 5 cannot approach 2 from below. -/
theorem window_gap (K : ℕ) : ∃ ε : ℝ, 0<ε ∧
    ∀ (T : Finset ℕ) (v : ℕ → ℕ), T.card≤K → (∀ p∈T, Odd (v p)) →
      8/5 * (∏ p∈T, (1+1/(v p:ℝ))) ≤ 2 →
      8/5 * (∏ p∈T, (1+1/(v p:ℝ))) ≤ 2-ε := by
  obtain ⟨D,compact,repr,inside⟩ := odd_window_compact K
  have outside : (5/4:ℝ)∉D := by
    intro h
    obtain ⟨u,v,ov,eq⟩ := repr _ h
    have pos := ov.pos
    have nz : (v:ℝ)≠0 := by exact_mod_cast pos.ne'
    have cross : (5:ℝ)*v=4*u := by
      rw [eq_div_iff nz] at eq
      linarith
    have integral : 5*v=4*u := by exact_mod_cast cross
    obtain ⟨j,eqv⟩ := ov
    omega
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp compact.isClosed.isOpen_compl (5/4:ℝ) outside
  refine ⟨8/5*r,by positivity,?_⟩
  intro T v count odds small
  let X := ∏ p∈T, (1+1/(v p:ℝ))
  have mem : X∈D := inside T v count odds
  have far : ¬ dist X (5/4) < r := fun lt => (ball (Metric.mem_ball.mpr lt)) mem
  change 8/5*X≤2 at small
  change 8/5*X≤2-8/5*r
  rw [Real.dist_eq,abs_of_nonpos (by linarith : X-5/4≤0)] at far
  linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter
open scoped Topology

theorem small_binary_component {δ : ℝ} (pos : 0<δ) :
    ∃ A : ℕ, ∀ a≥A, 1+1/(2:ℝ)^a ≤ 1+δ := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (lim.eventually_lt_const pos)
  exact ⟨A,fun a ha => by simpa [div_pow] using add_le_add_left (hA a ha).le 1⟩

theorem window_error_impossible {e δ b x t : ℝ} (ep : 0<e) (dp : 0≤δ)
    (d1 : δ≤1) (de : δ≤e/16) (xp : 0≤x) (tp : 0≤t)
    (small : x≤2-e) (bc : b≤1+δ) (tc : t≤1+δ) : b*x*t<2 := by
  have d2 : δ*δ≤δ := (mul_le_mul_of_nonneg_left d1 dp).trans_eq (mul_one _)
  have z : (1+δ)*(1+δ)≤1+3*δ := by nlinarith only [d2]
  have x2 : x≤2 := by linarith
  have term : x*(3*δ)≤2*(3*δ) := mul_le_mul_of_nonneg_right x2 (by positivity)
  calc
    b*x*t = x*(b*t) := by ring
    _ ≤ x*((1+δ)*(1+δ)) := mul_le_mul_of_nonneg_left (mul_le_mul bc tc tp (by linarith)) xp
    _ ≤ x*(1+3*δ) := mul_le_mul_of_nonneg_left z xp
    _ < 2 := by linarith [show x*(1+3*δ)=x+x*(3*δ) by ring]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem mem_window {n L p : ℕ} {S : Finset ℕ} :
    p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S))) ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ (p ≤ L ∨ p ∈ S) :=
  Finset.mem_filter

theorem window_prime {n L p : ℕ} {S : Finset ℕ} (hp : p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S)))) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_window.mp hp).1

theorem window_odd {n L p : ℕ} {S : Finset ℕ} (hp : p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S)))) : Odd p :=
  (window_prime hp).odd_of_ne_two (mem_window.mp hp).2.1

theorem window_pow_odd {n L p : ℕ} {S : Finset ℕ} (hp : p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S)))) :
    Odd (p ^ n.factorization p) := (window_odd hp).pow

theorem window_pow_pos {n L p : ℕ} {S : Finset ℕ} (hp : p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S)))) :
    0 < p ^ n.factorization p := pow_pos (window_prime hp).pos _

theorem window_card_le (n L : ℕ) (S : Finset ℕ) : ((n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S)))).card ≤ L + S.card := by
  have sub : (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S))) ⊆ Finset.Icc 1 L ∪ S := by
    intro p hp
    apply Finset.mem_union.mpr
    rcases (mem_window.mp hp).2.2.2.2 with small | exc
    · exact Or.inl (Finset.mem_Icc.mpr ⟨(window_prime hp).pos,small⟩)
    · exact Or.inr exc
  calc
    ((n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S)))).card ≤ (Finset.Icc 1 L ∪ S).card := Finset.card_le_card sub
    _ ≤ (Finset.Icc 1 L).card + S.card := Finset.card_union_le _ _
    _ = L + S.card := by simp

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- The normalized product from the archived proof of `NoThreeCount.log_balance`,
obtained directly from the unitary product and the prime factorization of `n`. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem real_unitary_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ) ^ n.factorization p)) = 2 := by
  have num : (∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ n.factorization p)) = 2 * (n : ℝ) := by
    exact_mod_cast prod_eq_two_mul h
  have den : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
    exact_mod_cast prod_primeFactors_pow_self h.2.ne'
  have nz (p : ℕ) (hp : p ∈ n.primeFactors) : (p : ℝ) ^ n.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  calc
    _ = ∏ p ∈ n.primeFactors, (1 + (p : ℝ) ^ n.factorization p) / (p : ℝ) ^ n.factorization p :=
      prod_congr rfl fun p hp => by rw [add_div, div_self (nz p hp), add_comm]
    _ = 2 := by
      rw [prod_div_distrib, num, den, mul_div_assoc, div_self (Nat.cast_ne_zero.mpr h.2.ne'), mul_one]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem simpleTail_spec {n L p : ℕ} (h : p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ L < r ∧ n.factorization r = 1))) :
    p ∈ n.primeFactors.erase 2 ∧ n.factorization p = 1 := by
  obtain ⟨pf,ne,_,_,_,one⟩ := mem_filter.mp h
  exact ⟨mem_erase.mpr ⟨ne,pf⟩,one⟩

theorem simpleTail_above {n L X : ℕ}
    (gap : ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 2 → n.factorization p = 1 → L < p → X < p)
    {p : ℕ} (mem : p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ L < r ∧ n.factorization r = 1))) : X < p := by
  obtain ⟨pf,ne,_,_,large,one⟩ := mem_filter.mp mem
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp pf
  exact gap p prime div ne one large

private theorem simple_iff_outside {n p : ℕ} {S : Finset ℕ}
    (spec : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (pf : p ∈ n.primeFactors) (ne : p≠2) :
    n.factorization p = 1 ↔ p ∉ S := by
  obtain ⟨prime,div,nz⟩ := Nat.mem_primeFactors.mp pf
  have pos := prime.factorization_pos_of_dvd nz div
  have iff : p ∈ S ↔ 2 ≤ n.factorization p := by
    rw [spec,prime.pow_dvd_iff_le_factorization nz]
    simp [prime,ne]
  rw [iff]
  omega

theorem repeated_subset_window {n L : ℕ} {S : Finset ℕ} (nonzero : n≠0)
    (three : n.factorization 3 = 1) (five : n.factorization 5 = 1)
    (spec : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) : S ⊆ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S))) := by
  intro p ps
  obtain ⟨prime,ne,square⟩ := (spec p).mp ps
  have pf := Nat.mem_primeFactors.mpr ⟨prime,(dvd_pow_self p (by decide : 2≠0)).trans square,nonzero⟩
  have rep : n.factorization p≠1 := fun hp => (simple_iff_outside spec pf ne).mp hp ps
  exact mem_window.mpr ⟨pf,ne,(fun h => rep (by simpa only [h] using three)),
    (fun h => rep (by simpa only [h] using five)),Or.inr ps⟩

private theorem joined_factors {n L : ℕ} {S : Finset ℕ} (nonzero : n ≠ 0) (two : 2 ∣ n)
    (three : n.factorization 3 = 1) (five : n.factorization 5 = 1)
    (spec : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) :
    insert 2 (insert 3 (insert 5 ((n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S))) ∪ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ L < r ∧ n.factorization r = 1))))) = n.primeFactors := by
  have t2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,nonzero⟩
  have t3 : 3 ∈ n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,three]; decide
  have t5 : 5 ∈ n.primeFactors := by rw [←Nat.support_factorization,Finsupp.mem_support_iff,five]; decide
  ext p
  simp only [mem_insert,mem_union]
  constructor
  · rintro (rfl|rfl|rfl|hp|hp)
    · exact t2
    · exact t3
    · exact t5
    · exact (mem_filter.mp hp).1
    · exact (mem_filter.mp hp).1
  · intro hp
    by_cases p2 : p=2
    · exact Or.inl p2
    by_cases p3 : p=3
    · exact Or.inr (Or.inl p3)
    by_cases p5 : p=5
    · exact Or.inr (Or.inr (Or.inl p5))
    apply Or.inr ∘ Or.inr ∘ Or.inr
    by_cases low : p ≤ L ∨ p ∈ S
    · exact Or.inl (mem_filter.mpr ⟨hp,p2,p3,p5,low⟩)
    · exact Or.inr (mem_filter.mpr ⟨hp,p2,p3,p5,lt_of_not_ge (fun h => low (Or.inl h)),
        (simple_iff_outside spec hp p2).mpr (fun h => low (Or.inr h))⟩)

theorem abundance_decomp {n L : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∣ n) (three : n.factorization 3 = 1) (five : n.factorization 5 = 1)
    (spec : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) :
    (1+1/(2:ℝ)^(padicValNat 2 n))*(8/5)*
      (∏ p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S))), (1+1/((p^n.factorization p : ℕ):ℝ)))*
      (∏ p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ L < r ∧ n.factorization r = 1)), (1+1/(p:ℝ))) = 2 := by
  let W := (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S)))
  let T := (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ L < r ∧ n.factorization r = 1))
  have wt : Disjoint W T := Finset.disjoint_left.mpr (by
    intro p pw pt
    obtain ⟨pf,ne,_,_,low⟩ := mem_filter.mp pw
    obtain ⟨_,_,_,_,above,one⟩ := mem_filter.mp pt
    exact low.elim (not_le_of_gt above) ((simple_iff_outside spec pf ne).mp one))
  have exc (p : ℕ) (h : p∈W∪T) : p≠2 ∧ p≠3 ∧ p≠5 := by
    rcases mem_union.mp h with h|h
    · obtain ⟨_,a,b,c,_⟩ := mem_filter.mp h
      exact ⟨a,b,c⟩
    · obtain ⟨_,a,b,c,_⟩ := mem_filter.mp h
      exact ⟨a,b,c⟩
  have e2 : 2∉W∪T := fun h => (exc _ h).1 rfl
  have e3 : 3∉W∪T := fun h => (exc _ h).2.1 rfl
  have e5 : 5∉W∪T := fun h => (exc _ h).2.2 rfl
  let f (p : ℕ) : ℝ := 1+1/(p:ℝ)^(n.factorization p)
  have full : (∏ p ∈ n.primeFactors,f p)=2 := real_unitary_balance hn
  have eq := joined_factors (L:=L) hn.2.ne' two three five spec
  change insert 2 (insert 3 (insert 5 (W∪T)))=n.primeFactors at eq
  rw [←eq,prod_insert (by simp [e2]),prod_insert (by simp [e3]),prod_insert e5,prod_union wt] at full
  have ft : (∏p∈T,f p)=∏p∈T,(1+1/(p:ℝ)) := prod_congr rfl (fun p h => by
    have one := (mem_filter.mp h).2.2.2.2.2
    simp [f,one])
  have fw : (∏p∈W,f p)=∏p∈W,(1+1/((p^n.factorization p:ℕ):ℝ)) := by simp [f]
  have f2 : f 2=1+1/(2:ℝ)^(padicValNat 2 n) := by simp [f,Nat.factorization_def n Nat.prime_two]
  have f3 : f 3=4/3 := by norm_num [f,three]
  have f5 : f 5=6/5 := by norm_num [f,five]
  rw [ft,fw,f2,f3,f5] at full
  change _*_*((∏p∈W,(1+1/((p^n.factorization p:ℕ):ℝ))))*(∏p∈T,(1+1/(p:ℝ)))=2
  linarith only [full]

/-- The partial odd product is bounded by the full unitary abundancy. -/
theorem window_abundance_le_two {n L : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (two : 2 ∣ n) (three : n.factorization 3 = 1) (five : n.factorization 5 = 1)
    (spec : ∀q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) :
    (8/5:ℝ)*(∏ p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S))), (1+1/((p^n.factorization p : ℕ):ℝ))) ≤ 2 := by
  let B := 1+1/(2:ℝ)^(padicValNat 2 n)
  let V := (8/5:ℝ)*(∏ p ∈ (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S))), (1+1/((p^n.factorization p : ℕ):ℝ)))
  let T := ∏p∈(n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ L < r ∧ n.factorization r = 1)),(1+1/(p:ℝ))
  have b1 : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have t1 : 1 ≤ T := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have xpos : 0 ≤ V := by dsimp [V]; positivity
  have eq : B*V*T=2 := by
    simpa only [B,V,T,mul_assoc] using abundance_decomp (L:=L) hn two three five spec
  calc V = 1*V*1 := by simp
       _ ≤ B*V*T := mul_le_mul (mul_le_mul_of_nonneg_right b1 xpos) t1 (by norm_num)
         (mul_nonneg (by linarith only [b1]) xpos)
       _ = 2 := eq

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Uniform reciprocal tails for finite sets whose prime counts grow
polynomially in the binary logarithm of the cutoff. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem reciprocal_tail_from_count (P : Finset ℕ) (k m : ℕ)
    (count : ∀ X, (P.filter (fun p => p < X)).card ≤ (Nat.log 2 X + 1)^k) :
    (∑ p ∈ P.filter (fun p => 2^m ≤ p), (1:ℝ)/p) ≤
      ∑' j : ℕ, 4 * ((j+m:ℕ):ℝ)^k * (1/2:ℝ)^(j+m) := by
  classical
  let T := P.filter (fun p => 2^m ≤ p)
  let idx := fun p : ℕ => Nat.log 2 p + 2 - m
  let I := T.image idx
  let f := fun i : ℕ => 4 * (i:ℝ)^k * (1/2:ℝ)^i
  have summable : Summable f := by
    simpa only [f, mul_assoc] using
      (summable_pow_mul_geometric_of_norm_lt_one k (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left 4
  change (∑ p ∈ T, (1:ℝ)/p) ≤ ∑' j : ℕ, f (j+m)
  have ind {p : ℕ} (hp : p ∈ T) : idx p + m = Nat.log 2 p + 2 := by
    have h := (Finset.mem_filter.mp hp).2
    have nz : p ≠ 0 := ne_of_gt ((by positivity : 0 < 2^m).trans_le h)
    have hm : m ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) h
    dsimp [idx]
    omega
  calc _ = ∑ j ∈ I, ∑ p ∈ T.filter (fun p => idx p = j), (1:ℝ)/p :=
           (sum_fiberwise_of_maps_to (fun _ hp => mem_image_of_mem idx hp) _).symm
       _ ≤ ∑ j ∈ I, f (j+m) := by
          apply sum_le_sum
          intro j hj
          obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
          let t := Nat.log 2 q
          have he := ind hq
          change idx q + m = t + 2 at he
          let B := T.filter (fun p => idx p = idx q)
          have log_eq {p : ℕ} (hp : p ∈ B) : Nat.log 2 p = t := by
            obtain ⟨inT, eq⟩ := mem_filter.mp hp
            have hh := ind inT
            omega
          have subset : B ⊆ P.filter (fun p => p < 2^(t+1)) := by
            intro p hp
            exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,
              (log_eq hp) ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 2) p⟩
          have cardB : B.card ≤ (t+2)^k := by
            simpa [Nat.log_pow (by decide : 1 < 2)] using
              (card_le_card subset).trans (count (2^(t+1)))
          have bound {p : ℕ} (hp : p ∈ B) : (1:ℝ)/p ≤ (1/2:ℝ)^t := by
            have lo := (mem_filter.mp (mem_filter.mp hp).1).2
            have nz : p ≠ 0 := ne_of_gt ((by positivity : 0 < 2^m).trans_le lo)
            have low : 2^t ≤ p := (log_eq hp) ▸ Nat.pow_log_le_self 2 nz
            rw [one_div_pow]
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast low
          change (∑ p ∈ B, (1:ℝ)/p) ≤ _
          calc _ ≤ ∑ _p ∈ B, (1/2:ℝ)^t := sum_le_sum fun p hp => bound hp
               _ = (B.card:ℝ) * (1/2:ℝ)^t := by simp
               _ ≤ ((t+2:ℕ):ℝ)^k * (1/2:ℝ)^t :=
                 mul_le_mul_of_nonneg_right (by exact_mod_cast cardB) (by positivity)
               _ = f (idx q + m) := by rw [he]; simp [f, pow_add]; ring
       _ ≤ _ := ((summable_nat_add_iff m).mpr summable).sum_le_tsum I
         (fun i _ => by dsimp [f]; positivity)

theorem mass_cutoff (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℕ, ∀ T : Finset ℕ, (∀ p∈T,X≤p) →
      (∀ Y : ℕ, (T.filter (fun p => p<Y)).card ≤ (Nat.log 2 Y+1)^d) →
      (∑ p∈T,(1:ℝ)/p) < ε := by
  let f := fun i : ℕ => 4 * (i:ℝ)^d * (1/2:ℝ)^i
  obtain ⟨M, lim⟩ := Filter.eventually_atTop.mp ((tendsto_sum_nat_add f).eventually_lt_const hε)
  refine ⟨2^M,?_⟩
  intro T above count
  have eq : T.filter (fun p => 2^M≤p) = T := Finset.filter_true_of_mem above
  have bound := reciprocal_tail_from_count T d M count
  rw [eq] at bound
  exact bound.trans_lt (lim M le_rfl)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Counts of simple odd prime divisors by cutoff, adapted from the accepted Graham chain proof. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

theorem path_count_core (P R : Finset ℕ) (g : ℕ → ℕ) (X : ℕ)
    (pr : ∀ q ∈ P, 2 ≤ q) (lt : ∀ q ∈ P, q < X)
    (roots : ∀ q ∈ P, g q ∉ P → q ∈ R)
    (inj : ∀ q ∈ P, ∀ r ∈ P, g q ∈ P → g q = g r → q = r)
    (double : ∀ q ∈ P, g q ∈ P → 2*g q ≤ q+1) :
    P.card ≤ (Nat.log 2 X+1)*R.card := by
  classical
  let layer : ℕ → Finset ℕ := Nat.rec (P.filter fun q => g q ∉ P)
    (fun _ L => P.filter fun q => g q ∈ L)
  have sub (k : ℕ) : layer k ⊆ P := by
    cases k <;> exact Finset.filter_subset _ _
  have width (k : ℕ) : (layer k).card ≤ R.card := by
    induction k with
    | zero =>
      apply Finset.card_le_card
      intro q hq
      obtain ⟨mem, tip⟩ := Finset.mem_filter.mp hq
      exact roots q mem tip
    | succ k ih =>
      refine le_trans (Finset.card_le_card_of_injOn g ?_ ?_) ih
      · intro q hq
        exact (Finset.mem_filter.mp hq).2
      · intro q hq r hr e
        obtain ⟨mem,child⟩ := Finset.mem_filter.mp hq
        exact inj q mem r (Finset.mem_filter.mp hr).1 (sub k child) e
  have in_layer : ∀ q ∈ P, ∃ k, q ∈ layer k := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hq
      by_cases step : g q ∈ P
      · have lo := pr (g q) step
        have dbl := double q hq step
        obtain ⟨k,hk⟩ := ih (g q) (by omega) step
        exact ⟨k+1,Finset.mem_filter.mpr ⟨hq,hk⟩⟩
      · exact ⟨0,Finset.mem_filter.mpr ⟨hq,step⟩⟩
  have size (k q : ℕ) (hq : q ∈ layer k) : 2^k ≤ q-1 := by
    induction k generalizing q with
    | zero =>
      have lo := pr q (sub 0 hq)
      simp only [pow_zero]
      omega
    | succ k ih =>
      obtain ⟨mem,child⟩ := Finset.mem_filter.mp hq
      have gm := sub k child
      have dbl := double q mem gm
      have lo := pr (g q) gm
      have prev := ih (g q) child
      rw [pow_succ]
      omega
  let D := Nat.log 2 X + 1
  have cover : P ⊆ (Finset.range D).biUnion layer := by
    intro q hq
    obtain ⟨k,hk⟩ := in_layer q hq
    have low := size k q hk
    have high := lt q hq
    have depth : k ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) (low.trans (by omega))
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le depth),hk⟩
  calc
    P.card ≤ ((Finset.range D).biUnion layer).card := Finset.card_le_card cover
    _ ≤ ∑ k ∈ Finset.range D, (layer k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range D, R.card := Finset.sum_le_sum fun k _ => width k
    _ = _ := by simp [D]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

theorem smooth_count (R S : Finset ℕ) (X : ℕ) (b : ∀ q ∈ R, q < X)
    (sm : ∀ q ∈ R, (q+1).primeFactors ⊆ insert 2 S) :
    R.card ≤ (Nat.log 2 X + 1)^(S.card+1) := by
  classical
  let T := insert 2 S
  have bound (q : ℕ) (hq : q ∈ R) (p : ℕ) : (q+1).factorization p ≤ Nat.log 2 X := by
    by_cases hp : p.Prime
    · apply Nat.le_log_of_pow_le (by decide)
      calc
        2^(q+1).factorization p ≤ p^(q+1).factorization p := Nat.pow_le_pow_left hp.two_le _
        _ ≤ q+1 := Nat.le_of_dvd (Nat.succ_pos q)
          ((hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero q)).mpr le_rfl)
        _ ≤ X := b q hq
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  let code (q : R) (p : T) : Fin (Nat.log 2 X + 1) :=
    ⟨(q.val+1).factorization p.val, Nat.lt_succ_of_le (bound q q.property p)⟩
  have inj : Function.Injective code := by
    intro q r h
    apply Subtype.ext
    apply Nat.succ.inj
    apply Nat.eq_of_factorization_eq (Nat.succ_ne_zero _) (Nat.succ_ne_zero _)
    intro p
    by_cases hp : p ∈ T
    · exact congrArg Fin.val (congrFun h ⟨p,hp⟩)
    · have off (z : R) : (z.val+1).factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using (fun hr => hp (sm z z.property hr))
      rw [off q, off r]
  calc
    R.card ≤ (Nat.log 2 X + 1)^T.card := by
      simpa using Fintype.card_le_of_injective code inj
    _ ≤ (Nat.log 2 X + 1)^(S.card+1) :=
      Nat.pow_le_pow_right (by omega) (Finset.card_insert_le 2 S)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem simple_forest {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (two : 2 ∣ n) (X : ℕ) :
    let V := (n.primeFactors.erase 2).filter (fun q ↦ n.factorization q=1 ∧ q<X)
    ∃ g : ℕ → ℕ,
      (∀ q ∈ V, q.Prime ∧ q ≠ 2) ∧
      (∀ q ∈ V, g q ∉ V → (q+1).primeFactors ⊆ insert 2 S) ∧
      (∀ q ∈ V, ∀ r ∈ V, g q ∈ V → g q = g r → q=r) ∧
      (∀ q ∈ V, g q ∈ V → 2*g q ≤ q+1) := by
  classical
  let V := (n.primeFactors.erase 2).filter (fun q ↦ n.factorization q=1 ∧ q<X)
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h hs two
  obtain ⟨cl,_,uni,_⟩ := facts hP hK E
  obtain ⟨g,hg⟩ := exists_child S
  have members (q) : q ∈ V ↔ q ∈ P ∧ q<X := by
    constructor
    · intro mem
      obtain ⟨q0,e,lt⟩ := Finset.mem_filter.mp mem
      obtain ⟨ne,pf⟩ := Finset.mem_erase.mp q0
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pf
      have ns : q ∉ S := by
        intro qs
        have large := (pr.pow_dvd_iff_le_factorization h.2.ne').mp ((hs q).mp qs).2.2
        omega
      exact ⟨(pm q).mpr ⟨pr,ne,dv,ns⟩,lt⟩
    · rintro ⟨mem,lt⟩
      obtain ⟨pr,ne,dv,ns⟩ := (pm q).mp mem
      have pf := Nat.mem_primeFactors.mpr ⟨pr,dv,h.2.ne'⟩
      have one : 1 ≤ n.factorization q := (pr.pow_dvd_iff_le_factorization h.2.ne').mp (by simpa using dv : q^1 ∣ n)
      have small : ¬2 ≤ n.factorization q := fun big ↦ ns ((hs q).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr big⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,pf⟩,by omega,lt⟩
  have smallp (q) (hq : q ∈ V) := hP q ((members q).mp hq).1
  have child (q) (hq : q ∈ V) (not1 : g q ≠ 1) : g q ∈ V := by
    obtain ⟨pr,ne,ns⟩ := (hg q).2.2.1 not1
    have edge := (hg q).1
    have size := two_mul_le pr ne (smallp q hq).1 (smallp q hq).2 edge
    have lo := pr.two_le
    obtain ⟨qP,lt⟩ := (members q).mp hq
    exact (members _).mpr ⟨cl _ pr ne ns _ qP edge,by omega⟩
  refine ⟨g,smallp,?_,?_,?_⟩
  · intro q qp out
    have one : g q = 1 := by by_contra no; exact out (child q qp no)
    intro r hr
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    by_cases eq : r=2
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert.mpr (Or.inr ((hg q).2.1 one r pr eq dv))
  · intro q hq r hr ch eq
    have not1 := (smallp (g q) ch).1.ne_one
    obtain ⟨pr,ne,ns⟩ := (hg q).2.2.1 not1
    exact uni _ pr ne ns q ((members q).mp hq).1 r ((members r).mp hr).1 (hg q).1 (eq ▸ (hg r).1)
  · intro q hq ch
    exact two_mul_le (smallp _ ch).1 (smallp _ ch).2 (smallp _ hq).1 (smallp _ hq).2 (hg q).1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/-- The simple odd prime divisors below `X` have uniformly polylogarithmic count.
Adapted from the accepted `Erdos1052PathCount.polylog_bound` in reduction
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1.R1`.
The decreasing chains follow Graham's argument for squarefree odd part. -/
theorem simple_count {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (two : 2 ∣ n) (X : ℕ) :
    ((n.primeFactors.erase 2).filter (fun q => n.factorization q=1 ∧ q<X)).card ≤
      (Nat.log 2 X+1)^(S.card+2) := by
  classical
  let V := (n.primeFactors.erase 2).filter (fun q => n.factorization q=1 ∧ q<X)
  let R := V.filter (fun q => (q+1).primeFactors ⊆ insert 2 S)
  obtain ⟨g,prime,ends,inj,double⟩ := simple_forest hn hs two X
  have lt (q : ℕ) (hq : q ∈ V) : q < X := (Finset.mem_filter.mp hq).2.2
  have size := path_count_core V R g X (fun q hq => (prime q hq).1.two_le) lt
    (fun q hq outside => Finset.mem_filter.mpr ⟨hq,ends q hq outside⟩) inj double
  have width := smooth_count R S X (fun q hq => lt q (Finset.mem_filter.mp hq).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have total := size.trans (Nat.mul_le_mul_left _ width)
  simpa only [pow_succ _ (S.card+1), Nat.mul_comm] using total

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- The reciprocal mass of the large simple primes is uniformly small when
the number of repeated odd primes is bounded, even if those primes vary. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem simple_mass_cutoff (s : ℕ) {ε : ℝ} (hp : 0<ε) :
    ∃ X : ℕ, ∀ (n : ℕ) (S T : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2 ∣ n → S.card ≤ s →
      (∀p∈T,p∈n.primeFactors.erase 2 ∧ n.factorization p=1) →
      (∀p∈T,X≤p) → (∑p∈T,(1:ℝ)/p)<ε := by
  obtain ⟨X,hX⟩ := mass_cutoff (s+2) hp
  refine ⟨X,?_⟩
  intro n S T hn hS two card simple big
  apply hX T big
  intro Y
  have sub : T.filter (fun p => p<Y) ⊆
      (n.primeFactors.erase 2).filter (fun p => n.factorization p=1 ∧ p<Y) := by
    intro p hp
    obtain ⟨pt,lt⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(simple p pt).1,(simple p pt).2,lt⟩
  exact (card_le_card sub).trans ((simple_count hn hS two Y).trans
    (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The same cutoff applies to the product of the abundances of arbitrarily
chosen large simple divisors. -/
theorem simple_product_cutoff (s : ℕ) {ε : ℝ} (hp : 0<ε) :
    ∃ X : ℕ, ∀ (n : ℕ) (S T : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2 ∣ n → S.card ≤ s →
      (∀p∈T,p∈n.primeFactors.erase 2 ∧ n.factorization p=1) →
      (∀p∈T,X≤p) → (∏p∈T,(1+(1:ℝ)/p))<Real.exp ε := by
  obtain ⟨X,hX⟩ := simple_mass_cutoff s hp
  refine ⟨X,?_⟩
  intro n S T hn hS two card simple big
  calc
    (∏p∈T,(1+(1:ℝ)/p)) ≤ ∏p∈T,Real.exp ((1:ℝ)/p) := by
      apply prod_le_prod (fun _ _ => by positivity)
      exact fun p _ => by simpa [add_comm] using Real.add_one_le_exp ((1:ℝ)/p)
    _ = Real.exp (∑p∈T,(1:ℝ)/p) := (Real.exp_sum ..).symm
    _ < Real.exp ε := Real.exp_lt_exp.mpr (hX n S T hn hS two card simple big)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem simple_window_discovery (k L : ℕ) :
    ∃ X A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      2∣n → n.factorization 3=1 → n.factorization 5=1 →
      (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card≤k → A<padicValNat 2 n →
      ∃ p∈(n.primeFactors.erase 2).filter (fun q => n.factorization q=1), L<p ∧ p≤X := by
  classical
  obtain ⟨e,ep,gap⟩ := window_gap (L+k)
  let δ := min 1 (e/16)
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have logpos : 0<Real.log (1+δ) := Real.log_pos (by linarith)
  obtain ⟨X,tailbound⟩ := simple_product_cutoff k logpos
  obtain ⟨A,bb⟩ := small_binary_component dp
  refine ⟨X,A,?_⟩
  intro n S hn two three five spec card binary
  by_contra missing
  let W := (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ (r ≤ L ∨ r ∈ S)))
  let T := (n.primeFactors.filter (fun r => r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 5 ∧ L < r ∧ n.factorization r = 1))
  let v := fun p : ℕ => p^(n.factorization p)
  let x : ℝ := 8/5 * ∏p∈W,(1+1/(v p:ℝ))
  let b : ℝ := 1+1/(2:ℝ)^(padicValNat 2 n)
  let t : ℝ := ∏p∈T,(1+1/(p:ℝ))
  have bal : b*x*t=2 := by
    simpa only [x,b,t,W,T,v,←mul_assoc] using abundance_decomp (L:=L) hn two three five spec
  have tp : 0≤t := by dsimp [t]; positivity
  have xp : 0≤x := by dsimp [x]; positivity
  have xmax : x≤2 := window_abundance_le_two hn two three five spec
  have wc : W.card≤L+k := (window_card_le n L S).trans (Nat.add_le_add_left card L)
  have short : x≤2-e := gap W v wc (fun _ h => window_pow_odd h) xmax
  have simple (p : ℕ) (hp : p∈T) : p∈n.primeFactors.erase 2 ∧ n.factorization p=1 := by
    exact simpleTail_spec hp
  have big (p : ℕ) (hp : p∈T) : X≤p := by
    have low := (Finset.mem_filter.mp hp).2.2.2.2.1
    by_contra! little
    exact missing ⟨p,Finset.mem_filter.mpr (simple p hp),low,little.le⟩
  have tc : t≤1+δ := by
    have h := tailbound n S T hn spec two card simple big
    rw [Real.exp_log (by linarith)] at h
    exact h.le
  have impossible := window_error_impossible ep dp.le (min_le_left ..) (min_le_right ..)
    xp tp short (bb _ binary.le) tc
  linarith

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- A uniformly bounded family of finite sets that escapes every cutoff has a
fixed proper core. All other elements can simultaneously exceed any cutoff. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

private theorem finite_color {α β : Type*} (C : Finset β) (color : α → β)
    (P : α → Prop) (w : α → ℕ) (cover : ∀ i, P i → color i ∈ C)
    (growth : ∀ B, ∃ i, P i ∧ B < w i) :
    ∃ c ∈ C, ∀ B, ∃ i, P i ∧ color i = c ∧ B < w i := by
  classical
  by_contra! all
  let b (c : β) := if h : c ∈ C then (all c h).choose else 0
  obtain ⟨i,hi,above⟩ := growth (C.sup b)
  have hc := cover i hi
  have below : w i ≤ b (color i) := by
    simpa [b,hc] using (all (color i) hc).choose_spec i hi rfl
  exact above.not_ge (below.trans (Finset.le_sup hc))

theorem escaping_support {α : Type*} (P : α → Finset ℕ → Prop) (a : α → ℕ)
    (U : Finset ℕ) (k : ℕ)
    (growth : ∀ B : ℕ, ∃ i S, P i S ∧ U ⊆ S ∧ S.card ≤ k ∧
      B < a i ∧ ∃ p ∈ S, B < p) :
    ∃ d ≤ k, ∃ T : Finset ℕ, U ⊆ T ∧ T.card < d ∧
      ∀ B : ℕ, ∃ i S, P i S ∧ B < a i ∧ S.card = d ∧ T ⊆ S ∧
        (∃ p ∈ S, B < p) ∧ ∀ p ∈ S \ T, B < p := by
  classical
  let ok (z : α × Finset ℕ) := P z.1 z.2 ∧ U ⊆ z.2 ∧ z.2.card ≤ k
  let w (z : α × Finset ℕ) := min (a z.1) (z.2.sup id)
  have unbounded (B : ℕ) : ∃ z, ok z ∧ B < w z := by
    obtain ⟨i,S,pred,sub,card,ha,p,hp,big⟩ := growth B
    exact ⟨(i,S),⟨pred,sub,card⟩,lt_min ha (big.trans_le (Finset.le_sup (f:=id) hp))⟩
  obtain ⟨d,hd,cofinal⟩ := finite_color (range (k+1)) (fun z : α × Finset ℕ => z.2.card)
    ok w (fun z hz => mem_range.mpr (by have h := hz.2.2; omega)) unbounded
  let forced (T : Finset ℕ) :=
    ∀ B : ℕ, ∃ z, ok z ∧ z.2.card = d ∧ T ⊆ z.2 ∧ B < w z
  have base : forced U := by
    intro B
    obtain ⟨z,hz,sz,above⟩ := cofinal B
    exact ⟨z,hz,sz,hz.2.1,above⟩
  have core_le {T : Finset ℕ} (valid : forced T) : T.card ≤ d := by
    obtain ⟨z,_,sz,sub,_⟩ := valid 0
    exact (card_le_card sub).trans_eq sz
  let good (n : ℕ) := ∃ T : Finset ℕ, U ⊆ T ∧ T.card = n ∧ forced T
  have initial : good U.card := ⟨U,Subset.rfl,rfl,base⟩
  obtain ⟨T,hU,maximal,realize⟩ := Nat.findGreatest_spec (P:=good) (core_le base) initial
  have proper : T.card < d := by
    obtain ⟨z,_,sz,sub,above⟩ := realize (T.sup id)
    by_contra! le
    have eq : T = z.2 := eq_of_subset_of_card_le sub (sz.le.trans le)
    have tooLarge := above.trans_le (min_le_right (a z.1) (z.2.sup id))
    rw [eq] at tooLarge
    exact (lt_irrefl _) tooLarge
  have bounded (p : ℕ) (outside : p ∉ T) :
      ∃ c : ℕ, ∀ z, ok z → z.2.card = d → insert p T ⊆ z.2 → w z ≤ c := by
    have notForced : ¬ forced (insert p T) := by
      intro bigger
      have good' : good (insert p T).card := ⟨insert p T,hU.trans (subset_insert ..),rfl,bigger⟩
      have upper := Nat.le_findGreatest (P:=good) (core_le bigger) good'
      rw [card_insert_of_notMem outside,←maximal] at upper
      omega
    change ¬ ∀ c : ℕ, ∃ z, ok z ∧ z.2.card = d ∧ insert p T ⊆ z.2 ∧ c < w z at notForced
    push Not at notForced
    exact notForced
  refine ⟨d,by have h := mem_range.mp hd; omega,T,hU,proper,?_⟩
  intro B
  let small := range (B+1) \ T
  let cutoff (p : ℕ) := if hp : p ∈ small then (bounded p (mem_sdiff.mp hp).2).choose else 0
  obtain ⟨z,hz,sz,sub,above⟩ := realize (max B (small.sup cutoff))
  have aboveB : B < w z := (le_max_left ..).trans_lt above
  have escaped : ∀ p ∈ z.2 \ T, B < p := by
    intro p hp
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hp
    by_contra! low
    have hm : p ∈ small := mem_sdiff.mpr ⟨mem_range.mpr (by omega),ht⟩
    have stop : w z ≤ cutoff p := by
      simpa [cutoff,hm] using (bounded p ht).choose_spec z hz sz (insert_subset hs sub)
    exact above.not_ge (stop.trans ((Finset.le_sup (f:=cutoff) hm).trans (le_max_right ..)))
  have outside : ∃ p ∈ z.2, p ∉ T := by
    by_contra! none
    have smaller := Finset.card_le_card none
    omega
  obtain ⟨p,mem,out⟩ := outside
  exact ⟨z.1,z.2,hz.1,aboveB.trans_le (min_le_left ..),sz,sub,
    ⟨p,mem,escaped p (mem_sdiff.mpr ⟨mem,out⟩)⟩,escaped⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- An unbounded natural-valued weight is unbounded on at least one of finitely many colors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

theorem cofinal_color {α β : Type*} (C : Finset β) (color : α → β) (P : α → Prop)
    (w : α → ℕ) (cover : ∀ i, P i → color i ∈ C) (growth : ∀ B, ∃ i, P i ∧ B < w i) :
    ∃ c ∈ C, ∀ B, ∃ i, P i ∧ color i = c ∧ B < w i := by
  classical
  by_contra! bounds
  let b (c : β) := if h : c ∈ C then (bounds c h).choose else 0
  obtain ⟨i, hi, above⟩ := growth (C.sup b)
  have hc := cover i hi
  have below : w i ≤ b (color i) := by
    simpa [b, hc] using (bounds (color i) hc).choose_spec i hi rfl
  exact above.not_ge (below.trans (Finset.le_sup hc))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Diagonal witnesses with strictly increasing weights and nested prefix constraints. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

theorem prefix_examples {α β γ : Type*} [Membership β γ] (P : α → Prop) (w : α → ℕ)
    (f : ℕ → β) (S : α → γ)
    (h : ∀ n B, ∃ i : α, P i ∧ B < w i ∧ ∀ j < n, f j ∈ S i) :
    ∃ e : ℕ → α, StrictMono (fun n => w (e n)) ∧ (∀ n, P (e n)) ∧
      (∀ n, n < w (e n)) ∧ ∀ n j, j ≤ n → f j ∈ S (e n) := by
  classical
  let pick (n B : ℕ) := (h (n+1) B).choose
  have spec (n B) : P (pick n B) ∧ B < w (pick n B) ∧ ∀ j ≤ n, f j ∈ S (pick n B) := by
    obtain ⟨ok, above, contains⟩ := (h (n+1) B).choose_spec
    exact ⟨ok, above, fun j hj => contains j (by omega)⟩
  let e : ℕ → α := Nat.rec (pick 0 0) (fun n x => pick (n+1) (max (n+1) (w x)))
  have all (n : ℕ) : P (e n) ∧ n < w (e n) ∧ ∀ j ≤ n, f j ∈ S (e n) := by
    cases n with
    | zero => exact spec 0 0
    | succ n =>
      obtain ⟨ok, above, contains⟩ := spec (n+1) (max (n+1) (w (e n)))
      exact ⟨ok, lt_of_le_of_lt (le_max_left _ _) above, contains⟩
  refine ⟨e, strictMono_nat_of_lt_succ ?_, fun n => (all n).1,
    fun n => (all n).2.1, fun n => (all n).2.2⟩
  intro n
  exact lt_of_le_of_lt (le_max_right _ _) (spec (n+1) (max (n+1) (w (e n)))).2.1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- A uniform finite window beyond every cutoff admits an increasing sequence
whose finite prefixes occur together at arbitrarily large weights. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

/-- Extend a cofinally occurring finite set by a single label above a chosen
cutoff, while preserving cofinal occurrence of the enlarged prefix. -/
theorem extend_persistent {α : Type*} (P : α → Prop) (w : α → ℕ)
    (S : α → Finset ℕ) (T : Finset ℕ) (L : ℕ)
    (frequent : ∀ B : ℕ, ∃ i, P i ∧ T ⊆ S i ∧ B < w i)
    (window : ∃ U A : ℕ, ∀ i, P i → A < w i → ∃ p ∈ S i, L < p ∧ p ≤ U) :
    ∃ p : ℕ, L < p ∧ ∀ B : ℕ, ∃ i, P i ∧ insert p T ⊆ S i ∧ B < w i := by
  classical
  obtain ⟨U,A,found⟩ := window
  let ok (z : α × ℕ) := P z.1 ∧ T ⊆ S z.1 ∧ z.2 ∈ S z.1 ∧ L < z.2 ∧ z.2 ≤ U
  have cover (z : α × ℕ) (hz : ok z) : z.2 ∈ Ioc L U := mem_Ioc.mpr hz.2.2.2
  have grow (B : ℕ) : ∃ z, ok z ∧ B < w z.1 := by
    obtain ⟨i,hi,sub,big⟩ := frequent (max A B)
    obtain ⟨p,mem,lo,up⟩ := found i hi ((le_max_left A B).trans_lt big)
    exact ⟨(i,p),⟨hi,sub,mem,lo,up⟩,(le_max_right A B).trans_lt big⟩
  obtain ⟨p,hp,cof⟩ := cofinal_color (Ioc L U) Prod.snd ok (fun z => w z.1) cover grow
  refine ⟨p,(mem_Ioc.mp hp).1,?_⟩
  intro B
  obtain ⟨z,hz,eq,big⟩ := cof B
  exact ⟨z.1,hz.1,insert_subset (eq ▸ hz.2.2.1) hz.2.1,big⟩

theorem persistent_prefixes {α : Type*} (P : α → Prop) (w : α → ℕ) (S : α → Finset ℕ)
    (growth : ∀ B : ℕ, ∃ i, P i ∧ B < w i)
    (window : ∀ L : ℕ, ∃ U A : ℕ, ∀ i, P i → A < w i →
      ∃ p ∈ S i, L < p ∧ p ≤ U) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n B : ℕ, ∃ i,
      P i ∧ B < w i ∧ ∀ j < n, f j ∈ S i := by
  classical
  let frequent (T : Finset ℕ) := ∀ B : ℕ, ∃ i, P i ∧ T ⊆ S i ∧ B < w i
  have empty : frequent ∅ := by
    intro B
    obtain ⟨i,hi,big⟩ := growth B
    exact ⟨i,hi,empty_subset _,big⟩
  have extension (T : {T : Finset ℕ // frequent T}) :
      ∃ p, T.val.sup id < p ∧ frequent (insert p T.val) :=
    extend_persistent P w S T.val (T.val.sup id) T.property (window _)
  choose next valid using extension
  let extend (T : {T : Finset ℕ // frequent T}) : {T : Finset ℕ // frequent T} :=
    ⟨insert (next T) T.val,(valid T).2⟩
  let cores (n : ℕ) : {T : Finset ℕ // frequent T} :=
    Nat.rec (motive:=fun _ => {T : Finset ℕ // frequent T}) ⟨∅,empty⟩ (fun _ t => extend t) n
  let f (n : ℕ) := next (cores n)
  have step (n : ℕ) : (cores (n+1)).val = insert (f n) (cores n).val := rfl
  have previous (n : ℕ) : ∀ j < n, f j ∈ (cores n).val := by
    induction n with
    | zero => omega
    | succ n ih =>
      intro j hj
      rw [step]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
      · exact mem_insert_of_mem (ih j lt)
      · exact mem_insert_self ..
  refine ⟨f,strictMono_nat_of_lt_succ (fun n => ?_),?_⟩
  · have mem := previous (n+1) n (Nat.lt_succ_self n)
    exact (Finset.le_sup (f:=id) mem).trans_lt (valid (cores (n+1))).1
  · intro n B
    obtain ⟨i,hi,sub,big⟩ := (cores n).property B
    exact ⟨i,hi,big,fun j hj => sub (previous n j hj)⟩

theorem persistent_subsequence {α : Type*} (P : α → Prop) (w : α → ℕ) (S : α → Finset ℕ)
    (growth : ∀ B : ℕ, ∃ i, P i ∧ B < w i)
    (window : ∀ L : ℕ, ∃ U A : ℕ, ∀ i, P i → A < w i →
      ∃ p ∈ S i, L < p ∧ p ≤ U) :
    ∃ (f : ℕ → ℕ) (e : ℕ → α), StrictMono f ∧
      StrictMono (fun n => w (e n)) ∧ (∀ n, P (e n)) ∧ (∀ n, n < w (e n)) ∧
      ∀ n j, j ≤ n → f j ∈ S (e n) := by
  obtain ⟨f,inc,frequent⟩ := persistent_prefixes P w S growth window
  obtain ⟨e,spec⟩ := prefix_examples P w f S frequent
  exact ⟨f,e,inc,spec⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Extract a single sequence of examples along which the moving support escapes
its fixed core and a growing prefix of simple primes occurs. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem combined_escape {α : Type*} (P : α → Finset ℕ → Prop) (a : α → ℕ)
    (simple : α → Finset ℕ) (U : Finset ℕ) (k : ℕ)
    (contained : ∀ n S, P n S → U ⊆ S)
    (bounded : ∀ n S, P n S → S.card ≤ k)
    (primes : ∀ n S, P n S → ∀ p ∈ simple n, p.Prime)
    (window : ∀ L : ℕ, ∃ upper A : ℕ, ∀ n S, P n S → A < a n →
      ∃ p ∈ simple n, L < p ∧ p ≤ upper)
    (growth : ∀ B : ℕ, ∃ n S, P n S ∧ B < a n ∧ ∃ q ∈ S, B < q) :
    ∃ d ≤ k, ∃ T : Finset ℕ, U ⊆ T ∧ T.card < d ∧
      ∃ (f : ℕ → ℕ) (n : ℕ → α) (S : ℕ → Finset ℕ),
        StrictMono f ∧ (∀ j, (f j).Prime) ∧
        (∀ i, P (n i) (S i) ∧ i < a (n i) ∧ (S i).card = d ∧ T ⊆ S i ∧
          (∃ q ∈ S i, i < q) ∧ ∀ q ∈ S i \ T, i < q) ∧
        ∀ i j, j ≤ i → f j ∈ simple (n i) := by
  classical
  obtain ⟨d,dk,T,base,proper,realize⟩ := escaping_support P a U k (by
    intro B
    obtain ⟨n,S,hp,above,big⟩ := growth B
    exact ⟨n,S,hp,contained n S hp,bounded n S hp,above,big⟩)
  -- The weight is the escaping cutoff, so it is below the exponent and every
  -- element of the moving support outside T in that same example.
  let ready (z : ℕ × α × Finset ℕ) :=
    P z.2.1 z.2.2 ∧ z.1 < a z.2.1 ∧ z.2.2.card = d ∧ T ⊆ z.2.2 ∧
      (∃ q ∈ z.2.2, z.1 < q) ∧ ∀ q ∈ z.2.2 \ T, z.1 < q
  have cofinal (B : ℕ) : ∃ z, ready z ∧ B < z.1 := by
    obtain ⟨n,S,hp,above,card,sub,big,tail⟩ := realize (B+1)
    exact ⟨(B+1,n,S),⟨hp,above,card,sub,big,tail⟩,Nat.lt_succ_self B⟩
  have windows (L : ℕ) : ∃ upper A : ℕ, ∀ z, ready z → A < z.1 →
      ∃ p ∈ simple z.2.1, L < p ∧ p ≤ upper := by
    obtain ⟨upper,A,discover⟩ := window L
    exact ⟨upper,A,fun z hz high => discover z.2.1 z.2.2 hz.1 (high.trans hz.2.1)⟩
  obtain ⟨f,e,inc,_,valid,above,marked⟩ :=
    persistent_subsequence ready Prod.fst (fun z => simple z.2.1) cofinal windows
  refine ⟨d,dk,T,base,proper,f,fun i => (e i).2.1,fun i => (e i).2.2,inc,?_,?_,marked⟩
  · intro j
    exact primes _ _ (valid j).1 _ (marked j j le_rfl)
  · intro i
    obtain ⟨hp,ha,card,sub,⟨q,hq,big⟩,tail⟩ := valid i
    exact ⟨hp,(above i).trans ha,card,sub,⟨q,hq,(above i).trans big⟩,
      fun p h => (above i).trans (tail p h)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Uniform control of the contribution from a bounded number of large repeated primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

theorem repeated_mass_cutoff (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ X : ℕ, ∀ (T S : Finset ℕ) (e : ℕ → ℕ), T ⊆ S → S.card ≤ k →
      (∀ p ∈ T, X ≤ p) → (∀ p ∈ T, 1 ≤ e p) →
      ∑ p ∈ T, 1/(p:ℝ)^(e p) < ε := by
  obtain ⟨X,hX⟩ := exists_nat_gt ((k:ℝ)/ε+1)
  have nonneg : 0 ≤ (k:ℝ)/ε := by positivity
  have pos : 0 < (X:ℝ) := by linarith
  have final_bound : (k:ℝ) / X < ε := by
    apply (div_lt_iff₀ pos).mpr
    have b := (div_lt_iff₀ hε).mp (show (k:ℝ)/ε < X by linarith)
    linarith
  refine ⟨X,?_⟩
  intro T S e sub cap lower exp
  calc
    ∑ p ∈ T, 1/(p:ℝ)^(e p) ≤ ∑ _p ∈ T, 1/(X:ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      have xp : (X:ℝ) ≤ p := by exact_mod_cast lower p hp
      have p1 : 1 ≤ (p:ℝ) := by linarith
      apply one_div_le_one_div_of_le pos
      exact xp.trans (by simpa using pow_le_pow_right₀ p1 (exp p hp))
    _ = (T.card:ℝ)/X := by simp [div_eq_mul_inv]
    _ ≤ (k:ℝ)/X := by
      apply div_le_div_of_nonneg_right _ pos.le
      exact_mod_cast (Finset.card_le_card sub).trans cap
    _ < ε := final_bound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Uniform additive and multiplicative tails for all odd prime-power components. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

private theorem combine_prime_mass {n : ℕ} {S T : Finset ℕ} {δ : ℝ}
    (hn : Erdos1052.IsUnitaryPerfect n) (spec : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (sub : T ⊆ n.primeFactors.erase 2)
    (simple : ∀ A ⊆ T, (∀ p∈A, n.factorization p=1) → ∑ p∈A, 1/(p:ℝ) < δ)
    (repeated : ∀ A ⊆ T, A ⊆ S → (∀ p∈A, 1 ≤ n.factorization p) →
      ∑ p∈A, 1/(p:ℝ)^(n.factorization p) < δ) :
    ∑ p∈T, 1/(p:ℝ)^(n.factorization p) < δ+δ := by
  have fac {p : ℕ} (hp : p∈T) : 0<n.factorization p := by
    obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp (mem_erase.mp (sub hp)).2
    exact pp.factorization_pos_of_dvd hn.2.ne' pn
  let A := T.filter (fun p => n.factorization p=1)
  let R := T.filter (fun p => n.factorization p≠1)
  have asum : ∑ p∈A, 1/(p:ℝ)^(n.factorization p) < δ := by
    calc
      _ = ∑ p∈A, 1/(p:ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        simp [(mem_filter.mp hp).2]
      _ < δ := simple A (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)
  have rs : R ⊆ S := by
    intro p hp
    obtain ⟨pT,ne⟩ := mem_filter.mp hp
    obtain ⟨p2,pn⟩ := mem_erase.mp (sub pT)
    have prime := Nat.prime_of_mem_primeFactors pn
    have pos := fac pT
    exact (spec p).mpr ⟨prime,p2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have rsum := repeated R (filter_subset _ _) rs (fun _ hp => fac (mem_filter.mp hp).1)
  rw [←Finset.sum_filter_add_sum_filter_not T (fun p => n.factorization p=1)]
  exact add_lt_add asum rsum

private theorem finite_tail_product (T : Finset ℕ) (f : ℕ → ℝ) (nn : ∀ p∈T, 0 ≤ f p) :
    ∏ p∈T, (1+f p) ≤ Real.exp (∑ p∈T, f p) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod
  · intro p hp
    linarith [nn p hp]
  · intro p _
    simpa [add_comm] using Real.add_one_le_exp (f p)

theorem odd_mass_cutoff (s : ℕ) {ε : ℝ} (hp : 0<ε) :
    ∃ X : ℕ, ∀ (n : ℕ) (S T : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2 ∣ n → S.card ≤ s →
      T ⊆ n.primeFactors.erase 2 → (∀ p∈T, X≤p) →
      ∑ p∈T, 1/(p:ℝ)^(n.factorization p) < ε := by
  obtain ⟨Xs,hs⟩ := simple_mass_cutoff s (ε:=ε/2) (by positivity)
  obtain ⟨Xr,hr⟩ := repeated_mass_cutoff s (ε/2) (by positivity)
  refine ⟨max Xs Xr,?_⟩
  intro n S T hn spec two card sub lower
  have h := combine_prime_mass (δ:=ε/2) hn spec sub (by
    intro A aT e
    exact hs n S A hn spec two card (fun p h => ⟨sub (aT h),e p h⟩)
      (fun _ h => (le_max_left ..).trans (lower _ (aT h)))) (by
    intro A aT aS pos
    exact hr A S (fun p => n.factorization p) aS card
      (fun _ h => (le_max_right ..).trans (lower _ (aT h))) pos)
  linarith

theorem odd_abundance_cutoff (s : ℕ) {ε : ℝ} (hp : 0<ε) :
    ∃ X : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2 ∣ n → S.card ≤ s →
      let T := (n.primeFactors.erase 2).filter (X≤·)
      (∑ p∈T, 1/(p:ℝ)^(n.factorization p)) < ε ∧
        (∏ p∈T, (1+1/(p:ℝ)^(n.factorization p))) < Real.exp ε := by
  obtain ⟨X,hX⟩ := odd_mass_cutoff s hp
  refine ⟨X,?_⟩
  intro n S hn spec two card
  dsimp only
  have h := hX n S _ hn spec two card (Finset.filter_subset (X≤·) _) (fun _ h => (mem_filter.mp h).2)
  exact ⟨h,(finite_tail_product _ _ (fun _ _ => by positivity)).trans_lt (Real.exp_lt_exp.mpr h)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- A finite common prime cutoff captures arbitrarily close to the entire abundance. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

private theorem full_prefix_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Y : ℕ) :
    let f := fun p : ℕ => (1:ℝ)+1/(p:ℝ)^n.factorization p
    (∏ p∈range Y, if p∈n.primeFactors then f p else 1) *
      (∏ p∈n.primeFactors.filter (fun q => ¬ q<Y), f p) = 2 := by
  intro f
  have eq : (range Y).filter (·∈n.primeFactors) = n.primeFactors.filter (·<Y) := by
    ext p
    simp [and_comm]
  rw [←prod_filter,eq,prod_filter_mul_prod_filter_not]
  exact real_unitary_balance hn

theorem full_prefix_upper {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (Y : ℕ) :
    (∏ p∈range Y, if p∈n.primeFactors then (1:ℝ)+1/(p:ℝ)^n.factorization p else 1)≤2 := by
  let f := fun p : ℕ => (1:ℝ)+1/(p:ℝ)^n.factorization p
  let T := n.primeFactors.filter (fun q => ¬q<Y)
  let z := ∏p∈range Y, if p∈n.primeFactors then f p else 1
  have tail : 1≤∏p∈T,f p := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have pos : 0≤z := Finset.prod_nonneg fun p _ => by
    split
    · dsimp [f]; positivity
    · norm_num
  exact (le_mul_of_one_le_right pos tail).trans_eq (full_prefix_balance hn Y)

/-- The cutoff is uniform for all even unitary perfect numbers with at most k repeated odd primes. -/
theorem full_prefix_tight (k : ℕ) (c : ℝ) (hc : c<2) :
    ∃ Y : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2∣n → S.card≤k →
      c ≤ ∏p∈range Y, if p∈n.primeFactors then (1:ℝ)+1/(p:ℝ)^n.factorization p else 1 := by
  let z := (max 1 c+2)/2
  have cm : max 1 c < 2 := max_lt (by norm_num) hc
  have pos : 0<z := by dsimp [z]; linarith [le_max_left (1:ℝ) c]
  have cz : c<z := by dsimp [z]; linarith [le_max_right (1:ℝ) c]
  have z2 : z<2 := by dsimp [z]; linarith
  have ratio : 1<2/z := (one_lt_div pos).mpr z2
  obtain ⟨X,cutoff⟩ := odd_mass_cutoff k (Real.log_pos ratio)
  let Y := max X 3
  refine ⟨Y,?_⟩
  intro n S hn spec two card
  let T := n.primeFactors.filter (fun q => ¬q<Y)
  let f := fun p : ℕ => (1:ℝ)+1/(p:ℝ)^n.factorization p
  let b := ∏p∈range Y, if p∈n.primeFactors then f p else 1
  have sub : T⊆n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨pf,high⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨by dsimp [Y] at high; omega,pf⟩
  have hi (p : ℕ) (hp : p∈T) : X≤p := (le_max_left X 3).trans (le_of_not_gt (mem_filter.mp hp).2)
  have tail := cutoff n S T hn spec two card sub hi
  have small : (∏p∈T,f p)<2/z := calc
    _ ≤ ∏p∈T, Real.exp (1/(p:ℝ)^n.factorization p) := by
      apply prod_le_prod (fun p _ => by dsimp [f]; positivity)
      intro p _
      simpa only [f,add_comm] using Real.add_one_le_exp (1/(p:ℝ)^n.factorization p)
    _ = Real.exp (∑p∈T,1/(p:ℝ)^n.factorization p) := (Real.exp_sum ..).symm
    _ < Real.exp (Real.log (2/z)) := Real.exp_lt_exp.mpr tail
    _ = 2/z := Real.exp_log (by positivity)
  have bal : b*(∏p∈T,f p)=2 := full_prefix_balance hn Y
  have mass : (∏p∈T,f p)*z<2 := (lt_div_iff₀ pos).mp small
  have nonneg : 0≤∏p∈T,f p := prod_nonneg (fun p _ => by dsimp [f]; positivity)
  change c≤b
  by_contra! bad
  have le := mul_le_mul_of_nonneg_right (bad.trans cz).le nonneg
  linarith only [le,mass,bal,mul_comm (∏p∈T,f p) z]

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Stable divisibility of every prime power gives either a fixed finite
valuation or divergence to infinity. Both cases give a limit for the
corresponding real Euler factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter
open scoped Topology

theorem stable_natural_coordinate (e : ℕ → ℕ)
    (decision : ∀ k : ℕ, (∀ᶠ i in atTop, k ≤ e i) ∨ (∀ᶠ i in atTop, e i < k)) :
    (∃ k : ℕ, ∀ᶠ i in atTop, e i = k) ∨ Tendsto e atTop atTop := by
  classical
  by_cases grow : ∀ k : ℕ, ∀ᶠ i in atTop, k ≤ e i
  · exact Or.inr (tendsto_atTop.mpr grow)
  · have miss : ∃ k : ℕ, ¬∀ᶠ i in atTop,k ≤ e i := not_forall.mp grow
    let k := Nat.find miss
    have fails : ¬∀ᶠ i in atTop, k ≤ e i := Nat.find_spec miss
    have nonzero : k≠0 := fun h => fails (h ▸ Eventually.of_forall (fun i => Nat.zero_le (e i)))
    have lower : ∀ᶠ i in atTop,k-1 ≤ e i := by
      by_contra no
      have small : k ≤ k-1 := Nat.find_min' miss no
      omega
    have upper := (decision k).resolve_left fails
    left
    exact ⟨k-1, (lower.and upper).mono fun _ h => by omega⟩

/-- A missing exact finite valuation designates divergence to infinity. -/
theorem exponent_profile {x : ℕ → ℕ} (nz : ∀ i, x i ≠ 0)
    (decision : ∀ p k : ℕ, (∀ᶠ i in atTop,p^k∣x i) ∨ (∀ᶠ i in atTop,¬p^k∣x i)) :
    ∃ E : ℕ → Option ℕ, ∀ p : ℕ,
      (∀ k, E p = some k → ∀ᶠ i in atTop, (x i).factorization p = k) ∧
      (E p = none → Tendsto (fun i => (x i).factorization p) atTop atTop) := by
  classical
  have classify (p : ℕ) : (∃ k : ℕ, ∀ᶠ i in atTop,(x i).factorization p=k) ∨
      Tendsto (fun i => (x i).factorization p) atTop atTop := by
    by_cases pp : p.Prime
    · apply stable_natural_coordinate
      intro k
      rcases decision p k with yes | no
      · exact Or.inl (yes.mono fun i hi => (pp.pow_dvd_iff_le_factorization (nz i)).mp hi)
      · exact Or.inr (no.mono fun i hi => Nat.lt_of_not_ge fun h =>
          hi ((pp.pow_dvd_iff_le_factorization (nz i)).mpr h))
    · exact Or.inl ⟨0,Eventually.of_forall fun i => Nat.factorization_eq_zero_of_not_prime (x i) pp⟩
  let stable (p : ℕ) := ∃ k : ℕ, ∀ᶠ i in atTop,(x i).factorization p=k
  let E (p : ℕ) : Option ℕ := if h : stable p then some h.choose else none
  refine ⟨E,fun p => ?_⟩
  by_cases h : stable p
  · refine ⟨?_,by simp [E,h]⟩
    intro k hk
    have val : h.choose=k := Option.some.inj (by simpa only [E,dif_pos h] using hk)
    exact val ▸ h.choose_spec
  · exact ⟨by simp [E,h],fun _ => (classify p).resolve_left h⟩

theorem prime_profile {x : ℕ → ℕ} (nz : ∀ i, x i ≠ 0)
    (decision : ∀ p k : ℕ, (∀ᶠ i in atTop,p^k∣x i) ∨ (∀ᶠ i in atTop,¬p^k∣x i)) :
    ∃ E : ℕ → Option ℕ, ∃ F : ℕ → ℝ,
      (∀ p : ℕ, (∀ k, E p = some k → ∀ᶠ i in atTop,(x i).factorization p=k) ∧
        (E p = none → Tendsto (fun i => (x i).factorization p) atTop atTop)) ∧
      (∀ p : ℕ, F p = if p.Prime ∧ p≠2 then
        (match E p with | some (k+1) => 1+1/(p:ℝ)^(k+1) | _ => 1) else 1) ∧
      (∀ p : ℕ, 1 ≤ F p) ∧
      (∀ p : ℕ, Tendsto (fun i => if p.Prime ∧ p≠2 ∧ (x i).factorization p≠0
        then 1+1/(p:ℝ)^((x i).factorization p) else 1) atTop (𝓝 (F p))) := by
  classical
  obtain ⟨E,he⟩ := exponent_profile nz decision
  let F (p : ℕ) : ℝ := if p.Prime ∧ p≠2 then
    (match E p with | some (k+1) => 1+1/(p:ℝ)^(k+1) | _ => 1) else 1
  refine ⟨E,F,he,fun _ => rfl,?_,?_⟩
  · intro p
    by_cases h : p.Prime ∧ p≠2
    · cases e : E p with
      | none => simp [F,h,e]
      | some k => cases k <;> simp [F,h,e]
    · simp [F,h]
  · intro p
    by_cases h : p.Prime ∧ p≠2
    · cases eq : E p with
      | none =>
        have grow := (he p).2 eq
        have zp : ∀ᶠ i in atTop, (x i).factorization p≠0 :=
          (tendsto_atTop.mp grow 1).mono fun _ hi => by omega
        have geo : Tendsto (fun k : ℕ => ((1:ℝ)/p)^k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            ((div_lt_one (by exact_mod_cast h.1.pos)).mpr (by exact_mod_cast h.1.one_lt))
        have lim := (tendsto_const_nhds (x:=(1:ℝ))).add (geo.comp grow)
        have fin : Tendsto (fun i => 1+1/(p:ℝ)^((x i).factorization p)) atTop (𝓝 1) := by
          simpa [Function.comp_def,one_div_pow] using lim
        rw [show F p=1 by simp [F,h,eq]]
        apply fin.congr'
        exact zp.mono fun i hi => by simp [h.1,h.2,hi]
      | some k =>
        have st := (he p).1 _ eq
        apply tendsto_const_nhds.congr'
        filter_upwards [st] with i hi
        cases k <;> simp [F,h,eq,hi]
    · apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun i => by simp only [F,if_neg h]; split_ifs with z
                                             · exact False.elim (h ⟨z.1,z.2.1⟩)
                                             · rfl

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- The full prime-factor profile includes the binary Euler factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter
open scoped Topology

/-- When the valuation at two diverges, its Euler factor tends to one. The
remaining Euler factors agree with the factors defined on odd primes. -/
theorem full_factor_limits {x : ℕ → ℕ} {F : ℕ → ℝ}
    (grow2 : Tendsto (fun i => (x i).factorization 2) atTop atTop)
    (binary : F 2=1)
    (oddlim : ∀ p : ℕ, Tendsto (fun i => if p.Prime ∧ p≠2 ∧ (x i).factorization p≠0
      then 1+1/(p:ℝ)^((x i).factorization p) else 1) atTop (𝓝 (F p))) :
    ∀ p : ℕ, Tendsto (fun i => if p∈(x i).primeFactors
      then 1+1/(p:ℝ)^((x i).factorization p) else 1) atTop (𝓝 (F p)) := by
  have supp (n p : ℕ) : p∈n.primeFactors ↔ n.factorization p≠0 := by
    rw [←Nat.support_factorization]
    exact Finsupp.mem_support_iff
  intro p
  by_cases two : p=2
  · subst p
    rw [binary]
    have geo : Tendsto (fun k : ℕ => ((1:ℝ)/2)^k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have lim := (tendsto_const_nhds (x:=(1:ℝ))).add (geo.comp grow2)
    have lin : Tendsto (fun i => 1+1/(2:ℝ)^((x i).factorization 2)) atTop (𝓝 1) := by
      simpa [Function.comp_def,one_div_pow] using lim
    apply lin.congr'
    filter_upwards [tendsto_atTop.mp grow2 1] with i hi
    have hm := (supp (x i) 2).mpr (show (x i).factorization 2≠0 by omega)
    simp [hm]
  · apply (oddlim p).congr'
    refine Eventually.of_forall fun i => ?_
    have mem : p∈(x i).primeFactors ↔ p.Prime ∧ p≠2 ∧ (x i).factorization p≠0 :=
      ⟨fun h => ⟨Nat.prime_of_mem_primeFactors h,two,(supp _ _).mp h⟩,
       fun h => (supp _ _).mpr h.2.2⟩
    simp only [mem]

theorem full_prime_profile {x : ℕ → ℕ} (nz : ∀ i, x i≠0)
    (decision : ∀ p k : ℕ, (∀ᶠ i in atTop,p^k∣x i) ∨ (∀ᶠ i in atTop,¬p^k∣x i))
    (grow2 : Tendsto (fun i => (x i).factorization 2) atTop atTop) :
    ∃ E : ℕ → Option ℕ, ∃ F : ℕ → ℝ,
      (∀ p : ℕ, (∀ k, E p = some k → ∀ᶠ i in atTop,(x i).factorization p=k) ∧
        (E p = none → Tendsto (fun i => (x i).factorization p) atTop atTop)) ∧
      (∀ p : ℕ, F p = if p.Prime ∧ p≠2 then
        (match E p with | some (k+1) => 1+1/(p:ℝ)^(k+1) | _ => 1) else 1) ∧
      (∀ p : ℕ, 1 ≤ F p) ∧
      (∀ p : ℕ, Tendsto (fun i => if p.Prime ∧ p≠2 ∧ (x i).factorization p≠0
        then 1+1/(p:ℝ)^((x i).factorization p) else 1) atTop (𝓝 (F p))) ∧
      F 2=1 ∧
      (∀ p : ℕ, Tendsto (fun i => if p∈(x i).primeFactors
        then 1+1/(p:ℝ)^((x i).factorization p) else 1) atTop (𝓝 (F p))) := by
  obtain ⟨E,F,he,formula,lower,oddlim⟩ := prime_profile nz decision
  have binary : F 2=1 := by simp [formula 2]
  exact ⟨E,F,he,formula,lower,oddlim,binary,full_factor_limits grow2 binary oddlim⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Simultaneous stabilization of divisibility along a subsequence. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter Topology

/-- The set D records exactly the base-exponent pairs whose powers
eventually divide the terms of a single strictly increasing subsequence. -/
theorem power_diagonal (n : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ D : Set (ℕ × ℕ),
      ∀ p e : ℕ, ∀ᶠ i in atTop, (p^e ∣ n (φ i) ↔ (p,e)∈D) := by
  let state (i : ℕ) (z : ℕ × ℕ) : Bool := decide (z.1^z.2 ∣ n i)
  obtain ⟨b,φ,hφ,limit⟩ := CompactSpace.tendsto_subseq state
  refine ⟨φ,hφ,{z | b z = true},?_⟩
  intro p e
  have coord := tendsto_pi_nhds.mp limit (p,e)
  have singleton : ({b (p,e)} : Set Bool) ∈ 𝓝 (b (p,e)) :=
    (isOpen_discrete _).mem_nhds (Set.mem_singleton _)
  have eqs : ∀ᶠ i in atTop, state (φ i) (p,e) = b (p,e) := coord singleton
  filter_upwards [eqs] with i hi
  rw [←hi]
  simp [state]

theorem eventually_decides_powers (n : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ p e : ℕ,
      (∀ᶠ i in atTop, p^e ∣ n (φ i)) ∨ (∀ᶠ i in atTop, ¬p^e ∣ n (φ i)) := by
  obtain ⟨φ,hφ,D,eventual⟩ := power_diagonal n
  refine ⟨φ,hφ,?_⟩
  intro p e
  by_cases mem : (p,e)∈D
  · exact Or.inl ((eventual p e).mono fun _ h => h.mpr mem)
  · exact Or.inr ((eventual p e).mono fun _ h => fun hd => mem (h.mp hd))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- A pointwise limit of expanding Euler products retains its full mass when
the finite prefixes capture arbitrarily close lower bounds uniformly. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter Finset
open scoped Topology

/-- The same cutoff may succeed on only a cofinal set of rows. The product in
the conclusion is the unconditional product over all finite subsets. -/
theorem limit_hasProd_of_frequently (b : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (point : ∀p, Tendsto (fun i => b i p) atTop (𝓝 (f p)))
    (one : ∀i p, 1≤b i p) (upper : ∀i Y, (∏p∈range Y,b i p)≤2)
    (tight : ∀c:ℝ, c<2 → ∃Y, ∃ᶠ i in atTop, c≤∏p∈range Y,b i p) : HasProd f 2 := by
  have f1 (p : ℕ) : 1≤f p := ge_of_tendsto' (point p) (fun i => one i p)
  have inc := Finset.prod_mono_set_of_one_le f1
  have blocks (Y : ℕ) : Tendsto (fun i => ∏p∈range Y,b i p) atTop (𝓝 (∏p∈range Y,f p)) :=
    tendsto_finsetProd _ (fun p _ => point p)
  have cap (T : Finset ℕ) : (∏p∈T,f p)≤2 := (inc T.subset_range_sup_succ).trans
    (le_of_tendsto' (blocks _) (fun i => upper i _))
  change Tendsto (fun T : Finset ℕ => ∏p∈T,f p) atTop (𝓝 2)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨d,cd,dt⟩ := exists_between hc
    obtain ⟨Y,rows⟩ := tight d dt
    have lo : d≤∏p∈range Y,f p := ge_of_tendsto_of_frequently (blocks Y) rows
    exact eventually_atTop.mpr ⟨range Y,fun T sub => cd.trans_le (lo.trans (inc sub))⟩
  · intro c hc
    exact Eventually.of_forall fun T => (cap T).trans_lt hc

theorem limit_hasProd (b : ℕ → ℕ → ℝ) (f : ℕ → ℝ)
    (point : ∀p, Tendsto (fun i => b i p) atTop (𝓝 (f p)))
    (one : ∀i p, 1≤b i p) (upper : ∀i Y, (∏p∈range Y,b i p)≤2)
    (tight : ∀c:ℝ, c<2 → ∃Y, ∀ᶠ i in atTop, c≤∏p∈range Y,b i p) : HasProd f 2 := by
  apply limit_hasProd_of_frequently b f point one upper
  intro c hc
  obtain ⟨Y,rows⟩ := tight c hc
  exact ⟨Y,rows.frequently⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Euler-product limits when only the number of repeated odd bases is bounded. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter Finset
open scoped Topology

theorem physical_hasProd {x : ℕ → ℕ} {R : ℕ → Finset ℕ} {F : ℕ → ℝ} {k : ℕ}
    (hn : ∀i, Erdos1052.IsUnitaryPerfect (x i))
    (two : ∀i, 2∣x i)
    (support : ∀i p, p∈R i ↔ p.Prime ∧ p≠2 ∧ p^2∣x i)
    (cap : ∀i, (R i).card≤k)
    (localLim : ∀ p, Tendsto (fun i => if p∈(x i).primeFactors
      then (1:ℝ)+1/(p:ℝ)^((x i).factorization p) else 1) atTop (𝓝 (F p))) :
    HasProd F 2 := by
  let b (i p : ℕ) := if p∈(x i).primeFactors
    then (1:ℝ)+1/(p:ℝ)^((x i).factorization p) else 1
  apply limit_hasProd b F localLim
  · intro i p
    dsimp only [b]
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rfl
  · intro i Y
    exact full_prefix_upper (hn i) Y
  · intro c hc
    obtain ⟨Y,unif⟩ := full_prefix_tight k c hc
    exact ⟨Y,Eventually.of_forall fun i => unif (x i) (R i) (hn i) (support i) (two i) (cap i)⟩

/-- Repeated prime factors and all their exponents may vary independently.
The binary factor disappears, and each odd factor with divergent valuation
contributes one to the limiting product. -/
theorem moving_euler_limit {x : ℕ → ℕ} {R : ℕ → Finset ℕ} {k : ℕ}
    (hn : ∀i, Erdos1052.IsUnitaryPerfect (x i)) (two : ∀i, 2∣x i)
    (support : ∀i p, p∈R i ↔ p.Prime ∧ p≠2 ∧ p^2∣x i)
    (cap : ∀i,(R i).card≤k)
    (grow : Tendsto (fun i => (x i).factorization 2) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ E : ℕ → Option ℕ, ∃ F : ℕ → ℝ,
      (∀p : ℕ, (∀j, E p=some j → ∀ᶠ i in atTop, (x (φ i)).factorization p=j) ∧
        (E p=none → Tendsto (fun i => (x (φ i)).factorization p) atTop atTop)) ∧
      (∀p : ℕ, F p=if p.Prime ∧ p≠2 then
        (match E p with | some (j+1) => 1+1/(p:ℝ)^(j+1) | _ => 1) else 1) ∧
      HasProd F 2 := by
  obtain ⟨φ,mono,decided⟩ := eventually_decides_powers x
  obtain ⟨E,F,exponents,formula,_,_,_,limits⟩ := full_prime_profile
    (fun i => (hn (φ i)).2.ne') decided (grow.comp mono.tendsto_atTop)
  exact ⟨φ,mono,E,F,exponents,formula,physical_hasProd
    (fun i => hn (φ i)) (fun i => two (φ i)) (fun i => support (φ i))
    (fun i => cap (φ i)) limits⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- A repeated prime remains in the fixed core exactly when its limiting
valuation is at least two or tends to infinity. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter Finset

theorem profile_value_iff (e : ℕ → ℕ) (E : Option ℕ)
    (finite : ∀ k, E=some k → ∀ᶠ i in atTop,e i=k)
    (infinite : E=none → Tendsto e atTop atTop) (k : ℕ) :
    (∀ᶠ i in atTop,e i=k) ↔ E=some k := by
  refine ⟨?_,finite k⟩
  intro st
  cases h : E with
  | none =>
    obtain ⟨i,eq,high⟩ := (st.and (tendsto_atTop.mp (infinite h) (k+1))).exists
    omega
  | some j =>
    obtain ⟨i,eq,other⟩ := (st.and (finite j h)).exists
    exact congrArg some (other.symm.trans eq)

theorem identify_stable_core {x : ℕ → ℕ} {S : ℕ → Finset ℕ} {T : Finset ℕ}
    {φ : ℕ → ℕ} {E : ℕ → Option ℕ} (mono : StrictMono φ) (nz : ∀ i, x i≠0)
    (spec : ∀ i p, p∈S i ↔ p.Prime ∧ p≠2 ∧ p^2∣x i)
    (held : ∀ i, T ⊆ S i) (away : ∀ i, ∀ p∈S i \ T,i<p)
    (profile : ∀ p : ℕ, (∀ k, E p=some k → ∀ᶠ i in atTop,(x (φ i)).factorization p=k) ∧
      (E p=none → Tendsto (fun i => (x (φ i)).factorization p) atTop atTop)) :
    (∀ p : ℕ, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃ k : ℕ,2≤k ∧ E p=some k)) ∧
    (∀ p k : ℕ, (∀ᶠ i in atTop,(x (φ i)).factorization p=k) ↔ E p=some k) ∧
    (∀ p : ℕ, p.Prime → p≠2 → p∉T → (∀ᶠ i in atTop,p∣x (φ i)) → E p=some 1) := by
  have agree (p : ℕ) : ∀ᶠ i in atTop,p∈S (φ i) ↔ p∈T := by
    filter_upwards [eventually_ge_atTop p] with i pi
    refine ⟨fun hp => ?_,fun h => held (φ i) h⟩
    by_contra out
    exact (not_lt_of_ge (pi.trans (mono.id_le i))) (away (φ i) p (mem_sdiff.mpr ⟨hp,out⟩))
  have exact_val (p k : ℕ) := profile_value_iff (fun i => (x (φ i)).factorization p) (E p)
    (profile p).1 (profile p).2 k
  refine ⟨?_,exact_val,?_⟩
  · intro p
    constructor
    · intro pt
      obtain ⟨pp,p2,_⟩ := (spec 0 p).mp (held 0 pt)
      refine ⟨pp,p2,?_⟩
      cases ep : E p with
      | none => exact Or.inl rfl
      | some k =>
        obtain ⟨i,finite⟩ := ((profile p).1 k ep).exists
        have sq := ((spec (φ i) p).mp (held (φ i) pt)).2.2
        refine Or.inr ⟨k,?_,rfl⟩
        exact finite ▸ (pp.pow_dvd_iff_le_factorization (nz (φ i))).mp sq
    · rintro ⟨pp,p2,val⟩
      have squares : ∀ᶠ i in atTop,2≤(x (φ i)).factorization p := by
        rcases val with huge|⟨k,hk,exactk⟩
        · exact tendsto_atTop.mp ((profile p).2 huge) 2
        · exact ((profile p).1 k exactk).mono fun i eq => eq ▸ hk
      obtain ⟨i,core,square⟩ := ((agree p).and squares).exists
      exact core.mp ((spec (φ i) p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization (nz _)).mpr square⟩)
  · intro p pp p2 out divides
    apply (exact_val p 1).mp
    filter_upwards [agree p,divides] with i core div
    have upper : ¬2≤(x (φ i)).factorization p := fun h => out ((core.mp ((spec (φ i) p).mpr
      ⟨pp,p2,(pp.pow_dvd_iff_le_factorization (nz _)).mpr h⟩)))
    have lower := pp.factorization_pos_of_dvd (nz (φ i)) div
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- A counterexample family has an infinite stable set of simple primes with an exact rational abundance. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter Finset
open scoped Topology

theorem critical_escape :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
    let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
    let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
    ∀ (P : ℕ → Finset ℕ → Prop) (U : Finset ℕ) (k : ℕ)
        (_base : ∀n S, P n S → U⊆S)
        (_phys : ∀n S, P n S → Erdos1052.IsUnitaryPerfect n ∧ 2∣n ∧
          n.factorization 3=1 ∧ n.factorization 5=1 ∧
          (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card≤k)
        (_unbounded : ∀B : ℕ, ∃n S, P n S ∧ B<padicValNat 2 n ∧ ∃p∈S,B<p),
    ∃ d≤k, ∃ T : Finset ℕ, U⊆T ∧ T.card<d ∧
        ∃ x : ℕ→ℕ, ∃ R : ℕ→Finset ℕ, ∃ E : ℕ→Option ℕ,
          (∀i, P (x i) (R i) ∧ i<padicValNat 2 (x i) ∧ (R i).card=d ∧ T⊆R i ∧
            ∀p∈R i \ T, i<p) ∧
          (∀p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃j, 2≤j ∧ E p=some j)) ∧
          (∀p, (∀j, E p=some j → ∀ᶠ i in atTop, (x i).factorization p=j) ∧
           (E p=none → Tendsto (fun i => (x i).factorization p) atTop atTop)) ∧
          (profileSimples E).Infinite ∧
          HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ) := by
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
  let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
  let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
  have reduced (P : ℕ → Finset ℕ → Prop) (U : Finset ℕ) (k : ℕ)
      (base : ∀n S, P n S → U⊆S)
      (phys : ∀n S, P n S → Erdos1052.IsUnitaryPerfect n ∧ 2∣n ∧
        n.factorization 3=1 ∧ n.factorization 5=1 ∧
        (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ S.card≤k)
      (unbounded : ∀B : ℕ, ∃n S, P n S ∧ B<padicValNat 2 n ∧ ∃p∈S,B<p) : ∃ d≤k, ∃ T : Finset ℕ, U⊆T ∧ T.card<d ∧
      ∃ x : ℕ→ℕ, ∃ R : ℕ→Finset ℕ, ∃ E : ℕ→Option ℕ,
        (∀i, P (x i) (R i) ∧ i<padicValNat 2 (x i) ∧ (R i).card=d ∧ T⊆R i ∧
          ∀p∈R i \ T, i<p) ∧
        (∀p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃j, 2≤j ∧ E p=some j)) ∧
        (∀p, (∀j, E p=some j → ∀ᶠ i in atTop, (x i).factorization p=j) ∧
         (E p=none → Tendsto (fun i => (x i).factorization p) atTop atTop)) ∧
        (profileSimples E).Infinite ∧
        HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ) := by
    classical
    let simple (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
    have bounds n S (h : P n S) := (phys n S h).2.2.2.2.2
    have primes n S (_ : P n S) (p : ℕ) (hp : p∈simple n) : p.Prime :=
      Nat.prime_of_mem_primeFactors (mem_erase.mp (mem_filter.mp hp).1).2
    have windows L : ∃ Y A : ℕ, ∀ n S, P n S → A<padicValNat 2 n →
        ∃p∈simple n,L<p ∧ p≤Y := by
      obtain ⟨Y,A,cover⟩ := simple_window_discovery k L
      refine ⟨Y,A,?_⟩
      intro n S h ha
      obtain ⟨hn,h2,h3,h5,sp,cap⟩ := phys n S h
      exact cover n S hn h2 h3 h5 sp cap ha
    obtain ⟨d,dk,T,sub,proper,f,x,R,inc,fp,rows,ordinary⟩ :=
      combined_escape P (padicValNat 2) simple U k base bounds primes windows unbounded
    have hs (i : ℕ) := phys _ _ (rows i).1
    have grow : Tendsto (fun i => (x i).factorization 2) atTop atTop := by
      apply tendsto_atTop.mpr
      intro B
      filter_upwards [eventually_ge_atTop B] with i hi
      rw [Nat.factorization_def _ Nat.prime_two]
      exact hi.trans (rows i).2.1.le
    obtain ⟨φ,mono,E,F,he,formula,euler⟩ := moving_euler_limit
      (fun i => (hs i).1) (fun i => (hs i).2.1) (fun i => (hs i).2.2.2.2.1)
      (fun i => (hs i).2.2.2.2.2) grow
    obtain ⟨stable,st,_⟩ := identify_stable_core mono (fun i => (hs i).1.2.ne')
      (fun i => (hs i).2.2.2.2.1) (fun i => (rows i).2.2.2.1)
      (fun i => (rows i).2.2.2.2.2) he
    refine ⟨d,dk,T,sub,proper,fun i => x (φ i),fun i => R (φ i),E,?_,stable,he,?_,?_⟩
    · intro i
      obtain ⟨pred,above,card,inside,_,outside⟩ := rows (φ i)
      exact ⟨pred,(mono.id_le i).trans_lt above,card,inside,fun p hp => (mono.id_le i).trans_lt (outside p hp)⟩
    · apply (Set.infinite_range_of_injective inc.injective).mono
      rintro _ ⟨j,rfl⟩
      have each (i : ℕ) (hi : j ≤ i) := ordinary i j hi
      have neverTwo := (mem_erase.mp (mem_filter.mp (each j le_rfl)).1).1
      refine ⟨fp j,neverTwo,(st _ _).mp ?_⟩
      filter_upwards [eventually_ge_atTop j] with i hi
      exact (mem_filter.mp (each (φ i) (hi.trans (mono.id_le i)))).2
    · rw [simple_profile_target_cast]
      exact simple_profile_hasProd (fun p hp => ⟨((stable p).mp hp).1,((stable p).mp hp).2.1⟩)
        (fun p j prime ne hi eq => (stable p).mpr ⟨prime,ne,Or.inr ⟨j,hi,eq⟩⟩) formula euler
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Failure of the original bound supplies arbitrarily large physical examples. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1
open _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter

theorem bound_from_no_escape
    (ruled : ∀ U : Finset ℕ, (∀p∈U, p≤(25005*(44+1))^(2^44)) →
      (5001/5000 < ∏p∈U,(1+5/(p:ℚ))) →
      (∀W : Finset ℕ, W⊂U → ∏p∈W,(1+5/(p:ℚ))≤5001/5000) →
      (∀B : ℕ, ∃n S, (fun (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) =>
      U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
          (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
          (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
          (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
          (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
          (4 ∣ padicValNat 2 n) ∧
          (3 ∣ n) ∧
          (5 ∣ n) ∧
          (7 ∣ n) ∧
          (19 ∣ n) ∧
          (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
          (16 ∣ padicValNat 2 n) ∧
          (padicValNat 2 n % 64 ≠ 32) ∧
          (31 ∣ n) ∧
          (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
          (223 ∣ n) ∧
          (607 ∣ n) ∧
          (48 ≤ padicValNat 2 n) ∧
          (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
          (2 ≤ S.card) ∧
          (padicValNat 2 n % 128 = 64) ∧
          (¬ 274177 ^ 2 ∣ n) ∧
          (137089 ^ 2 ∣ n) ∧
          (n.factorization 137089 % 4 ≠ 2) ∧
          (n.factorization 137089 % 8 ≠ 4) ∧
          (n.factorization 137089 % 32 ≠ 16) ∧
          (n.factorization 137089 % 256 ≠ 128))) U n S ∧ B<padicValNat 2 n ∧ ∃p∈S,B<p) → False) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 := by
  classical
  intro U box minimal
  by_contra noBound
  apply ruled U box minimal.1 minimal.2
  intro B
  by_contra absent
  apply noBound
  refine ⟨B,?_⟩
  intro n S incl h
  by_cases small : padicValNat 2 n≤B
  · exact Or.inl small
  · refine Or.inr (fun p hp => ?_)
    exact Nat.le_of_not_gt (fun gt => absent ⟨n,S,⟨incl,h⟩,Nat.lt_of_not_ge small,p,hp,gt⟩)

theorem stable_finite_simples :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    ∀ {x : ℕ→ℕ} {E : ℕ→Option ℕ}
        (_stable : ∀p e, E p=some e → ∀ᶠ i in atTop, (x i).factorization p=e)
        {D : Finset ℕ} (_sub : (D:Set ℕ)⊆profileSimples E),
    ∀ᶠ i in atTop, ∀p∈D, (x i).factorization p=1 := by
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  have reduced {x : ℕ→ℕ} {E : ℕ→Option ℕ}
      (stable : ∀p e, E p=some e → ∀ᶠ i in atTop, (x i).factorization p=e)
      {D : Finset ℕ} (sub : (D:Set ℕ)⊆profileSimples E) : ∀ᶠ i in atTop, ∀p∈D, (x i).factorization p=1 := (eventually_all_finset D).mpr (fun p hp => stable p 1 (sub hp).2.2)
  exact @reduced

theorem stable_finite_core {x : ℕ→ℕ} {E : ℕ→Option ℕ} {T : Finset ℕ}
    (stable : ∀p e, E p=some e → ∀ᶠ i in atTop, (x i).factorization p=e)
    (finite : ∀p∈T, E p≠none) :
    ∀ᶠ i in atTop, ∀p∈T, (x i).factorization p=(E p).getD 0 := by
  apply (eventually_all_finset T).mpr
  intro p hp
  cases h : E p with
  | none => exact (finite p hp h).elim
  | some e => exact stable p e h

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1

/- Transfer the physical odd valuation capacities to the finite part of the limiting support. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter Classical

/-- Stable odd prime-power components and stable ordinary shifts may be
counted simultaneously inside the physical product, for each finite prefix. -/
theorem finite_capacity_for_profile {x : ℕ → ℕ} {c : ℕ} {L : Set ℕ}
    (hn : ∀ i, Erdos1052.IsUnitaryPerfect (x i)) (odd : Odd c)
    (primes : ∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c)
    (stable : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ᶠ i in atTop,
      (x i).factorization p = c.factorization p + if p ∈ L then 1 else 0)
    (D : Finset ℕ) (sub : (D : Set ℕ) ⊆ L) :
    let M := (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) * ∏ p ∈ D, (1+p)
    (∀ p : ℕ, p ≠ 2 → M.factorization p ≤ c.factorization p + if p ∈ L then 1 else 0) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → ¬p∣c → p∣M → p∈L) := by
  classical
  let M := (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) * ∏ p ∈ D, (1+p)
  change (∀ p : ℕ, p ≠ 2 → M.factorization p ≤ c.factorization p + if p ∈ L then 1 else 0) ∧ _
  have core (p : ℕ) (hp : p∈c.primeFactors) :
      ∀ᶠ i in atTop, (x i).factorization p = c.factorization p := by
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    have nt : p ≠ 2 := fun h => odd.not_two_dvd_nat (h ▸ pd)
    have nl : p ∉ L := fun h => (primes p h).2.2 pd
    simpa [nl] using stable p pp nt
  have ordinary (p : ℕ) (hp : p∈D) : ∀ᶠ i in atTop, (x i).factorization p = 1 := by
    obtain ⟨pp,neq,nd⟩ := primes p (sub hp)
    simpa [Nat.factorization_eq_zero_of_not_dvd nd,sub hp] using stable p pp neq
  have dis : Disjoint c.primeFactors D := by
    exact Finset.disjoint_left.mpr (fun {_} hc hd => (primes _ (sub hd)).2.2 (Nat.dvd_of_mem_primeFactors hc))
  have full : ∀ᶠ i in atTop, M ∣ 2*x i := by
    filter_upwards [(eventually_all_finset c.primeFactors).mpr core, (eventually_all_finset D).mpr ordinary] with i hcore hord
    let f := fun p : ℕ => 1+p^(x i).factorization p
    have inc : c.primeFactors ∪ D ⊆ (x i).primeFactors := by
      intro p hp
      rw [←Nat.support_factorization, Finsupp.mem_support_iff]
      rcases mem_union.mp hp with hc | hd
      · rw [hcore p hc]
        exact ((Nat.prime_of_mem_primeFactors hc).factorization_pos_of_dvd odd.pos.ne' (Nat.dvd_of_mem_primeFactors hc)).ne'
      · rw [hord p hd]
        decide
    have bound := Finset.prod_dvd_prod_of_subset (c.primeFactors ∪ D) (x i).primeFactors f inc
    rw [prod_union dis] at bound
    have first : (∏ p ∈ c.primeFactors, f p) = ∏ p ∈ c.primeFactors,(1+p^c.factorization p) :=
      prod_congr rfl fun p hp => by simp [f,hcore p hp]
    have second : (∏ p ∈ D,f p) = ∏ p ∈ D,(1+p) :=
      prod_congr rfl fun p hp => by simp [f,hord p hp]
    rw [first,second] at bound
    have balance : (∏ p ∈ (x i).primeFactors, f p) = 2*x i :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul (hn i)
    exact bound.trans (dvd_of_eq balance)
  have pos : 0<M := Nat.mul_pos (prod_pos fun _ _ => by positivity) (prod_pos fun _ _ => by positivity)
  have cap (p : ℕ) (nt : p ≠ 2) : M.factorization p ≤ c.factorization p + if p∈L then 1 else 0 := by
    by_cases pp : p.Prime
    · obtain ⟨i, divides, stabilized⟩ := (full.and (stable p pp nt)).exists
      have le := (Nat.factorization_le_iff_dvd pos.ne' (Nat.mul_ne_zero (by decide) (hn i).2.ne')).mpr divides p
      rw [Nat.factorization_mul (by decide) (hn i).2.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun (h : p ∣ 2) => nt ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)),
        zero_add, stabilized] at le
      exact le
    · simp [Nat.factorization_eq_zero_of_not_prime _ pp]
  refine ⟨cap,?_⟩
  intro p pp nt nd dv
  by_contra outside
  have le := cap p nt
  have positive := pp.factorization_pos_of_dvd pos.ne' dv
  simp [outside,Nat.factorization_eq_zero_of_not_dvd nd] at le
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Recover the finite odd core from the stabilized prime exponents. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter Classical

theorem finite_core_profile_data {x : ℕ → ℕ} {T : Finset ℕ} {E : ℕ → Option ℕ}
    (descr : ∀ p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃ k : ℕ, 2≤k ∧ E p=some k))
    (bounded : ∀ p∈T, E p≠none)
    (stable : ∀ p k : ℕ, E p=some k → ∀ᶠ i in atTop,(x i).factorization p=k) :
    let c := ∏ p ∈ T, p^((E p).getD 0)
    let L := {p : ℕ | p.Prime ∧ p≠2 ∧ E p=some 1}
    Odd c ∧ (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬p∣c) ∧
    ∀ p : ℕ, p.Prime → p≠2 → ∀ᶠ i in atTop,
      (x i).factorization p=c.factorization p + if p∈L then 1 else 0 := by
  let c := ∏ p ∈ T, p^((E p).getD 0)
  let L := {p : ℕ | p.Prime ∧ p≠2 ∧ E p=some 1}
  have val (p : ℕ) : c.factorization p = if p∈T then (E p).getD 0 else 0 := by
    dsimp only [c]
    rw [Nat.factorization_prod_apply (fun t ht => pow_ne_zero _ ((descr t).mp ht).1.ne_zero)]
    calc
      _ = ∑ t ∈ T, (if t=p then (E p).getD 0 else 0) := by
        apply Finset.sum_congr rfl
        intro t tm
        rw [((descr t).mp tm).1.factorization_pow]
        by_cases eq : t=p
        · subst t
          simp
        · simp [eq,Ne.symm eq]
      _ = _ := by simp
  have odd : Odd c := by
    apply Nat.not_even_iff_odd.mp
    intro he
    obtain ⟨t,ht,div⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff _).mp (even_iff_two_dvd.mp he)
    have d := Nat.prime_two.dvd_of_dvd_pow div
    exact ((descr t).mp ht).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two ((descr t).mp ht).1).mp d).symm
  have po (p : ℕ) (hp : p∈L) : p.Prime ∧ p≠2 ∧ ¬p∣c := by
    obtain ⟨pp,p2,ep⟩ := hp
    have out : p∉T := by
      intro h
      rcases ((descr p).mp h).2.2 with en|⟨k,lk,ek⟩
      · simp [ep] at en
      · rw [ep] at ek
        have eq := Option.some.inj ek
        omega
    refine ⟨pp,p2,fun hd => ?_⟩
    have pos := pp.factorization_pos_of_dvd odd.pos.ne' hd
    simp [val p,out] at pos
  refine ⟨odd,po,?_⟩
  intro p pp p2
  obtain ⟨k,ep⟩ : ∃ k : ℕ, E p=some k := by
    cases e : E p with
    | none => exact (bounded p ((descr p).mpr ⟨pp,p2,Or.inl e⟩) e).elim
    | some k => exact ⟨k,rfl⟩
  have mem : p∈T ↔ 2≤k := by simp [descr p,ep,pp,p2]
  have lum : p∈L ↔ k=1 := by simp [L,pp,p2,ep]
  have eq : c.factorization p + (if p∈L then 1 else 0) = k := by
    rw [val p]
    simp only [mem,lum,ep,Option.getD_some]
    split_ifs <;> omega
  change ∀ᶠ i in atTop, (x i).factorization p=c.factorization p + if p∈L then 1 else 0
  rw [eq]
  exact stable p k ep
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Finite products over the infinite simple support lie strictly below the rational limit. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter Classical
open scoped Topology

theorem simple_euler_prefixes :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
    ∀ {E : ℕ → Option ℕ} {x : ℝ}
        (_infinite : (profileSimples E).Infinite) (_prod : HasProd (simpleFactor E) x),
    (∀ D : Finset ℕ, (D : Set ℕ) ⊆ profileSimples E →
          (∏ p ∈ D, (((p:ℝ)+1)/p)) < x) ∧
        Tendsto (fun K : ℕ => ∏ p ∈ (range (2^K)).filter (·∈profileSimples E), (((p:ℝ)+1)/p))
          atTop (𝓝 x) := by
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
  have reduced {E : ℕ → Option ℕ} {x : ℝ}
      (infinite : (profileSimples E).Infinite) (prod : HasProd (simpleFactor E) x) : (∀ D : Finset ℕ, (D : Set ℕ) ⊆ profileSimples E →
        (∏ p ∈ D, (((p:ℝ)+1)/p)) < x) ∧
      Tendsto (fun K : ℕ => ∏ p ∈ (range (2^K)).filter (·∈profileSimples E), (((p:ℝ)+1)/p))
        atTop (𝓝 x) := by
    have factor (p : ℕ) (hp : p ∈ profileSimples E) : simpleFactor E p = ((p:ℝ)+1)/p := by
      have hn : 0<(p:ℝ) := by exact_mod_cast (show p.Prime from hp.1).pos
      unfold simpleFactor
      rw [if_pos (show p.Prime ∧ p≠2 ∧ E p=some 1 from hp)]
      field_simp
    have ge (p : ℕ) : 1 ≤ simpleFactor E p := by
      unfold simpleFactor
      split
      · exact le_add_of_nonneg_right (by positivity)
      · rfl
    constructor
    · intro D sub
      obtain ⟨t,ht,td⟩ : ∃ t∈profileSimples E,t∉D := by
        by_contra! h
        exact infinite (D.finite_toSet.subset h)
      have base : 0 < ∏ p ∈ D,simpleFactor E p := prod_pos fun p _ => zero_lt_one.trans_le (ge p)
      have one : 1 < simpleFactor E t := by
        have pos : 0<(t:ℝ) := by exact_mod_cast (show t.Prime from ht.1).pos
        unfold simpleFactor
        rw [if_pos (show t.Prime ∧ t≠2 ∧ E t=some 1 from ht)]
        linarith [one_div_pos.mpr pos]
      have more : (∏p∈insert t D,simpleFactor E p) ≤ x := ge_of_tendsto prod (by
        filter_upwards [eventually_ge_atTop (insert t D)] with A hA
        exact Finset.prod_mono_set_of_one_le ge hA)
      rw [Finset.prod_insert td] at more
      calc
        _ = ∏ p ∈ D,simpleFactor E p := prod_congr rfl fun p h => (factor p (sub h)).symm
        _ < simpleFactor E t * ∏ p ∈ D,simpleFactor E p := by nlinarith
        _ ≤ x := more
    · have hp := prod.tendsto_prod_nat.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))
      apply hp.congr
      intro K
      change (∏p∈range (2^K), simpleFactor E p) = _
      rw [←prod_filter_mul_prod_filter_not (range (2^K)) (·∈profileSimples E) (simpleFactor E)]
      have outside : (∏p ∈ (range (2^K)).filter (fun p => p∉profileSimples E),simpleFactor E p)=1 :=
        prod_eq_one fun p hp => by
          unfold simpleFactor
          exact if_neg (show ¬(p.Prime ∧ p≠2 ∧ E p=some 1) from (mem_filter.mp hp).2)
      rw [outside,mul_one]
      exact prod_congr rfl fun p hp => factor p (mem_filter.mp hp).2
  exact @reduced

theorem strict_natural_deficiency :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    ∀ {E : ℕ → Option ℕ} {c s : ℕ}
        (_hs : 0<s) {D : Finset ℕ} (_inL : (D : Set ℕ) ⊆ profileSimples E)
        (_lt : (∏ p ∈ D, (((p:ℝ)+1)/p)) < 2*(c:ℝ)/s),
    s*(∏p∈D,(1+p)) < 2*c*(∏p∈D,p) := by
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  have reduced {E : ℕ → Option ℕ} {c s : ℕ}
      (hs : 0<s) {D : Finset ℕ} (inL : (D : Set ℕ) ⊆ profileSimples E)
      (lt : (∏ p ∈ D, (((p:ℝ)+1)/p)) < 2*(c:ℝ)/s) : s*(∏p∈D,(1+p)) < 2*c*(∏p∈D,p) := by
    have pos : 0<(∏p∈D,(p:ℝ)) := prod_pos fun p hp => by
      exact_mod_cast (show p.Prime from (inL hp).1).pos
    have hs' : 0<(s:ℝ) := by exact_mod_cast hs
    rw [prod_div_distrib] at lt
    have h := (div_lt_div_iff₀ pos hs').mp lt
    have b : (s:ℝ)*(∏p∈D,(1+(p:ℝ))) < 2*(c:ℝ)*(∏p∈D,(p:ℝ)) := by
      simpa only [add_comm, mul_comm (s:ℝ)] using h
    apply (Nat.cast_lt (α := ℝ)).mp
    push_cast
    exact b
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Express the stable simple-prime Euler target using the unitary divisor
sum of the finite odd core. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem simple_profile_target_eq_core :
    let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
    let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
    ∀ {T : Finset ℕ} {E : ℕ → Option ℕ}
        (_valid : ∀ p ∈ T, p.Prime ∧ 2 ≤ (E p).getD 0),
    let c := ∏ p ∈ T, p^(E p).getD 0;
        (simpleProfileTarget T E : ℝ) =
          2*(c:ℝ)/(∏ p ∈ c.primeFactors,(1+p^(c.factorization p)) : ℕ) := by
  classical
  let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
  let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
  have reduced {T : Finset ℕ} {E : ℕ → Option ℕ}
      (valid : ∀ p ∈ T, p.Prime ∧ 2 ≤ (E p).getD 0) : let c := ∏ p ∈ T, p^(E p).getD 0;
      (simpleProfileTarget T E : ℝ) =
        2*(c:ℝ)/(∏ p ∈ c.primeFactors,(1+p^(c.factorization p)) : ℕ) := by
    classical
    let c := ∏ p ∈ T,p^(E p).getD 0
    change (simpleProfileTarget T E : ℝ) =
      2*(c:ℝ)/(∏ p ∈ c.primeFactors,(1+p^(c.factorization p)) : ℕ)
    have factors (p : ℕ) : c.factorization p = if p ∈ T then (E p).getD 0 else 0 := by
      dsimp only [c]
      rw [Nat.factorization_prod_apply (fun t ht => pow_ne_zero _ (valid t ht).1.ne_zero)]
      calc
        _ = ∑ t ∈ T, (if t=p then (E p).getD 0 else 0) := by
          apply Finset.sum_congr rfl
          intro t ht
          rw [(valid t ht).1.factorization_pow]
          by_cases eq : t=p
          · subst t
            simp
          · simp [eq,Ne.symm eq]
        _ = _ := by simp
    have primes : c.primeFactors = T := by
      ext p
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, factors p]
      by_cases mem : p∈T
      · have high := (valid p mem).2
        simp [mem,show (E p).getD 0 ≠ 0 by omega]
      · simp [mem]
    have active : activeRepeated T E = T := by
      ext p
      simp only [activeRepeated,mem_filter]
      exact ⟨And.left,fun h => ⟨h,(valid p h).2⟩⟩
    have from_prod : (∏ p ∈ T,(1+1/(p:ℝ)^(E p).getD 0)) =
        (∏ p ∈ c.primeFactors, (1+p^(c.factorization p)) : ℕ)/(c:ℝ) := by
      rw [primes]
      push_cast
      dsimp only [c]
      push_cast
      rw [← Finset.prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      rw [factors p,if_pos hp]
      have nz : (p:ℝ)^(E p).getD 0 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (valid p hp).1.ne_zero)
      field_simp
      ring
    rw [simple_profile_target_cast]
    change 2 / (∏p∈activeRepeated T E,(1+1/(p:ℝ)^(E p).getD 0)) = _
    rw [active,from_prod,div_div_eq_mul_div]
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- The multiple-ray proof is adapted from @manolosake’s merged open-math-agents PR #50276,
commit 149ed2d2a81998a1fcf8c855f5fef17453610424. Its intermediate definitions are local to the theorems below. -/
namespace Erdos1052.ForcedCore
open scoped BigOperators
open Filter Topology Classical
set_option maxHeartbeats 16000000 in
theorem finite_mersennes_force_multiple_chains :
    let sigma (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    let shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)
    let supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q
    let abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q
    let supportPrefix (L : Set ℕ) (K : ℕ) : Finset ℕ := by
      classical exact (Finset.range (2^K)).filter (· ∈ L)
    let realAbundancy (D : Finset ℕ) : ℝ := ((∏ q ∈ D, abundance q : ℚ) : ℝ)
    let coreLimit (c : ℕ) : ℝ := 2*(c:ℝ)/(sigma c:ℝ)
    let LimitingSupport (c : ℕ) (L : Set ℕ) : Prop :=
      (L.Infinite) ∧
      (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c) ∧
      (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → sigma c*shifts D < 2*c*supportProd D) ∧
      (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ c →
        p ∣ sigma c*shifts D → p ∈ L) ∧
      (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p ≠ 2 →
        (sigma c*shifts D).factorization p ≤ c.factorization p + if p ∈ L then 1 else 0) ∧
      (Tendsto (fun K => realAbundancy (supportPrefix L K)) atTop (𝓝 (coreLimit c)))
    let mersenneSupport (L : Set ℕ) : Set ℕ := {q ∈ L | ∃ k : ℕ, 1+q = 2^k}
    let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
      {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
    let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
      ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
        L = (D : Set ℕ) ∪ chainFamily R Q ∧
        (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
        (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
    ∀ {c : ℕ} {L : Set ℕ} (_hc : 0<c)
        (_H : LimitingSupport c L) (_hm : (mersenneSupport L).Finite),
    HasMultipleBinaryTails L := by
  classical
  let sigma (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)
  let supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q
  let abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q
  let supportPrefix (L : Set ℕ) (K : ℕ) : Finset ℕ := by
    classical exact (Finset.range (2^K)).filter (· ∈ L)
  let realAbundancy (D : Finset ℕ) : ℝ := ((∏ q ∈ D, abundance q : ℚ) : ℝ)
  let coreLimit (c : ℕ) : ℝ := 2*(c:ℝ)/(sigma c:ℝ)
  let LimitingSupport (c : ℕ) (L : Set ℕ) : Prop :=
    (L.Infinite) ∧
    (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c) ∧
    (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → sigma c*shifts D < 2*c*supportProd D) ∧
    (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ c →
      p ∣ sigma c*shifts D → p ∈ L) ∧
    (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p ≠ 2 →
      (sigma c*shifts D).factorization p ≤ c.factorization p + if p ∈ L then 1 else 0) ∧
    (Tendsto (fun K => realAbundancy (supportPrefix L K)) atTop (𝓝 (coreLimit c)))
  let chainScale (e : ℕ → ℕ) (i : ℕ) : ℕ := Nat.rec 1 (fun n y => 2^(e n)*y) i
  let chainUpper (q e : ℕ → ℕ) (n : ℕ) : ℝ := (q n:ℝ)/(Nat.cast (R := ℝ) (chainScale e n))
  let chainLower (q e : ℕ → ℕ) (n : ℕ) : ℝ := ((q n:ℝ)-1)/(Nat.cast (R := ℝ) (chainScale e n))
  let chainProduct (q : ℕ → ℕ) (n : ℕ) : ℝ :=
    ∏ k ∈ Finset.range (n+1), ((q k:ℝ)+1)/(q k:ℝ)
  let chainPrefix (q : ℕ → ℕ) (n : ℕ) : Finset ℕ := (Finset.range (n+1)).image q
  let HasBinaryChainTail (L : Set ℕ) : Prop :=
    ∃ (D : Finset ℕ) (q e : ℕ → ℕ), L = (D : Set ℕ) ∪ Set.range q ∧
      (∀ n, q n ∉ D) ∧ (∀ n, 0 < e n) ∧ (∀ n, q (n+1)+1 = 2^(e n)*q n)
  let limitParents (L : Set ℕ) (p : ℕ) : Set ℕ := {q | q ∈ L ∧ p ∣ 1+q}
  let mersenneSupport (L : Set ℕ) : Set ℕ := {q ∈ L | ∃ k : ℕ, 1+q = 2^k}
  let limitRoots (c : ℕ) (L : Set ℕ) : Set ℕ := mersenneSupport L ∪
    ⋃ p ∈ (c.primeFactors.filter (· ≠ 2) : Set ℕ), limitParents L p
  let ascendingParent (L : Set ℕ) (p : ℕ) : ℕ := by
    classical exact if h : ∃ q, q ∈ limitParents L p then h.choose else p
  let orbitValues (f : ℕ → ℕ) (r : ℕ) : Set ℕ := Set.range fun n : ℕ => f^[n] r
  let orbitFamily (f : ℕ → ℕ) (B : Finset ℕ) : Set ℕ := {x | ∃ r ∈ B, x ∈ orbitValues f r}
  let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
    {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
  let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
    ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
      L = (D : Set ℕ) ∪ chainFamily R Q ∧
      (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
      (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)

  have odd_factor_of_shift {q : ℕ} (hnot : ¬∃ k : ℕ, 1+q = 2^k) :
      ∃ p : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ p ∣ 1+q  := by
    let b := ordCompl[2] (1+q)
    have hb : b ≠ 1 := by
      intro hx
      apply hnot
      refine ⟨(1+q).factorization 2, ?_⟩
      have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
      change 2^((1+q).factorization 2) * b = 1+q at h
      simpa [hx] using h.symm
    obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd hb
    refine ⟨p, hp, ?_, hpb.trans (Nat.ordCompl_dvd _ _)⟩
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0) hpb

  have child_size {q p : ℕ} (pr : q.Prime) (hodd : q ≠ 2) (pp : p.Prime)
      (hp : p ≠ 2) (hdiv : p ∣ 1+q) : 2*p ≤ 1+q  := by
    obtain ⟨x,hx⟩ := pr.odd_of_ne_two hodd
    have heven : 2 ∣ 1+q := ⟨x+1, by omega⟩
    obtain ⟨k,hk⟩ := hdiv
    have h0 : k ≠ 0 := by rintro rfl; simp at hk
    have h1 : k ≠ 1 := by
      rintro rfl
      simp only [mul_one] at hk
      have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp (hk ▸ heven)
      exact hp h.symm
    rw [hk]
    exact (Nat.mul_le_mul_right p (show 2 ≤ k by omega)).trans_eq (Nat.mul_comm k p)

  have abundance_times_support {T : Finset ℕ} (pos : ∀ q ∈ T, 0 < q) :
      (∏ q ∈ T, abundance q)*(supportProd T : ℚ) = (shifts T : ℚ)  := by
    unfold supportProd shifts
    push_cast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have hn : (q:ℚ) ≠ 0 := by exact_mod_cast (pos q hq).ne'
    unfold abundance
    field_simp
    ring

  have sigma_pos (c : ℕ) : 0 < sigma c  := Finset.prod_pos fun q hq => by omega

  have realAbundancy_eq_ratio {D : Finset ℕ} (pos : ∀ q ∈ D, 0 < q) :
      realAbundancy D = (shifts D : ℝ) / (supportProd D : ℝ)  := by
    have hp : 0 < supportProd D := Finset.prod_pos pos
    apply (eq_div_iff (by exact_mod_cast hp.ne' : (supportProd D : ℝ) ≠ 0)).mpr
    have hr := congrArg (fun x : ℚ => (x:ℝ)) (abundance_times_support pos)
    simpa only [realAbundancy,Rat.cast_mul,Rat.cast_natCast] using hr

  have strict_abundancy_of_ratio {c : ℕ} {D : Finset ℕ}
      (pos : ∀ p ∈ D, 0 < p) (hn' : sigma c*shifts D < 2*c*supportProd D) :
      realAbundancy D < coreLimit c  := by
    have hp : 0 < supportProd D := Finset.prod_pos pos
    rw [realAbundancy_eq_ratio pos]
    unfold coreLimit
    apply (div_lt_div_iff₀ (by exact_mod_cast hp) (by exact_mod_cast sigma_pos c)).mpr
    rw [Nat.mul_comm (sigma c)] at hn'
    exact_mod_cast hn'

  have power_interval_upper {i j d v : ℕ} (hlo : v < 2^i*d)
      (hhi : 2^j*d ≤ 2*v) : j ≤ i  := by
    by_contra! h
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
    have hm := Nat.mul_le_mul_right d hp
    rw [pow_succ] at hm
    nlinarith

  have prime_chain_no_bounded_remainders {q e d : ℕ → ℕ} {v : ℕ}
      (pr : ∀ n, (q n).Prime) (ho : ∀ n, q n ≠ 2) (inc : StrictMono q)
      (step : ∀ n, q (n+1)+1 = 2^(e n)*q n)
      (pos : ∀ n, 0 < d n) (lim : ∀ n, d n ≤ v)
      (remStep : ∀ n, d (n+1)+v = 2^(e n)*d n) : False  := by
    classical
    have lower (n : ℕ) : v < 2^(e n)*d n := by rw [← remStep]; have := pos (n+1); omega
    have upper (n : ℕ) : 2^(e n)*d n ≤ 2*v := by rw [← remStep]; have := lim (n+1); omega
    have sameExp {n m : ℕ} (h : d n = d m) : e n = e m := by
      apply le_antisymm
      · exact power_interval_upper (lower m) (h ▸ upper n)
      · exact power_interval_upper (lower n) (h.symm ▸ upper m)
    have sameNext {n m : ℕ} (h : d n = d m) : d (n+1) = d (m+1) := by
      have hn := remStep n
      rw [sameExp h, h, ← remStep m] at hn
      omega
    have propagate {n m : ℕ} (h : d n = d m) (t : ℕ) : d (n+t) = d (m+t) := by
      induction t with
      | zero => exact h
      | succ t ih => exact sameNext ih
    obtain ⟨i,j,hij,hij'⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
      (f := d) (fun n => Finset.mem_range.mpr (show d n < v+1 by have := lim n; omega))
      (Finset.range (v+1)).finite_toSet
    let T := j-i
    have hT : 0 < T := Nat.sub_pos_of_lt hij
    have hfirst : d i = d (i+T) := by simpa [T,Nat.add_sub_of_le hij.le] using hij'
    have cycles (k : ℕ) : d i = d (i+k*T) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have h := propagate hfirst (k*T)
        simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_comm T (k*T)] using ih.trans h
    let p := q i
    let : Fact (Nat.Prime p) := ⟨pr i⟩
    have htwo : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
      exact ho i ((Nat.prime_dvd_prime_iff_eq (pr i) Nat.prime_two).mp hd)
    have castStep (n : ℕ) : (q (n+1) : ZMod p) + 1 = (2 : ZMod p)^(e n)*(q n : ZMod p) := by
      exact_mod_cast congrArg (fun z : ℕ => (z : ZMod p)) (step n)
    have cancel {n m : ℕ} (h : d n = d m) (t : ℕ) :
        (q (n+t) : ZMod p) = (q (m+t) : ZMod p) → (q n : ZMod p) = (q m : ZMod p) := by
      induction t with
      | zero => exact id
      | succ t ih =>
        intro he
        apply ih
        apply mul_left_cancel₀ (pow_ne_zero (e (m+t)) htwo)
        rw [← sameExp (propagate h t), ← castStep (n+t), sameExp (propagate h t), ← castStep (m+t)]
        exact congrArg (· + 1) he
    let z (k : ℕ) : ZMod p := q (i+k*T)
    obtain ⟨k,l,hkl,hz⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := z)
      (fun _ => Set.mem_univ _) (Set.finite_univ : (Set.univ : Set (ZMod p)).Finite)
    let u := l-k
    have hu : 0<u := Nat.sub_pos_of_lt hkl
    have hl : u+k = l := Nat.sub_add_cancel hkl.le
    have idx : i+u*T+k*T = i+l*T := by rw [Nat.add_assoc, ← Nat.add_mul,hl]
    have hcast := cancel (cycles u) (k*T) (by simpa only [idx,z] using hz)
    have zero : (q (i+u*T) : ZMod p) = 0 := hcast.symm.trans (ZMod.natCast_self p)
    have dvd := (ZMod.natCast_eq_zero_iff _ p).mp zero
    have eq := (Nat.prime_dvd_prime_iff_eq (pr i) (pr (i+u*T))).mp dvd
    have hlt : i < i+u*T := Nat.lt_add_of_pos_right (Nat.mul_pos hu hT)
    exact (inc hlt).ne eq

  have chainScale_pos (e : ℕ → ℕ) (n : ℕ) : 0 < chainScale e n  := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => exact Nat.mul_pos (by positivity) ih

  have chain_factor_two {e : ℕ → ℕ} (he : ∀ n, 0 < e n) (n : ℕ) : 2 ≤ 2^(e n)  := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ e n from he n)

  have chain_strictMono {q e : ℕ → ℕ} (pr : ∀ n, (q n).Prime) (he : ∀ n, 0 < e n)
      (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) : StrictMono q  := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hf := Nat.mul_le_mul_right (q n) (chain_factor_two he n)
    have hp := (pr n).two_le
    have h := step n
    omega

  have chain_intervals {q e : ℕ → ℕ} (he : ∀ n, 0 < e n)
      (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) :
      StrictAnti (chainUpper q e) ∧ Monotone (chainLower q e)  := by
    have sc (n : ℕ) : (Nat.cast (R := ℝ) (chainScale e (n+1))) = (2:ℝ)^(e n)*(Nat.cast (R := ℝ) (chainScale e n)) := by
      simp [chainScale]
    have st (n : ℕ) : (q (n+1):ℝ)+1 = (2:ℝ)^(e n)*(q n:ℝ) := by exact_mod_cast step n
    have pos (n : ℕ) : (0:ℝ) < Nat.cast (R := ℝ) (chainScale e n) := by exact_mod_cast chainScale_pos e n
    constructor
    · apply strictAnti_nat_of_succ_lt
      intro n
      apply (div_lt_div_iff₀ (pos (n+1)) (pos n)).mpr
      rw [sc]
      calc
        (q (n+1):ℝ)*(Nat.cast (R := ℝ) (chainScale e n)) < ((2:ℝ)^(e n)*(q n:ℝ))*(Nat.cast (R := ℝ) (chainScale e n)) :=
          mul_lt_mul_of_pos_right (by linarith [st n]) (pos n)
        _ = _ := by ring
    · apply monotone_nat_of_le_succ
      intro n
      apply (div_le_div_iff₀ (pos n) (pos (n+1))).mpr
      rw [sc]
      have hf : (2:ℝ) ≤ 2^(e n) := by exact_mod_cast chain_factor_two he n
      calc
        _ = (((q n:ℝ)-1)*(2:ℝ)^(e n))*(Nat.cast (R := ℝ) (chainScale e n)) := by ring
        _ ≤ ((q (n+1):ℝ)-1)*(Nat.cast (R := ℝ) (chainScale e n)) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hf,st n]) (pos n).le

  have chain_lower_le_upper (q e : ℕ → ℕ) (n : ℕ) :
      chainLower q e n ≤ chainUpper q e n  := div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

  have chain_no_rational_normalized_limit {q e : ℕ → ℕ}
      (pr : ∀ n, (q n).Prime) (ho : ∀ n, q n ≠ 2) (he : ∀ n, 0 < e n)
      (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) (u v : ℕ) (hv : 0<v) :
      ¬Tendsto (chainUpper q e) atTop (𝓝 ((u:ℝ)/v))  := by
    intro hlim
    obtain ⟨ha,hm⟩ := chain_intervals he step
    have upper (n : ℕ) : (u:ℝ)/v < chainUpper q e n :=
      (ha.antitone.le_of_tendsto hlim (n+1)).trans_lt (ha (Nat.lt_succ_self n))
    have lower (n : ℕ) : chainLower q e n ≤ (u:ℝ)/v :=
      ge_of_tendsto hlim ((eventually_ge_atTop n).mono fun m h =>
        (hm h).trans (chain_lower_le_upper q e m))
    have vpos : (0:ℝ) < v := by exact_mod_cast hv
    have spos (n : ℕ) : (0:ℝ) < Nat.cast (R := ℝ) (chainScale e n) := by exact_mod_cast chainScale_pos e n
    have hgap (n : ℕ) : u*chainScale e n < v*q n := by
      have h := (div_lt_div_iff₀ vpos (spos n)).mp (upper n)
      rw [mul_comm (q n:ℝ)] at h
      exact_mod_cast h
    have hcap (n : ℕ) : v*q n ≤ u*chainScale e n+v := by
      have h := (div_le_div_iff₀ (spos n) vpos).mp (lower n)
      have h' : (v:ℝ)*(q n:ℝ) ≤ (u:ℝ)*(Nat.cast (R := ℝ) (chainScale e n))+v := by nlinarith only [h]
      exact_mod_cast h'
    let d (n : ℕ) := v*q n-u*chainScale e n
    have balance (n : ℕ) : d n + u*chainScale e n = v*q n := Nat.sub_add_cancel (hgap n).le
    have inc := chain_strictMono pr he step
    apply prime_chain_no_bounded_remainders pr ho inc step (d := d) (v := v)
    · exact fun n => Nat.sub_pos_of_lt (hgap n)
    · intro n
      have := balance n
      have := hcap n
      omega
    · intro n
      have h0 := congrArg (fun z => 2^(e n)*z) (balance n)
      have h1 := balance (n+1)
      have h2 := congrArg (fun z => v*z) (step n)
      rw [show chainScale e (n+1) = 2^(e n)*chainScale e n by rfl] at h1
      nlinarith only [h0,h1,h2]

  have chain_product_normalized {q e : ℕ → ℕ} (hp : ∀ n, 0 < q n)
      (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) (n : ℕ) :
      chainProduct q n * chainUpper q e n = (q 0:ℝ)+1  := by
    have hq (k : ℕ) : (q k:ℝ) ≠ 0 := by exact_mod_cast (hp k).ne'
    have hs (k : ℕ) : (Nat.cast (R := ℝ) (chainScale e k)) ≠ 0 := by exact_mod_cast (chainScale_pos e k).ne'
    induction n with
    | zero => simp [chainProduct,chainUpper,chainScale,hq]
    | succ n ih =>
      have hstep : ((q (n+1):ℝ)+1) = (2:ℝ)^(e n)*(q n:ℝ) := by exact_mod_cast step n
      have localStep : (((q (n+1):ℝ)+1)/(q (n+1):ℝ))*chainUpper q e (n+1) = chainUpper q e n := by
        unfold chainUpper
        rw [show chainScale e (n+1) = 2^(e n)*chainScale e n by rfl]
        push_cast
        field_simp [hq,hs]
        nlinarith only [hstep]
      change ((∏ k ∈ Finset.range (n+1+1), ((q k:ℝ)+1)/(q k:ℝ)) * _) = _
      rw [Finset.prod_range_succ, mul_assoc, localStep]
      exact ih

  have chain_no_rational_product {q e : ℕ → ℕ} (pr : ∀ n, (q n).Prime)
      (ho : ∀ n, q n ≠ 2) (he : ∀ n, 0 < e n) (step : ∀ n, q (n+1)+1 = 2^(e n)*q n)
      (u v : ℕ) (hu : 0<u) (hv : 0<v) : ¬Tendsto (chainProduct q) atTop (𝓝 ((u:ℝ)/v))  := by
    intro h
    have pos (n : ℕ) : (0:ℝ)<q n := by exact_mod_cast (pr n).pos
    have prodpos (n : ℕ) : 0 < chainProduct q n := Finset.prod_pos fun k _ =>
      div_pos (by linarith [pos k]) (pos k)
    have val (n : ℕ) : ((q 0:ℝ)+1)/chainProduct q n = chainUpper q e n := by
      apply (div_eq_iff (prodpos n).ne').mpr
      rw [mul_comm]
      exact (chain_product_normalized (fun i => (pr i).pos) step n).symm
    have hconst : Tendsto (fun _ : ℕ => (q 0:ℝ)+1) atTop (𝓝 ((q 0:ℝ)+1)) := tendsto_const_nhds
    have huv : (u:ℝ) / v ≠ 0 := div_ne_zero (by exact_mod_cast hu.ne') (by exact_mod_cast hv.ne')
    have hh := (hconst.div h huv).congr val
    have eq : ((q 0:ℝ)+1)/((u:ℝ)/v) = (((q 0+1)*v:ℕ):ℝ)/(u:ℝ) := by
      push_cast
      rw [div_div_eq_mul_div]
    rw [eq] at hh
    exact chain_no_rational_normalized_limit pr ho he step ((q 0+1)*v) u hu hh

  have realAbundancy_mono {D E : Finset ℕ} (h : D ⊆ E) (pos : ∀ q ∈ E, 0 < q) :
      realAbundancy D ≤ realAbundancy E  := by
    unfold realAbundancy
    apply (Rat.cast_le (K := ℝ)).mpr
    apply Finset.prod_le_prod_of_subset_of_one_le h
    · intro q _
      unfold abundance
      positivity
    · intro q hq _
      have hp : (0:ℚ) < q := by exact_mod_cast pos q hq
      apply (le_div_iff₀ hp).mpr
      linarith

  have limiting_product_of_exhaustion {c : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
      (E : ℕ → Finset ℕ) (sub : ∀ n, (E n : Set ℕ) ⊆ L)
      (cover : ∀ p ∈ L, ∀ᶠ n in atTop, p ∈ E n) :
      Tendsto (fun n => realAbundancy (E n)) atTop (𝓝 (coreLimit c))  := by
    classical
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨K,hK⟩ := ((tendsto_order.mp H.2.2.2.2.2).1 x hx).exists
      have he : ∀ᶠ n in atTop, ∀ p ∈ supportPrefix L K, p ∈ E n :=
        (eventually_all_finset _).mpr fun p hp => cover p (Finset.mem_filter.mp hp).2
      filter_upwards [he] with n hn
      exact hK.trans_le (realAbundancy_mono (fun p hp => hn p hp)
        (fun q hq => (H.2.1 q (sub n hq)).1.pos))
    · intro x hx
      apply Eventually.of_forall
      intro n
      exact (strict_abundancy_of_ratio (fun p hp => (H.2.1 p (sub n hp)).1.pos)
        (H.2.2.1 (E n) (sub n))).trans hx

  have realAbundancy_chainPrefix (q : ℕ → ℕ) (hq : Function.Injective q) (n : ℕ) :
      realAbundancy (chainPrefix q n) = chainProduct q n  := by
    unfold realAbundancy chainPrefix chainProduct
    rw [Finset.prod_image (fun _ _ _ _ h => hq h)]
    push_cast
    simp [abundance]

  have limiting_support_no_single_chain {c : ℕ} {L : Set ℕ} (hc : 0<c)
      (H : LimitingSupport c L) : ¬HasBinaryChainTail L  := by
    classical
    rintro ⟨D,q,e,hL,hdis,he,hs⟩
    have hD : (D : Set ℕ) ⊆ L := fun p hp => hL ▸ Or.inl hp
    have hq (n : ℕ) : q n ∈ L := hL ▸ Or.inr ⟨n,rfl⟩
    have pr (n : ℕ) := (H.2.1 (q n) (hq n)).1
    have ho (n : ℕ) := (H.2.1 (q n) (hq n)).2.1
    have inc := chain_strictMono pr he hs
    let E (n : ℕ) := D ∪ chainPrefix q n
    have sub (n : ℕ) : (E n : Set ℕ) ⊆ L := by
      intro p hp
      rcases Finset.mem_union.mp hp with h | h
      · exact hD h
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
        exact hq j
    have cover (p : ℕ) (hp : p ∈ L) : ∀ᶠ n in atTop, p ∈ E n := by
      rw [hL] at hp
      rcases hp with h | ⟨j,rfl⟩
      · exact Eventually.of_forall fun _ => Finset.mem_union_left _ h
      · filter_upwards [eventually_ge_atTop j] with n hn
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
    have split (n : ℕ) : realAbundancy (E n) = realAbundancy D*chainProduct q n := by
      have disj : Disjoint D (chainPrefix q n) := by
        apply Finset.disjoint_left.mpr
        intro p hp hc
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
        exact hdis j hp
      rw [← realAbundancy_chainPrefix q inc.injective n]
      unfold E realAbundancy
      rw [Finset.prod_union disj,Rat.cast_mul]
    have posD (p : ℕ) (hp : p ∈ D) := (H.2.1 p (hD hp)).1.pos
    have dp : 0 < supportProd D := Finset.prod_pos posD
    have ds : 0 < shifts D := Finset.prod_pos fun p hp => by omega
    have cs : 0 < sigma c := Finset.prod_pos fun p hp => by omega
    have Apos : 0 < realAbundancy D := by
      rw [realAbundancy_eq_ratio posD]
      exact div_pos (by exact_mod_cast ds) (by exact_mod_cast dp)
    have hlim := (limiting_product_of_exhaustion H E sub cover).div_const (realAbundancy D)
    have hval (n : ℕ) : realAbundancy (E n) / realAbundancy D = chainProduct q n := by
      rw [split,mul_div_cancel_left₀ _ Apos.ne']
    have hfin := hlim.congr hval
    have hrat : coreLimit c / realAbundancy D =
        ((2*c*supportProd D:ℕ):ℝ)/((sigma c*shifts D:ℕ):ℝ) := by
      unfold coreLimit
      rw [realAbundancy_eq_ratio posD]
      push_cast
      have hcs : (sigma c:ℝ) ≠ 0 := by exact_mod_cast cs.ne'
      have hds : (shifts D:ℝ) ≠ 0 := by exact_mod_cast ds.ne'
      have hdp : (supportProd D:ℝ) ≠ 0 := by exact_mod_cast dp.ne'
      field_simp
    rw [hrat] at hfin
    exact chain_no_rational_product pr ho he hs _ _ (by positivity) (Nat.mul_pos cs ds) hfin

  have limit_parent_card {c p : ℕ} {L : Set ℕ} (H : LimitingSupport c L) (pr : p.Prime)
      (ho : p ≠ 2) {D : Finset ℕ} (hD : (D : Set ℕ) ⊆ limitParents L p) :
      D.card ≤ c.factorization p + if p ∈ L then 1 else 0  := by
    classical
    have sub : (D : Set ℕ) ⊆ L := fun q hq => (hD hq).1
    have hd : p^D.card ∣ shifts D := by
      simpa [shifts] using Finset.prod_dvd_prod_of_dvd (s := D) (fun _ => p)
        (fun q => 1+q) (fun q hq => (hD hq).2)
    have nz : sigma c*shifts D ≠ 0 := by
      apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
    have hg := (pr.pow_dvd_iff_le_factorization nz).mp (dvd_mul_of_dvd_right hd (sigma c))
    exact hg.trans (H.2.2.2.2.1 D sub p ho)

  have limit_parents_finite {c p : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
      (pr : p.Prime) (ho : p ≠ 2) : (limitParents L p).Finite  := by
    classical
    by_contra hinf
    let b := c.factorization p + if p ∈ L then 1 else 0
    obtain ⟨D,sub,sz⟩ := Set.Infinite.exists_subset_card_eq hinf (b+1)
    have le : D.card ≤ b := limit_parent_card H pr ho sub
    omega

  have limit_parent_unique {c p x y : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
      (hp : p ∈ L) (hx : x ∈ limitParents L p) (hy : y ∈ limitParents L p) : x=y  := by
    classical
    by_contra hne
    have sub : (({x,y} : Finset ℕ) : Set ℕ) ⊆ limitParents L p := by
      intro t ht
      rcases Finset.mem_insert.mp ht with h | h
      · exact h ▸ hx
      · exact Finset.mem_singleton.mp h ▸ hy
    have h := limit_parent_card H (H.2.1 p hp).1 (H.2.1 p hp).2.1 sub
    simp [hne,hp,Nat.factorization_eq_zero_of_not_dvd (H.2.1 p hp).2.2] at h

  have limit_roots_finite {c : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
      (hm : (mersenneSupport L).Finite) : (limitRoots c L).Finite  := by
    apply hm.union
    apply (c.primeFactors.filter (· ≠ 2)).finite_toSet.biUnion
    intro p hp
    exact limit_parents_finite H (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Finset.mem_filter.mp hp).2

  have limit_descending_child {c q : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
      (hq : q ∈ L) (hn : q ∉ limitRoots c L) : ∃ p ∈ L, p < q ∧ p ∣ 1+q  := by
    classical
    have hm : ¬∃ k : ℕ, 1+q = 2^k := fun h => hn (Or.inl ⟨hq,h⟩)
    obtain ⟨p,pr,ho,hd⟩ := odd_factor_of_shift hm
    have hnc : ¬p ∣ c := by
      intro hpc
      apply hn
      right
      apply Set.mem_iUnion.mpr
      refine ⟨p,Set.mem_iUnion.mpr ⟨?_,hq,hd⟩⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,hpc,hc.ne'⟩,ho⟩
    have hsub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using hq
    have hp := H.2.2.2.1 {q} hsub p pr ho hnc
      (dvd_mul_of_dvd_right (by simpa [shifts] using hd) (sigma c))
    have hs := child_size (H.2.1 q hq).1 (H.2.1 q hq).2.1 pr ho hd
    have h2 := pr.two_le
    exact ⟨p,hp,by omega,hd⟩

  have ascendingParent_eq {c p q : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
      (hp : p ∈ L) (hq : q ∈ limitParents L p) : ascendingParent L p = q  := by
    classical
    have ex : ∃ t, t ∈ limitParents L p := ⟨q,hq⟩
    unfold ascendingParent
    rw [dif_pos ex]
    exact limit_parent_unique H hp ex.choose_spec hq

  have limit_reached_from_root {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
      (q : ℕ) (hq : q ∈ L) : ∃ r ∈ limitRoots c L, ∃ n : ℕ, (ascendingParent L)^[n] r = q  := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      by_cases root : q ∈ limitRoots c L
      · exact ⟨q,root,0,rfl⟩
      · obtain ⟨p,hp,lt,hd⟩ := limit_descending_child hc H hq root
        obtain ⟨r,hr,n,hn⟩ := ih p lt hp
        refine ⟨r,hr,n+1,?_⟩
        rw [Function.iterate_succ_apply',hn]
        exact ascendingParent_eq H hp ⟨hq,hd⟩

  have orbitFamily_insert (f : ℕ → ℕ) (r : ℕ) (B : Finset ℕ) :
      orbitFamily f (insert r B) = orbitValues f r ∪ orbitFamily f B  := by
    ext x
    simp [orbitFamily,or_and_right,exists_or]

  have orbit_difference_finite {f : ℕ → ℕ} {r s : ℕ}
      (meet : ¬Disjoint (orbitValues f r) (orbitValues f s)) :
      (orbitValues f r \ orbitValues f s).Finite  := by
    classical
    obtain ⟨x,⟨i,hi⟩,⟨j,hj⟩⟩ := Set.not_disjoint_iff.mp meet
    change f^[i] r = x at hi
    change f^[j] s = x at hj
    have same (t : ℕ) : f^[t+i] r = f^[t+j] s := by rw [Function.iterate_add_apply,
      Function.iterate_add_apply,hi,hj]
    let P := (Finset.range i).image fun n => f^[n] r
    apply P.finite_toSet.subset
    rintro y ⟨⟨k,rfl⟩,hn⟩
    by_cases hk : k < i
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
    · apply False.elim
      apply hn
      refine ⟨(k-i)+j,?_⟩
      simpa only [Nat.sub_add_cancel (by omega : i ≤ k)] using (same (k-i)).symm

  have finite_family_orbit_representatives (f : ℕ → ℕ) (B : Finset ℕ) :
      ∃ R : Finset ℕ, R ⊆ B ∧ (∀ r ∈ R, (orbitValues f r).Infinite) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (orbitValues f r) (orbitValues f s)) ∧
        (orbitFamily f B \ orbitFamily f R).Finite  := by
    classical
    induction B using Finset.induction_on with
    | empty => exact ⟨∅,by simp,by simp,by simp,by simp⟩
    | @insert r B hr ih =>
      obtain ⟨R,sub,inf,dis,remaining⟩ := ih
      have sub' : R ⊆ insert r B := sub.trans (Finset.subset_insert _ _)
      have keep (h : (orbitValues f r \ orbitFamily f R).Finite) :
          (orbitFamily f (insert r B) \ orbitFamily f R).Finite := by
        rw [orbitFamily_insert,Set.union_sdiff_distrib]
        exact h.union remaining
      by_cases hfin : (orbitValues f r).Finite
      · exact ⟨R,sub',inf,dis,keep (hfin.subset Set.sdiff_subset)⟩
      by_cases hits : ∃ s ∈ R, ¬Disjoint (orbitValues f r) (orbitValues f s)
      · obtain ⟨s,hs,hm⟩ := hits
        apply Exists.intro R
        refine ⟨sub',inf,dis,keep ((orbit_difference_finite hm).subset ?_)⟩
        exact fun x hx => ⟨hx.1,fun hh => hx.2 ⟨s,hs,hh⟩⟩
      · have apart (s : ℕ) (hs : s ∈ R) : Disjoint (orbitValues f r) (orbitValues f s) := by
          by_contra hn
          exact hits ⟨s,hs,hn⟩
        refine ⟨insert r R,Finset.insert_subset (Finset.mem_insert_self ..) sub',?_,?_,?_⟩
        · intro s hs
          rcases Finset.mem_insert.mp hs with h | h
          · exact h ▸ hfin
          · exact inf s h
        · intro s hs t ht hne
          by_cases hsr : s=r
          · subst s
            exact apart t ((Finset.mem_insert.mp ht).resolve_left (Ne.symm hne))
          · have hsR := (Finset.mem_insert.mp hs).resolve_left hsr
            by_cases htr : t=r
            · subst t
              exact (apart s hsR).symm
            · exact dis s hsR t ((Finset.mem_insert.mp ht).resolve_left htr) hne
        · rw [orbitFamily_insert,orbitFamily_insert]
          apply remaining.subset
          intro x hx
          refine ⟨hx.1.resolve_left (fun h => hx.2 (Or.inl h)),fun h => hx.2 (Or.inr h)⟩

  have finite_orbit_of_fixed_iterate {f : ℕ → ℕ} {r n : ℕ}
      (hfix : f (f^[n] r) = f^[n] r) : (orbitValues f r).Finite  := by
    classical
    let P := (Finset.range (n+1)).image fun k => f^[k] r
    apply P.finite_toSet.subset
    rintro x ⟨k,rfl⟩
    by_cases hk : k ≤ n
    · exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by omega),rfl⟩
    · have eq : f^[k] r = f^[n] r := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : n≤k), Function.iterate_add_apply]
        exact Function.iterate_fixed hfix _
      exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),eq.symm⟩

  have limit_root_mem {c r : ℕ} {L : Set ℕ} (h : r ∈ limitRoots c L) : r ∈ L  := by
    rcases h with h | h
    · exact h.1
    · obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
      obtain ⟨_,hm⟩ := Set.mem_iUnion.mp hp
      exact hm.1

  have ascendingParent_alternative (L : Set ℕ) (p : ℕ) :
      ascendingParent L p = p ∨ ascendingParent L p ∈ limitParents L p  := by
    classical
    by_cases h : ∃ t, t ∈ limitParents L p
    · right
      simpa only [ascendingParent,dif_pos h] using h.choose_spec
    · left
      simp [ascendingParent,h]

  have limit_orbit_mem {L : Set ℕ} {r : ℕ} (hr : r ∈ L) (n : ℕ) :
      (ascendingParent L)^[n] r ∈ L  := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ascendingParent_alternative L ((ascendingParent L)^[n] r) with h | h
      · rwa [h]
      · exact h.1

  have infinite_limit_orbit_strict {c r : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
      (hr : r ∈ L) (inf : (orbitValues (ascendingParent L) r).Infinite) :
      StrictMono fun n : ℕ => (ascendingParent L)^[n] r  := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply']
    rcases ascendingParent_alternative L ((ascendingParent L)^[n] r) with h | h
    · exact False.elim (inf (finite_orbit_of_fixed_iterate h))
    · obtain ⟨pm,hd⟩ := h
      obtain ⟨pp,po,_⟩ := H.2.1 _ pm
      obtain ⟨qp,qo,_⟩ := H.2.1 _ (limit_orbit_mem hr n)
      have hc := child_size pp po qp qo hd
      have h2 := qp.two_le
      omega

  have limit_disjoint_orbits {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
      (hm : (mersenneSupport L).Finite) :
      ∃ R : Finset ℕ, (∀ r ∈ R, r ∈ L) ∧ (∀ r ∈ R, (orbitValues (ascendingParent L) r).Infinite) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (orbitValues (ascendingParent L) r)
          (orbitValues (ascendingParent L) s)) ∧ (L \ orbitFamily (ascendingParent L) R).Finite  := by
    classical
    let hB := limit_roots_finite H hm
    obtain ⟨R,sub,inf,dis,rem⟩ := finite_family_orbit_representatives (ascendingParent L) hB.toFinset
    refine ⟨R,fun r hr => limit_root_mem (hB.mem_toFinset.mp (sub hr)),inf,dis,rem.subset ?_⟩
    intro q hq
    obtain ⟨r,hr,n,hn⟩ := limit_reached_from_root hc H q hq.1
    exact ⟨⟨r,hB.mem_toFinset.mpr hr,n,hn⟩,hq.2⟩

  have simple_shift_not_square {c p q : ℕ} {L : Set ℕ} (H : LimitingSupport c L)
      (hp : p ∈ L) (hq : q ∈ L) : ¬p^2 ∣ 1+q  := by
    classical
    intro hs
    have sub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using hq
    obtain ⟨pr,ho,hc⟩ := H.2.1 p hp
    have up := H.2.2.2.2.1 {q} sub p ho
    rw [Nat.factorization_eq_zero_of_not_dvd hc,if_pos hp] at up
    have nz : sigma c * shifts {q} ≠ 0 := by
      apply mul_ne_zero <;> apply Finset.prod_ne_zero_iff.mpr <;> intros <;> omega
    have lo := (pr.pow_dvd_iff_le_factorization nz).mp
      (dvd_mul_of_dvd_right (by simpa [shifts] using hs) (sigma c))
    omega

  have binary_step_of_sole_odd_factor {p q : ℕ} (hsmall : p < q) (hd : p ∣ 1+q)
      (hn : ¬p^2 ∣ 1+q) (unique : ∀ s : ℕ, s.Prime → s ≠ 2 → s ∣ 1+q → s=p) :
      ∃ e : ℕ, 0<e ∧ q+1 = 2^e*p  := by
    obtain ⟨t,ht⟩ := hd
    have tpos : 0<t := by
      by_contra! h
      have : t=0 := by omega
      simp [this] at ht
    have ht' : 1+(t-1) = t := by omega
    have pow : ∃ e : ℕ, t=2^e := by
      by_contra h
      have h' : ¬∃ e : ℕ, 1+(t-1) = 2^e := by rwa [ht']
      obtain ⟨s,pr,ho,hdiv⟩ := odd_factor_of_shift h'
      rw [ht'] at hdiv
      have eq := unique s pr ho (ht ▸ dvd_mul_of_dvd_right hdiv p)
      subst s
      apply hn
      rw [ht,pow_two]
      exact Nat.mul_dvd_mul_left p hdiv
    obtain ⟨e,he⟩ := pow
    have elo : 0<e := by
      by_contra! h
      have : e=0 := by omega
      simp [this] at he
      rw [he,mul_one] at ht
      omega
    exact ⟨e,elo,by rw [Nat.add_comm q,ht,he,Nat.mul_comm]⟩

  have pure_orbit_steps {c : ℕ} {L : Set ℕ} (hc : 0<c) (H : LimitingSupport c L)
      (hm : (mersenneSupport L).Finite) (R : Finset ℕ) (mem : ∀ r ∈ R, r ∈ L)
      (inf : ∀ r ∈ R, (orbitValues (ascendingParent L) r).Infinite)
      (dis : ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (orbitValues (ascendingParent L) r)
        (orbitValues (ascendingParent L) s))
      (rem : (L \ orbitFamily (ascendingParent L) R).Finite) :
      ∃ K : ℕ, ∀ r ∈ R, ∀ n : ℕ, K ≤ n → ∃ e : ℕ, 0 < e ∧
        (ascendingParent L)^[n+1] r + 1 = 2^e*(ascendingParent L)^[n] r  := by
    classical
    let f := ascendingParent L
    let X := L \ orbitFamily f R
    let Z := limitRoots c L ∪ ⋃ s ∈ X, limitParents L s
    have finiteZ : Z.Finite := (limit_roots_finite H hm).union
      (rem.biUnion fun s hs => limit_parents_finite H (H.2.1 s hs.1).1 (H.2.1 s hs.1).2.1)
    obtain ⟨B,hB⟩ := finiteZ.bddAbove
    refine ⟨B,?_⟩
    intro r hr n hn
    let p := f^[n] r
    let q := f^[n+1] r
    have inc := infinite_limit_orbit_strict H (mem r hr) (inf r hr)
    have lo : p < q := inc (Nat.lt_succ_self n)
    have big : B < q := (show B ≤ n by omega).trans_lt ((Nat.lt_succ_self n).trans_le (inc.id_le (n+1)))
    have outside : q ∉ Z := fun hz => big.not_ge (hB hz)
    have pm : p ∈ L := limit_orbit_mem (mem r hr) n
    have qm : q ∈ L := limit_orbit_mem (mem r hr) (n+1)
    have pq : f p=q := (Function.iterate_succ_apply' f n r).symm
    have pd : p ∣ 1+q := by
      rcases ascendingParent_alternative L p with h | h
      · exact False.elim (lo.ne (h.symm.trans pq))
      · exact pq ▸ h.2
    apply binary_step_of_sole_odd_factor lo pd (simple_shift_not_square H pm qm)
    intro s sp so sd
    have sc : ¬s ∣ c := by
      intro hsc
      apply outside
      left
      right
      apply Set.mem_iUnion.mpr
      refine ⟨s,Set.mem_iUnion.mpr ⟨?_,qm,sd⟩⟩
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨sp,hsc,hc.ne'⟩,so⟩
    have sub : (({q} : Finset ℕ) : Set ℕ) ⊆ L := by simpa using qm
    have sm := H.2.2.2.1 {q} sub s sp so sc (dvd_mul_of_dvd_right (by simpa [shifts] using sd) (sigma c))
    have sf : s ∈ orbitFamily f R := by
      by_contra hx
      apply outside
      right
      exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨⟨sm,hx⟩,qm,sd⟩⟩
    obtain ⟨t,ht,m,hmt⟩ := sf
    change f^[m] t = s at hmt
    have sq : f^[m+1] t=q := by
      rw [Function.iterate_succ_apply',hmt]
      exact ascendingParent_eq H sm ⟨qm,sd⟩
    have tr : t=r := by
      by_contra ne
      exact Set.disjoint_left.mp (dis t ht r hr ne) (show q ∈ orbitValues f t from ⟨m+1,sq⟩)
        (show q ∈ orbitValues f r from ⟨n+1,rfl⟩)
    subst t
    have ix : m+1=n+1 := inc.injective sq
    have : m=n := by omega
    rw [this] at hmt
    exact hmt.symm

  have finite_mersennes_force_multiple_chains {c : ℕ} {L : Set ℕ} (hc : 0<c)
      (H : LimitingSupport c L) (hm : (mersenneSupport L).Finite) : HasMultipleBinaryTails L  := by
    classical
    obtain ⟨R,mem,inf,dis,rem⟩ := limit_disjoint_orbits hc H hm
    obtain ⟨K,steps⟩ := pure_orbit_steps hc H hm R mem inf dis rem
    let f := ascendingParent L
    let Q (r n : ℕ) := f^[K+n] r
    let U := chainFamily R Q
    let e (r n : ℕ) := if hr : r ∈ R then (steps r hr (K+n) (by omega)).choose else 1
    have eq (r n : ℕ) (hr : r ∈ R) : 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n := by
      simpa only [e,dif_pos hr,Q,f,Nat.add_assoc] using (steps r hr (K+n) (by omega)).choose_spec
    have into (r : ℕ) : Set.range (Q r) ⊆ orbitValues f r := fun x ⟨n,hn⟩ => ⟨K+n,hn⟩
    have umem : U ⊆ L := by
      rintro x ⟨r,hr,n,rfl⟩
      exact limit_orbit_mem (mem r hr) (K+n)
    let A := R.biUnion (fun r => (Finset.range K).image (fun n => f^[n] r))
    have hf : (L \ U).Finite := by
      apply (rem.union A.finite_toSet).subset
      intro x hx
      by_cases hd : x ∈ orbitFamily f R
      · right
        obtain ⟨r,hr,n,hn⟩ := hd
        change f^[n] r=x at hn
        have small : n<K := by
          by_contra! hlarge
          apply hx.2
          refine ⟨r,hr,n-K,?_⟩
          change f^[K+(n-K)] r=x
          rwa [Nat.add_sub_of_le hlarge]
        exact Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr small,hn⟩⟩
      · exact Or.inl ⟨hx.1,hd⟩
    let D := hf.toFinset
    have cover : L = (D : Set ℕ) ∪ U := by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ U
        · exact Or.inr h
        · exact Or.inl (hf.mem_toFinset.mpr ⟨hx,h⟩)
      · rintro (hd | hu)
        · exact (hf.mem_toFinset.mp hd).1
        · exact umem hu
    have noD (r : ℕ) (hr : r ∈ R) (n : ℕ) : Q r n ∉ D := fun hd =>
      (hf.mem_toFinset.mp hd).2 ⟨r,hr,n,rfl⟩
    have apart (r : ℕ) (hr : r ∈ R) (s : ℕ) (hs : s ∈ R) (ne : r ≠ s) :
        Disjoint (Set.range (Q r)) (Set.range (Q s)) := (dis r hr s hs ne).mono (into r) (into s)
    have card : 2 ≤ R.card := by
      by_contra! hsmall
      rcases Nat.eq_zero_or_pos R.card with hz | hz
      · have hr := Finset.card_eq_zero.mp hz
        have hU : U=∅ := by ext x; simp [U,chainFamily,hr]
        exact H.1 (by simpa [hU] using hf)
      · obtain ⟨r,hr⟩ := Finset.card_eq_one.mp (show R.card=1 by omega)
        have rm : r ∈ R := by simp [hr]
        have hU : U=Set.range (Q r) := by ext x; simp [U,chainFamily,hr]
        exact limiting_support_no_single_chain hc H ⟨D,Q r,e r,cover.trans (by rw [hU]),
          noD r rm,fun n => (eq r n rm).1,fun n => (eq r n rm).2⟩
    exact ⟨R,D,Q,e,card,cover,noD,apart,fun r hr n => eq r n hr⟩

  exact @finite_mersennes_force_multiple_chains

end Erdos1052.ForcedCore

/- Apply the limiting forest theorem of @manolosake, PR #50276, to a
moving-support sequence in which every persistent odd base has finite valuation. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter Classical Erdos1052.ForcedCore
open scoped Topology

theorem no_sink_limit_support :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
    let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
    let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
    let sigma (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
    let shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)
    let supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q
    let abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q
    let supportPrefix (L : Set ℕ) (K : ℕ) : Finset ℕ := by
      classical exact (Finset.range (2^K)).filter (· ∈ L)
    let realAbundancy (D : Finset ℕ) : ℝ := ((∏ q ∈ D, abundance q : ℚ) : ℝ)
    let coreLimit (c : ℕ) : ℝ := 2*(c:ℝ)/(sigma c:ℝ)
    let LimitingSupport (c : ℕ) (L : Set ℕ) : Prop :=
      (L.Infinite) ∧
      (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c) ∧
      (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → sigma c*shifts D < 2*c*supportProd D) ∧
      (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ c →
        p ∣ sigma c*shifts D → p ∈ L) ∧
      (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p ≠ 2 →
        (sigma c*shifts D).factorization p ≤ c.factorization p + if p ∈ L then 1 else 0) ∧
      (Tendsto (fun K => realAbundancy (supportPrefix L K)) atTop (𝓝 (coreLimit c)))
    ∀ {x : ℕ → ℕ} {T : Finset ℕ} {E : ℕ → Option ℕ}
        (_physical : ∀ i, Erdos1052.IsUnitaryPerfect (x i))
        (_descr : ∀ p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃ k : ℕ, 2≤k ∧ E p=some k))
        (_bounded : ∀ p∈T,E p≠none)
        (_stable : ∀p k, E p=some k → ∀ᶠ i in atTop,(x i).factorization p=k)
        (_infinite : (profileSimples E).Infinite)
        (_prod : HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ)),
    let c := ∏p∈T,p^(E p).getD 0;
        Odd c ∧ LimitingSupport c (profileSimples E) := by
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
  let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
  let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
  let sigma (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  let shifts (D : Finset ℕ) : ℕ := ∏ q ∈ D, (1 + q)
  let supportProd (D : Finset ℕ) : ℕ := ∏ q ∈ D, q
  let abundance (q : ℕ) : ℚ := ((q:ℚ)+1)/q
  let supportPrefix (L : Set ℕ) (K : ℕ) : Finset ℕ := by
    classical exact (Finset.range (2^K)).filter (· ∈ L)
  let realAbundancy (D : Finset ℕ) : ℝ := ((∏ q ∈ D, abundance q : ℚ) : ℝ)
  let coreLimit (c : ℕ) : ℝ := 2*(c:ℝ)/(sigma c:ℝ)
  let LimitingSupport (c : ℕ) (L : Set ℕ) : Prop :=
    (L.Infinite) ∧
    (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c) ∧
    (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → sigma c*shifts D < 2*c*supportProd D) ∧
    (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p.Prime → p ≠ 2 → ¬p ∣ c →
      p ∣ sigma c*shifts D → p ∈ L) ∧
    (∀ D : Finset ℕ, (D : Set ℕ) ⊆ L → ∀ p : ℕ, p ≠ 2 →
      (sigma c*shifts D).factorization p ≤ c.factorization p + if p ∈ L then 1 else 0) ∧
    (Tendsto (fun K => realAbundancy (supportPrefix L K)) atTop (𝓝 (coreLimit c)))
  have reduced {x : ℕ → ℕ} {T : Finset ℕ} {E : ℕ → Option ℕ}
      (physical : ∀ i, Erdos1052.IsUnitaryPerfect (x i))
      (descr : ∀ p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃ k : ℕ, 2≤k ∧ E p=some k))
      (bounded : ∀ p∈T,E p≠none)
      (stable : ∀p k, E p=some k → ∀ᶠ i in atTop,(x i).factorization p=k)
      (infinite : (profileSimples E).Infinite)
      (prod : HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ)) : let c := ∏p∈T,p^(E p).getD 0;
      Odd c ∧ LimitingSupport c (profileSimples E) := by
    let c := ∏p∈T,p^(E p).getD 0
    have data := finite_core_profile_data descr bounded stable
    change Odd c ∧ (∀ p ∈ profileSimples E,p.Prime ∧ p≠2 ∧ ¬p∣c) ∧
      ∀p : ℕ,p.Prime → p≠2 → ∀ᶠ i in atTop,(x i).factorization p =
        c.factorization p + if p∈profileSimples E then 1 else 0 at data
    obtain ⟨odd,pr,ledger⟩ := data
    have valid (p : ℕ) (h : p∈T) : p.Prime ∧ 2 ≤ (E p).getD 0 := by
      obtain ⟨pp,_,en|⟨j,hj,ej⟩⟩ := (descr p).mp h
      · exact (bounded p h en).elim
      · simpa [ej] using (show p.Prime ∧ 2≤j from ⟨pp,hj⟩)
    have target : (simpleProfileTarget T E : ℝ) = coreLimit c :=
      simple_profile_target_eq_core valid
    have coreprod : HasProd (simpleFactor E) (coreLimit c) := target ▸ prod
    obtain ⟨strict,limit⟩ := simple_euler_prefixes infinite coreprod
    have sp : 0 < sigma c := prod_pos fun _ _ => by positivity
    have cap (D : Finset ℕ) (h : (D : Set ℕ) ⊆ profileSimples E) := finite_capacity_for_profile physical odd pr (by
      intro p pp nt
      by_cases hp : p∈profileSimples E <;> simpa only [hp,if_true,if_false] using ledger p pp nt) D h
    refine ⟨odd,⟨infinite,pr,?_,?_,?_,?_⟩⟩
    · intro D h
      exact strict_natural_deficiency sp h (strict D h)
    · intro D h p pp nt ncore dv
      exact (cap D h).2 p pp nt ncore dv
    · intro D h p nt
      by_cases hp : p∈profileSimples E <;> simpa only [c,sigma,shifts,hp,if_true,if_false] using (cap D h).1 p nt
    · apply limit.congr
      intro K
      unfold realAbundancy supportPrefix abundance
      push_cast
      apply prod_congr _ (fun _ _ => rfl)
      ext p
      simp [profileSimples]
  exact @reduced

theorem no_sink_forest :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
    let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
    let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
    let mersenneSupport (L : Set ℕ) : Set ℕ := {q ∈ L | ∃ k : ℕ, 1+q = 2^k}
    let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
      {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
    let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
      ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
        L = (D : Set ℕ) ∪ chainFamily R Q ∧
        (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
        (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
    ∀ {x : ℕ → ℕ} {T : Finset ℕ} {E : ℕ → Option ℕ}
        (_physical : ∀ i, Erdos1052.IsUnitaryPerfect (x i))
        (_descr : ∀ p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃ k : ℕ, 2≤k ∧ E p=some k))
        (_bounded : ∀ p∈T,E p≠none)
        (_stable : ∀p k, E p=some k → ∀ᶠ i in atTop,(x i).factorization p=k)
        (_infinite : (profileSimples E).Infinite)
        (_prod : HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ)),
    (mersenneSupport (profileSimples E)).Infinite ∨ HasMultipleBinaryTails (profileSimples E) := by
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
  let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
  let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
  let mersenneSupport (L : Set ℕ) : Set ℕ := {q ∈ L | ∃ k : ℕ, 1+q = 2^k}
  let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
    {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
  let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
    ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
      L = (D : Set ℕ) ∪ chainFamily R Q ∧
      (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
      (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
  have reduced {x : ℕ → ℕ} {T : Finset ℕ} {E : ℕ → Option ℕ}
      (physical : ∀ i, Erdos1052.IsUnitaryPerfect (x i))
      (descr : ∀ p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃ k : ℕ, 2≤k ∧ E p=some k))
      (bounded : ∀ p∈T,E p≠none)
      (stable : ∀p k, E p=some k → ∀ᶠ i in atTop,(x i).factorization p=k)
      (infinite : (profileSimples E).Infinite)
      (prod : HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ)) : (mersenneSupport (profileSimples E)).Infinite ∨ HasMultipleBinaryTails (profileSimples E) := by
    obtain ⟨odd,lim⟩ := no_sink_limit_support physical descr bounded stable infinite prod
    rcases (mersenneSupport (profileSimples E)).finite_or_infinite with finite|inf
    · exact Or.inr (finite_mersennes_force_multiple_chains odd.pos lim finite)
    · exact Or.inl inf
  exact @reduced

theorem finite_profile_rays :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
    let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
    let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
    let mersenneSupport (L : Set ℕ) : Set ℕ := {q ∈ L | ∃ k : ℕ, 1+q = 2^k}
    let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
      {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
    let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
      ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
        L = (D : Set ℕ) ∪ chainFamily R Q ∧
        (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
        (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
    ∀ {x : ℕ → ℕ} {T : Finset ℕ} {E : ℕ → Option ℕ}
        (_hn : ∀ i, Erdos1052.IsUnitaryPerfect (x i))
        (_descr : ∀ p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃ k : ℕ, 2≤k ∧ E p=some k))
        (_bounded : ∀ p∈T,E p≠none)
        (_stable : ∀p k, E p=some k → ∀ᶠ i in atTop,(x i).factorization p=k)
        (_infinite : (profileSimples E).Infinite)
        (_prod : HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ))
        (_hm : (mersenneSupport (profileSimples E)).Finite),
    HasMultipleBinaryTails (profileSimples E) := by
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
  let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
  let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
  let mersenneSupport (L : Set ℕ) : Set ℕ := {q ∈ L | ∃ k : ℕ, 1+q = 2^k}
  let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
    {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
  let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
    ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
      L = (D : Set ℕ) ∪ chainFamily R Q ∧
      (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
      (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
  have reduced {x : ℕ → ℕ} {T : Finset ℕ} {E : ℕ → Option ℕ}
      (hn : ∀ i, Erdos1052.IsUnitaryPerfect (x i))
      (descr : ∀ p, p∈T ↔ p.Prime ∧ p≠2 ∧ (E p=none ∨ ∃ k : ℕ, 2≤k ∧ E p=some k))
      (bounded : ∀ p∈T,E p≠none)
      (stable : ∀p k, E p=some k → ∀ᶠ i in atTop,(x i).factorization p=k)
      (infinite : (profileSimples E).Infinite)
      (prod : HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ))
      (hm : (mersenneSupport (profileSimples E)).Finite) : HasMultipleBinaryTails (profileSimples E) := by
    obtain ⟨odd,lim⟩ := no_sink_limit_support hn descr bounded stable infinite prod
    exact finite_mersennes_force_multiple_chains odd.pos lim hm
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Telescoping successor factors along finitely many rays. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter
open scoped Topology

theorem ray_euler_telescoping :
    let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
    ∀ (q e : ℕ → ℕ) (_positive : ∀ n, 0 < q n)
        (_step : ∀ n, q (n+1) + 1 = 2^(e n)*q n) (n : ℕ),
    (∏ j ∈ range n, (1 + 1/(q (j+1) : ℝ))) * ((q n : ℝ)/(rayScale e n : ℝ)) = q 0 := by
  classical
  let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
  have reduced (q e : ℕ → ℕ) (positive : ∀ n, 0 < q n)
      (step : ∀ n, q (n+1) + 1 = 2^(e n)*q n) (n : ℕ) : (∏ j ∈ range n, (1 + 1/(q (j+1) : ℝ))) * ((q n : ℝ)/(rayScale e n : ℝ)) = q 0 := by
    induction n with
    | zero => simp [rayScale]
    | succ n ih =>
      have next : (q (n+1) : ℝ)+1 = (2:ℝ)^(e n)*(q n:ℝ) := by exact_mod_cast step n
      have scale : (rayScale e (n+1) : ℝ) = (rayScale e n : ℝ)*(2:ℝ)^(e n) := by
        simp [rayScale,Finset.sum_range_succ,pow_add]
      have qpos : (q (n+1) : ℝ) ≠ 0 := by exact_mod_cast (positive (n+1)).ne'
      have collapse :
          (1+1/(q (n+1) : ℝ))*((q (n+1) : ℝ)/(rayScale e (n+1) : ℝ)) =
            (q n : ℝ)/(rayScale e n : ℝ) := by
        rw [scale,← mul_div_assoc,add_mul,one_mul,div_mul_cancel₀ _ qpos,next]
        rw [mul_comm (rayScale e n : ℝ)]
        exact mul_div_mul_left _ _ (by positivity)
      rw [Finset.prod_range_succ,mul_assoc,collapse,ih]
  exact @reduced

theorem ray_euler_limit :
    let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
    ∀ {ι : Type*} (I : Finset ι) (q e : ι → ℕ → ℕ)
        (L : ι → ℝ) (A B : ℕ) (_hA : 0 < A) (_hB : 0 < B)
        (_positive : ∀ i ∈ I, ∀ n, 0 < q i n)
        (_step : ∀ i ∈ I, ∀ n, q i (n+1) + 1 = 2^(e i n)*q i n)
        (_limits : ∀ i ∈ I, Tendsto (fun n => (q i n : ℝ)/(rayScale (e i) n : ℝ)) atTop (𝓝 (L i)))
        (_euler : Tendsto (fun n => ∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ)))
          atTop (𝓝 ((A : ℝ)/B))),
    (∏ i ∈ I, L i) = ((B*(∏ i ∈ I, q i 0) : ℕ) : ℝ)/A := by
  classical
  let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
  have reduced {ι : Type _} (I : Finset ι) (q e : ι → ℕ → ℕ)
      (L : ι → ℝ) (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
      (positive : ∀ i ∈ I, ∀ n, 0 < q i n)
      (step : ∀ i ∈ I, ∀ n, q i (n+1) + 1 = 2^(e i n)*q i n)
      (limits : ∀ i ∈ I, Tendsto (fun n => (q i n : ℝ)/(rayScale (e i) n : ℝ)) atTop (𝓝 (L i)))
      (euler : Tendsto (fun n => ∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ)))
        atTop (𝓝 ((A : ℝ)/B))) : (∏ i ∈ I, L i) = ((B*(∏ i ∈ I, q i 0) : ℕ) : ℝ)/A := by
    classical
    have factors := tendsto_finsetProd I limits
    have exact_eq (n : ℕ) :
        (∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ))) *
          (∏ i ∈ I, (q i n : ℝ)/(rayScale (e i) n : ℝ)) = ((∏ i ∈ I, q i 0 : ℕ) : ℝ) := by
      rw [← Finset.prod_mul_distrib,Nat.cast_prod]
      exact Finset.prod_congr rfl (fun i hi => ray_euler_telescoping (q i) (e i)
        (positive i hi) (step i hi) n)
    have eq : ((A : ℝ)/B) * (∏ i ∈ I, L i) = ((∏ i ∈ I, q i 0 : ℕ) : ℝ) :=
      tendsto_nhds_unique_of_eventuallyEq (euler.mul factors) tendsto_const_nhds
        (Eventually.of_forall exact_eq)
    have ap : (A:ℝ) ≠ 0 := by exact_mod_cast hA.ne'
    have bp : (B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
    apply (eq_div_iff ap).mpr
    rw [Nat.cast_mul,← eq]
    field_simp
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Refine the normalized intervals for dyadic prime chains from @manolosake's
accepted Erdős 1052 proof `R2.H2.R2.H1.R1.H1.R2.H1.R1.H1` by retaining the next scale. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter Topology

theorem rayScale_succ :
    let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
    ∀ (e : ℕ → ℕ) (n : ℕ),
    rayScale e (n+1) = 2^(e n)*rayScale e n := by
  classical
  let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
  have reduced (e : ℕ → ℕ) (n : ℕ) : rayScale e (n+1) = 2^(e n)*rayScale e n := by
    simp [rayScale,Finset.sum_range_succ,pow_add,mul_comm]
  exact @reduced

theorem ray_normalized_limit :
    let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
    ∀ {q e : ℕ → ℕ} (_large : ∀ n, 3≤q n) (_he : ∀ n, 1≤e n)
        (_step : ∀ n, q (n+1)+1 = 2^(e n)*q n),
    ∃ L : ℝ, (q 0:ℝ)-1 ≤ L ∧ 0 < L ∧ Tendsto (fun n => (q n : ℝ)/rayScale e n) atTop (𝓝 L) ∧
          ∀ n : ℕ, 0 < (q n : ℝ)/rayScale e n-L ∧
            (q n : ℝ)/rayScale e n-L ≤ 2/(rayScale e (n+1) : ℝ) ∧
            (q n : ℝ)/rayScale e n ≤ q 0 := by
  classical
  let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
  have reduced {q e : ℕ → ℕ} (large : ∀ n, 3≤q n) (he : ∀ n, 1≤e n)
      (step : ∀ n, q (n+1)+1 = 2^(e n)*q n) : ∃ L : ℝ, (q 0:ℝ)-1 ≤ L ∧ 0 < L ∧ Tendsto (fun n => (q n : ℝ)/rayScale e n) atTop (𝓝 L) ∧
        ∀ n : ℕ, 0 < (q n : ℝ)/rayScale e n-L ∧
          (q n : ℝ)/rayScale e n-L ≤ 2/(rayScale e (n+1) : ℝ) ∧
          (q n : ℝ)/rayScale e n ≤ q 0 := by
    let D (n : ℕ) : ℝ := rayScale e n
    let U (n : ℕ) : ℝ := (q n : ℝ)/D n
    let A (n : ℕ) : ℝ := U n-1/D n
    have pos (n : ℕ) : 0 < D n := by dsimp [D,rayScale]; positivity
    have sc (n : ℕ) : D (n+1) = (2 : ℝ)^(e n)*D n := by
      dsimp only [D]; exact_mod_cast rayScale_succ e n
    have st (n : ℕ) : (q (n+1) : ℝ)+1 = (2 : ℝ)^(e n)*q n := by exact_mod_cast step n
    have drop (n : ℕ) : U n = U (n+1)+1/D (n+1) := by
      dsimp only [U]; rw [←add_div,st n,sc n]
      field_simp
    have doubled (n : ℕ) : 2/D (n+1) ≤ 1/D n := by
      have hf : (2 : ℝ) ≤ 2^(e n) := by
        exact_mod_cast (show 2≤2^(e n) by simpa using Nat.pow_le_pow_right (by decide : 0<2) (he n))
      apply (div_le_div_iff₀ (pos (n+1)) (pos n)).mpr
      simpa [sc] using mul_le_mul_of_nonneg_right hf (pos n).le
    have twice (n : ℕ) : 2/D n = 1/D n + 1/D n := by ring
    have decreasing : StrictAnti U := strictAnti_nat_of_succ_lt (fun n => by
      have h := one_div_pos.mpr (pos (n+1)); linarith only [drop n,h])
    have increasing : Monotone A := monotone_nat_of_le_succ (fun n => by
      have bound := doubled n; rw [twice] at bound
      dsimp only [A]; linarith only [drop n,bound])
    have nested (n k : ℕ) : A n ≤ U k := by
      have pointwise (i : ℕ) : A i ≤ U i := sub_le_self _ (one_div_nonneg.mpr (pos i).le)
      rcases le_total n k with h | h
      · exact (increasing h).trans (pointwise k)
      · exact (pointwise n).trans (decreasing.antitone h)
    let L : ℝ := ⨅ n,U n
    have bounded : BddBelow (Set.range U) := ⟨A 0,by rintro _ ⟨n,rfl⟩; exact nested 0 n⟩
    have bot (n : ℕ) : A n ≤ L := le_ciInf (nested n)
    have top (n : ℕ) : L ≤ U n := ciInf_le bounded n
    have hi0 : U 0 = (q 0 : ℝ) := by simp [U,D,rayScale]
    have lo0 : 0 < A 0 := by
      have h : (3 : ℝ) ≤ q 0 := by exact_mod_cast large 0
      simpa [A,hi0,D,rayScale] using (show 0 < (q 0 : ℝ)-1 by linarith)
    have initial : (q 0 : ℝ)-1 ≤ L := by simpa [A,hi0,D,rayScale] using bot 0
    refine ⟨L,initial,lo0.trans_le (bot 0),tendsto_atTop_ciInf decreasing.antitone bounded,fun n => ?_⟩
    change 0 < U n-L ∧ U n-L ≤ 2/D (n+1) ∧ U n ≤ q 0
    refine ⟨sub_pos.mpr ((top (n+1)).trans_lt (decreasing (Nat.lt_succ_self n))),?_,
      (decreasing.antitone (Nat.zero_le n)).trans_eq hi0⟩
    have cap := bot (n+1)
    dsimp only [A] at cap
    rw [twice]
    linarith only [cap,drop n]
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Uniform perturbation bounds for a finite product of real factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

theorem product_perturbation {α : Type*} (I : Finset α) (x y : α → ℝ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (bounds : ∀ i ∈ I, 0 ≤ y i ∧ y i ≤ x i ∧ x i ≤ C)
    (error : ∀ i ∈ I, x i - y i ≤ δ) :
    (∏ i ∈ I, x i) - (∏ i ∈ I, y i) ≤ (I.card : ℝ)*δ*(C+1)^I.card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a I ha ih =>
    have rest (i) (hi : i ∈ I) := bounds i (Finset.mem_insert_of_mem hi)
    have remainder := ih rest (fun i hi => error i (Finset.mem_insert_of_mem hi))
    have ya := bounds a (Finset.mem_insert_self _ _)
    have xa := error a (Finset.mem_insert_self _ _)
    have xpos (i) (hi : i ∈ I) : 0 ≤ x i := (rest i hi).1.trans (rest i hi).2.1
    have px : (∏ i ∈ I, x i) ≤ (C+1)^I.card := by
      simpa using Finset.prod_le_prod xpos (fun i hi => (rest i hi).2.2.trans (by linarith : C ≤ C+1))
    have power : 0 ≤ (C+1)^I.card := by positivity
    have ycap : y a ≤ C+1 := by linarith [ya.2.1,ya.2.2]
    have replaced := mul_le_mul_of_nonneg_left remainder ya.1
    have raised := mul_le_mul_of_nonneg_right ycap
      (show 0 ≤ (I.card : ℝ)*δ*(C+1)^I.card by positivity)
    have changed := mul_le_mul xa px (Finset.prod_nonneg xpos) hδ
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith [replaced.trans raised,changed,mul_nonneg (mul_nonneg hδ power) hC]

theorem strict_product_perturbation {α : Type*} (I : Finset α) (x y : α → ℝ)
    (nonempty : I.Nonempty) (pos : ∀ i ∈ I, 0 < y i) (strict : ∀ i ∈ I, y i < x i) :
    (∏ i ∈ I, y i) < ∏ i ∈ I, x i :=
  Finset.prod_lt_prod_of_nonempty pos strict nonempty

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- If several decreasing rational approximants have a rational limiting
product, their next error scales cannot all exceed the product of the current
denominators by an arbitrarily large factor. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem simultaneous_ray_spacing {ι : Type*} (I : Finset ι) (nonempty : I.Nonempty)
    (p d nextScale : ι → ℕ) (L : ι → ℝ) (A B C : ℕ) (denom : 0 < B)
    (current_pos : ∀ i ∈ I, 0 < d i) (next_pos : ∀ i ∈ I, 0 < nextScale i)
    (pos : ∀ i ∈ I, 0 < L i)
    (strict : ∀ i ∈ I, L i < (p i : ℝ)/d i)
    (cap : ∀ i ∈ I, (p i : ℝ)/d i ≤ C)
    (error : ∀ i ∈ I, (p i : ℝ)/d i-L i ≤ 2/(nextScale i : ℝ))
    (rational : (∏ i ∈ I, L i) = (A : ℝ)/B) :
    ∃ i ∈ I, nextScale i ≤ 2*B*I.card*(C+1)^I.card*(∏ j ∈ I,d j) := by
  classical
  obtain ⟨i,hi,small⟩ := I.exists_min_image nextScale nonempty
  let V := ∏ j ∈ I,d j
  let N := ∏ j ∈ I,p j
  let x (j : ι) : ℝ := (p j : ℝ)/d j
  have vpos : 0 < V := Finset.prod_pos current_pos
  have vr : (0:ℝ) < V := by exact_mod_cast vpos
  have br : (0:ℝ) < B := by exact_mod_cast denom
  have nr : (0:ℝ) < nextScale i := by exact_mod_cast next_pos i hi
  have product : (∏ j ∈ I,x j) = (N:ℝ)/V := by simp [x,N,V,prod_div_distrib]
  have cross_lt := strict_product_perturbation I x L nonempty pos strict
  rw [product,rational] at cross_lt
  have cross : A*V < N*B := by exact_mod_cast (div_lt_div_iff₀ br vr).mp cross_lt
  have unit : (A:ℝ)*V+1 ≤ (N:ℝ)*B := by exact_mod_cast Nat.succ_le_of_lt cross
  have formula : (N:ℝ)/V-(A:ℝ)/B = ((N:ℝ)*B-A*V)/(V*B) := by
    field_simp
  have lower : 1/((V:ℝ)*B) ≤ (N:ℝ)/V-(A:ℝ)/B := by
    rw [formula]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have upper := product_perturbation I x L (C:ℝ) (2/(nextScale i:ℝ))
    (by positivity) (by positivity)
    (fun j hj => ⟨(pos j hj).le,(strict j hj).le,cap j hj⟩) (fun j hj =>
      (error j hj).trans (div_le_div_of_nonneg_left (by norm_num) nr (by exact_mod_cast small j hj)))
  rw [product,rational] at upper
  have joint := lower.trans upper
  field_simp at joint
  refine ⟨i,hi,?_⟩
  change nextScale i ≤ 2*B*I.card*(C+1)^I.card*V
  exact_mod_cast (show (nextScale i:ℝ) ≤ 2*(B:ℝ)*I.card*((C:ℝ)+1)^I.card*(V:ℝ) by
    nlinarith only [joint])

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- A finite family of binary rays with rational Euler product cannot jump
simultaneously past the product of its current vertices. Each ray may be cut at
a different height. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter
open scoped Topology

theorem binary_ray_jumps :
    let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
    ∀ {ι : Type*} (I : Finset ι) (_hne : I.Nonempty)
        (q e : ι → ℕ → ℕ) (A B : ℕ) (_hA : 0 < A) (_hB : 0 < B)
        (_large : ∀ i ∈ I, ∀ n, 3 ≤ q i n) (_exps : ∀ i ∈ I, ∀ n, 1 ≤ e i n)
        (_step : ∀ i ∈ I, ∀ n, q i (n+1)+1 = 2^(e i n)*q i n)
        (_euler : Tendsto (fun n => ∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ)))
          atTop (𝓝 ((A:ℝ)/B))) (cut : ι → ℕ),
    let C := I.sup (fun i => q i 0);
        let K := 2*A*I.card*(C+1)^I.card;
        ∃ i ∈ I, rayScale (e i) (cut i+1) ≤ K*(∏j∈I,rayScale (e j) (cut j)) ∧
          q i (cut i+1) ≤ C*K*(∏j∈I,q j (cut j)) := by
  classical
  let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
  have reduced {ι : Type _} (I : Finset ι) (hne : I.Nonempty)
      (q e : ι → ℕ → ℕ) (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
      (large : ∀ i ∈ I, ∀ n, 3 ≤ q i n) (exps : ∀ i ∈ I, ∀ n, 1 ≤ e i n)
      (step : ∀ i ∈ I, ∀ n, q i (n+1)+1 = 2^(e i n)*q i n)
      (euler : Tendsto (fun n => ∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ)))
        atTop (𝓝 ((A:ℝ)/B))) (cut : ι → ℕ) : let C := I.sup (fun i => q i 0);
      let K := 2*A*I.card*(C+1)^I.card;
      ∃ i ∈ I, rayScale (e i) (cut i+1) ≤ K*(∏j∈I,rayScale (e j) (cut j)) ∧
        q i (cut i+1) ≤ C*K*(∏j∈I,q j (cut j)) := by
    classical
    let C := I.sup (fun i => q i 0)
    let K := 2*A*I.card*(C+1)^I.card
    let L (i : ι) : ℝ := if hi : i∈I then
      (ray_normalized_limit (large i hi) (exps i hi) (step i hi)).choose else 0
    have spec (i : ι) (hi : i∈I) :
        (q i 0:ℝ)-1 ≤ L i ∧ 0 < L i ∧
        Tendsto (fun n => (q i n:ℝ)/rayScale (e i) n) atTop (𝓝 (L i)) ∧
        ∀ n, 0 < (q i n:ℝ)/rayScale (e i) n-L i ∧
          (q i n:ℝ)/rayScale (e i) n-L i ≤ 2/(rayScale (e i) (n+1):ℝ) ∧
          (q i n:ℝ)/rayScale (e i) n ≤ q i 0 := by
      simpa only [L,dif_pos hi] using
        (ray_normalized_limit (large i hi) (exps i hi) (step i hi)).choose_spec
    have limit_prod := ray_euler_limit I q e L A B hA hB (fun i hi n => by have := large i hi n; omega)
      step (fun i hi => (spec i hi).2.2.1) euler
    have scalePos (i : ι) (n : ℕ) : 0 < rayScale (e i) n := by unfold rayScale; positivity
    have caps (i : ι) (hi : i∈I) (n : ℕ) : (q i n:ℝ)/rayScale (e i) n ≤ C :=
      ((spec i hi).2.2.2 n).2.2.trans (by exact_mod_cast (Finset.le_sup (f:=fun j => q j 0) hi))
    have scale_le (i : ι) (hi : i∈I) (n : ℕ) : rayScale (e i) n ≤ q i n := by
      have low := (spec i hi).1
      have err := ((spec i hi).2.2.2 n).1
      have initial : (3:ℝ) ≤ q i 0 := by exact_mod_cast large i hi 0
      have bound : (1:ℝ) ≤ (q i n:ℝ)/rayScale (e i) n := by linarith
      have sPos : (0:ℝ) < rayScale (e i) n := by exact_mod_cast scalePos i n
      simpa only [one_mul,Nat.cast_le] using (le_div_iff₀ sPos).mp bound
    obtain ⟨i,hi,jump⟩ := simultaneous_ray_spacing I hne (fun i => q i (cut i))
      (fun i => rayScale (e i) (cut i)) (fun i => rayScale (e i) (cut i+1)) L
      (B*∏j∈I,q j 0) A C hA (fun j _ => scalePos j _) (fun j _ => scalePos j _)
      (fun j hj => (spec j hj).2.1)
      (fun j hj => by have := ((spec j hj).2.2.2 (cut j)).1; linarith)
      (fun j hj => caps j hj _) (fun j hj => ((spec j hj).2.2.2 (cut j)).2.1) limit_prod
    have head : q i (cut i+1) ≤ C*rayScale (e i) (cut i+1) := by
      have pos : (0:ℝ) < rayScale (e i) (cut i+1) := by exact_mod_cast scalePos i (cut i+1)
      exact_mod_cast (div_le_iff₀ pos).mp (caps i hi (cut i+1))
    refine ⟨i,hi,jump,?_⟩
    calc
      q i (cut i+1) ≤ C * rayScale (e i) (cut i+1) := head
      _ ≤ C * (K*(∏j∈I,rayScale (e j) (cut j))) := Nat.mul_le_mul_left C jump
      _ ≤ C * (K*(∏j∈I,q j (cut j))) :=
        Nat.mul_le_mul_left C (Nat.mul_le_mul_left K (Finset.prod_le_prod' (fun j hj => scale_le j hj _)))
      _ = _ := (Nat.mul_assoc ..).symm
  exact @reduced

/-- At every choice of cuts, one dyadic multiplier is bounded using only the
other rays' current scales. In particular it is impossible for every ray to
exceed the displayed bound at the same choice of cuts. -/
theorem binary_multiplier_spacing :
    let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
    ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι) (_hne : I.Nonempty)
        (q e : ι → ℕ → ℕ) (A B : ℕ) (_hA : 0 < A) (_hB : 0 < B)
        (_large : ∀ i ∈ I, ∀ n, 3 ≤ q i n) (_exps : ∀ i ∈ I, ∀ n, 1 ≤ e i n)
        (_step : ∀ i ∈ I, ∀ n, q i (n+1)+1 = 2^(e i n)*q i n)
        (_euler : Tendsto (fun n => ∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ)))
          atTop (𝓝 ((A:ℝ)/B))) (cut : ι → ℕ),
    let C := I.sup (fun i => q i 0);
        let K := 2*A*I.card*(C+1)^I.card;
        ∃ i ∈ I, 2^(e i (cut i)) ≤ K*(∏j∈I.erase i,rayScale (e j) (cut j)) := by
  classical
  let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
  have reduced {ι : Type _} [DecidableEq ι] (I : Finset ι) (hne : I.Nonempty)
      (q e : ι → ℕ → ℕ) (A B : ℕ) (hA : 0 < A) (hB : 0 < B)
      (large : ∀ i ∈ I, ∀ n, 3 ≤ q i n) (exps : ∀ i ∈ I, ∀ n, 1 ≤ e i n)
      (step : ∀ i ∈ I, ∀ n, q i (n+1)+1 = 2^(e i n)*q i n)
      (euler : Tendsto (fun n => ∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ)))
        atTop (𝓝 ((A:ℝ)/B))) (cut : ι → ℕ) : let C := I.sup (fun i => q i 0);
      let K := 2*A*I.card*(C+1)^I.card;
      ∃ i ∈ I, 2^(e i (cut i)) ≤ K*(∏j∈I.erase i,rayScale (e j) (cut j)) := by
    obtain ⟨i,hi,scale,_⟩ := binary_ray_jumps I hne q e A B hA hB large exps step euler cut
    refine ⟨i,hi,?_⟩
    rw [rayScale_succ,← Finset.prod_erase_mul I (fun j => rayScale (e j) (cut j)) hi,
      ← Nat.mul_assoc] at scale
    apply Nat.le_of_mul_le_mul_right scale
    change 0 < 2^(∑ j ∈ range (cut i), e i j)
    positivity
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Exact rational weights of finite collections of Euler factors. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem finite_euler_weight_values {ι : Type*} (F : Finset ι) (v : ι → ℕ)
    (pos : ∀ p ∈ F, 0 < v p) :
    0 < (∏ p ∈ F, (v p + 1)) ∧ 0 < (∏ p ∈ F, v p) ∧
    (∏ p ∈ F, (1 + 1 / (v p : ℝ))) =
      ((∏ p ∈ F, (v p + 1) : ℕ) : ℝ) / ((∏ p ∈ F, v p : ℕ) : ℝ) := by
  refine ⟨prod_pos (fun p _ => Nat.succ_pos (v p)), prod_pos pos, ?_⟩
  push_cast
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  have nz : (v p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos p hp).ne'
  field_simp

theorem finite_euler_weight (F : Finset ℕ) (pos : ∀ p ∈ F, 0 < p) :
    0 < (∏ p ∈ F, (p + 1)) ∧ 0 < (∏ p ∈ F, p) ∧
    (∏ p ∈ F, (1 + 1 / (p : ℝ))) =
      ((∏ p ∈ F, (p + 1) : ℕ) : ℝ) / ((∏ p ∈ F, p : ℕ) : ℝ) :=
  finite_euler_weight_values F id pos

theorem finite_euler_weight_pow (F : Finset ℕ) (e : ℕ → ℕ) (pos : ∀ p ∈ F, 0 < p) :
    0 < (∏ p ∈ F, (p ^ e p + 1)) ∧ 0 < (∏ p ∈ F, p ^ e p) ∧
    (∏ p ∈ F, (1 + 1 / (p : ℝ) ^ e p)) =
      ((∏ p ∈ F, (p ^ e p + 1) : ℕ) : ℝ) / ((∏ p ∈ F, p ^ e p : ℕ) : ℝ) := by
  simpa only [Nat.cast_pow] using
    finite_euler_weight_values F (fun p => p ^ e p) (fun p hp => pow_pos (pos p hp) _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Exhausting finitely many disjoint rays in synchrony preserves an unordered Euler product. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Filter Finset
open scoped Topology Classical

theorem forest_euler_of_finite_part {ι : Type*} (I : Finset ι) (F : Finset ℕ)
    (q : ι → ℕ → ℕ) (g : ℕ → ℝ) (A B C D : ℕ)
    (hA : 0<A) (hB : 0<B) (hC : 0<C) (hD : 0<D)
    (total : HasProd g ((A : ℝ)/B))
    (finite_part : (∏ p ∈ F, g p) = (C : ℝ)/D)
    (off : ∀ p, p ∉ F → (∀ i ∈ I, ∀ j : ℕ, q i (j+1) ≠ p) → g p = 1)
    (onray : ∀ i ∈ I, ∀ j : ℕ, g (q i (j+1)) = 1+1/(q i (j+1) : ℝ))
    (outside : ∀ i ∈ I, ∀ j : ℕ, q i (j+1) ∉ F)
    (unique : ∀ i ∈ I, ∀ k ∈ I, ∀ j t : ℕ, q i (j+1) = q k (t+1) → i=k ∧ j=t) :
    0 < A*D ∧ 0 < B*C ∧
      Tendsto (fun n => ∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ)))
        atTop (𝓝 (((A*D : ℕ) : ℝ)/((B*C : ℕ) : ℝ))) := by
  classical
  let vertex (x : ι × ℕ) := q x.1 (x.2+1)
  let layer (n : ℕ) := (I ×ˢ range n).image vertex
  let extra (n : ℕ) := (range n).filter (fun p => p ∉ F ∧ ∀ i ∈ I, ∀ j : ℕ, q i (j+1) ≠ p)
  let K (n : ℕ) := (F ∪ layer n) ∪ extra n
  have in_layer (p n : ℕ) :
      p ∈ layer n ↔ ∃ i ∈ I, ∃ j < n, q i (j+1) = p := by
    constructor
    · intro h
      obtain ⟨⟨i,j⟩,hij,eq⟩ := mem_image.mp h
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      exact ⟨i,hi,j,mem_range.mp hj,eq⟩
    · rintro ⟨i,hi,j,hj,eq⟩
      exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,mem_range.mpr hj⟩,eq⟩
  have mono : Monotone K := by
    intro m n hm p hp
    rcases mem_union.mp hp with inner | rest
    · apply mem_union_left
      rcases mem_union.mp inner with fin | ray
      · exact mem_union_left _ fin
      · obtain ⟨i,hi,j,hj,eq⟩ := (in_layer p m).mp ray
        exact mem_union_right _ ((in_layer p n).mpr ⟨i,hi,j,hj.trans_le hm,eq⟩)
    · obtain ⟨within,remain⟩ := mem_filter.mp rest
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp within).trans_le hm),remain⟩)
  have covers (p : ℕ) : ∃ n, p ∈ K n := by
    by_cases fin : p ∈ F
    · exact ⟨0,mem_union_left _ (mem_union_left _ fin)⟩
    by_cases ray : ∃ i ∈ I, ∃ j : ℕ, q i (j+1)=p
    · obtain ⟨i,hi,j,eq⟩ := ray
      exact ⟨j+1,mem_union_left _ (mem_union_right _ ((in_layer _ _).mpr ⟨i,hi,j,by omega,eq⟩))⟩
    · refine ⟨p+1,mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),fin,?_⟩)⟩
      exact fun i hi j eq => ray ⟨i,hi,j,eq⟩
  have tend : Tendsto (fun n => ∏ p ∈ K n, g p) atTop (𝓝 ((A:ℝ)/B)) :=
    total.comp (mono.tendsto_atTop_finset covers)
  have identity (n : ℕ) : (∏ p ∈ K n, g p) =
      ((C:ℝ)/D) * (∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ))) := by
    have hdis : Disjoint (F ∪ layer n) (extra n) := by
      apply disjoint_left.mpr
      intro p hin he
      obtain ⟨_,nf,nr⟩ := mem_filter.mp he
      rcases mem_union.mp hin with fin | ray
      · exact nf fin
      · obtain ⟨i,hi,j,_,eq⟩ := (in_layer _ _).mp ray
        exact nr i hi j eq
    have hfr : Disjoint F (layer n) := by
      apply disjoint_left.mpr
      intro p hp hr
      obtain ⟨i,hi,j,_,rfl⟩ := (in_layer _ _).mp hr
      exact outside i hi j hp
    have trivial : (∏ p ∈ extra n, g p) = 1 := Finset.prod_eq_one (fun p hp =>
      off p (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2)
    have inject : Set.InjOn vertex ↑(I ×ˢ range n) := by
      rintro ⟨i,j⟩ hi ⟨k,t⟩ hk eq
      obtain ⟨rfl,rfl⟩ := unique i (mem_product.mp hi).1 k (mem_product.mp hk).1 j t eq
      rfl
    rw [show K n = (F ∪ layer n) ∪ extra n from rfl,prod_union hdis,trivial,mul_one,
      prod_union hfr,finite_part]
    congr 1
    rw [show layer n = (I ×ˢ range n).image vertex from rfl,Finset.prod_image inject,
      Finset.prod_product]
    exact Finset.prod_congr rfl fun i hi => Finset.prod_congr rfl fun j _ => onray i hi j
  refine ⟨Nat.mul_pos hA hD,Nat.mul_pos hB hC,?_⟩
  have nzC : (C:ℝ) ≠ 0 := by exact_mod_cast hC.ne'
  have nzD : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have rat : ((A:ℝ)/B)/((C:ℝ)/D) = ((A*D : ℕ) : ℝ)/((B*C : ℕ) : ℝ) := by
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [← rat]
  apply (tend.div_const ((C:ℝ)/D)).congr'
  apply Eventually.of_forall
  intro n
  change (∏ p ∈ K n, g p) / ((C:ℝ)/D) = _
  rw [identity n,mul_div_cancel_left₀ _ (div_ne_zero nzC nzD)]

theorem forest_euler {ι : Type*} (I : Finset ι) (F : Finset ℕ) (P : Set ℕ)
    (q : ι → ℕ → ℕ) (A B : ℕ) (hA : 0<A) (hB : 0<B)
    (total : HasProd (fun p : ℕ => if p ∈ P then (1+1/(p:ℝ)) else 1) ((A:ℝ)/B))
    (finite_pos : ∀ p ∈ F, 0 < p)
    (cover : ∀ p, p ∈ P ↔ p ∈ F ∨ ∃ i ∈ I, ∃ j : ℕ, q i (j+1)=p)
    (outside : ∀ i ∈ I, ∀ j : ℕ, q i (j+1) ∉ F)
    (unique : ∀ i ∈ I, ∀ k ∈ I, ∀ j t : ℕ, q i (j+1)=q k (t+1) → i=k ∧ j=t) :
    ∃ A' B' : ℕ, 0<A' ∧ 0<B' ∧
      Tendsto (fun n => ∏ i ∈ I, ∏ j ∈ range n, (1+1/(q i (j+1) : ℝ))) atTop (𝓝 ((A':ℝ)/B')) := by
  classical
  obtain ⟨num,den,weight⟩ := finite_euler_weight F finite_pos
  let g (p : ℕ) := if p ∈ P then (1+1/(p:ℝ)) else 1
  have fin : (∏ p ∈ F,g p) = ((∏ p ∈ F,(p+1) : ℕ):ℝ)/((∏ p ∈ F,p : ℕ):ℝ) := by
    rw [← weight]
    exact Finset.prod_congr rfl (fun p hp => if_pos ((cover p).mpr (.inl hp)))
  have off (p : ℕ) (nf : p ∉ F) (nr : ∀ i ∈ I, ∀ j : ℕ, q i (j+1) ≠ p) : g p=1 := by
    apply if_neg
    intro hp
    rcases (cover p).mp hp with fin | ⟨i,hi,j,hj⟩
    · exact nf fin
    · exact nr i hi j hj
  have onray (i) (hi : i ∈ I) (j : ℕ) : g (q i (j+1)) = 1+1/(q i (j+1) : ℝ) :=
    if_pos ((cover _).mpr (.inr ⟨i,hi,j,rfl⟩))
  exact ⟨_,_,forest_euler_of_finite_part I F q g A B _ _ hA hB num den total fin off onray outside unique⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- The multiple-ray decomposition of @manolosake's fixed-core theorem obeys a
simultaneous bound on dyadic multipliers whenever the forest Euler product is rational. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter Erdos1052.ForcedCore
open scoped Topology Classical

theorem forced_forest_jumps :
    let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
    let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
      {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
    let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
      ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
        L = (D : Set ℕ) ∪ chainFamily R Q ∧
        (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
        (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
    ∀ (P : Set ℕ) (A B : ℕ) (_large : ∀ p ∈ P, 3 ≤ p)
        (_total : HasProd (fun p : ℕ => if p ∈ P then (1+1/(p:ℝ)) else 1) ((A:ℝ)/B))
        (_shape : HasMultipleBinaryTails P),
    ∃ (I D : Finset ℕ) (q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
          P = (D : Set ℕ) ∪ chainFamily I q ∧
          (∀ i ∈ I, ∀ n, q i n ∉ D) ∧
          (∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (Set.range (q i)) (Set.range (q k))) ∧
          (∀ i ∈ I, ∀ n, 0 < e i n ∧ q i (n+1)+1 = 2^(e i n)*q i n) ∧
          (∃ K : ℕ, ∀ cut : ℕ → ℕ, ∃ i ∈ I,
            2^(e i (cut i)) ≤ K*(∏ j ∈ I.erase i, rayScale (e j) (cut j))) ∧
          (∃ K : ℕ, ∀ cut : ℕ → ℕ, ∃ i ∈ I,
            q i (cut i+1) ≤ K*(∏ j ∈ I, q j (cut j))) := by
  classical
  let rayScale (e : ℕ → ℕ) (n : ℕ) : ℕ := 2^(∑ j ∈ Finset.range n, e j)
  let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
    {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
  let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
    ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
      L = (D : Set ℕ) ∪ chainFamily R Q ∧
      (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
      (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
  have reduced (P : Set ℕ) (A B : ℕ) (large : ∀ p ∈ P, 3 ≤ p)
      (total : HasProd (fun p : ℕ => if p ∈ P then (1+1/(p:ℝ)) else 1) ((A:ℝ)/B))
      (shape : HasMultipleBinaryTails P) : ∃ (I D : Finset ℕ) (q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        P = (D : Set ℕ) ∪ chainFamily I q ∧
        (∀ i ∈ I, ∀ n, q i n ∉ D) ∧
        (∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (Set.range (q i)) (Set.range (q k))) ∧
        (∀ i ∈ I, ∀ n, 0 < e i n ∧ q i (n+1)+1 = 2^(e i n)*q i n) ∧
        (∃ K : ℕ, ∀ cut : ℕ → ℕ, ∃ i ∈ I,
          2^(e i (cut i)) ≤ K*(∏ j ∈ I.erase i, rayScale (e j) (cut j))) ∧
        (∃ K : ℕ, ∀ cut : ℕ → ℕ, ∃ i ∈ I,
          q i (cut i+1) ≤ K*(∏ j ∈ I, q j (cut j))) := by
    classical
    obtain ⟨I,D,q,e,two,decomp,outside,dis,step⟩ := shape
    have into (i) (hi : i ∈ I) (n : ℕ) : q i n ∈ P := by
      rw [decomp]
      exact Or.inr ⟨i,hi,n,rfl⟩
    have big (i) (hi : i ∈ I) (n : ℕ) := large _ (into i hi n)
    have inc (i) (hi : i ∈ I) : StrictMono (q i) := by
      apply strictMono_nat_of_lt_succ
      intro n
      have eq := (step i hi n).2
      have hpow : 2 ≤ 2^(e i n) := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (step i hi n).1)
      have := Nat.mul_le_mul_right (q i n) hpow
      have := big i hi n
      omega
    have owner {i k s t : ℕ} (hi : i ∈ I) (hk : k ∈ I) (eq : q i s = q k t) : i=k := by
      by_contra ne
      exact Set.disjoint_left.mp (dis i hi k hk ne) ⟨s,rfl⟩ ⟨t,eq.symm⟩
    let F := D ∪ I.image (fun i => q i 0)
    have fsub {p : ℕ} (hp : p ∈ F) : p ∈ P := by
      rcases mem_union.mp hp with hd | hq
      · rw [decomp]
        exact Or.inl hd
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
        exact into i hi 0
    have cover (p : ℕ) : p ∈ P ↔ p ∈ F ∨ ∃ i ∈ I, ∃ j : ℕ, q i (j+1)=p := by
      constructor
      · intro hp
        rw [decomp] at hp
        rcases hp with hd | ⟨i,hi,n,rfl⟩
        · exact Or.inl (mem_union_left _ hd)
        · cases n with
          | zero => exact Or.inl (mem_union_right _ (mem_image_of_mem _ hi))
          | succ m => exact Or.inr ⟨i,hi,m,rfl⟩
      · rintro (hf | ⟨i,hi,n,rfl⟩)
        · exact fsub hf
        · exact into i hi _
    have out (i) (hi : i ∈ I) (j : ℕ) : q i (j+1) ∉ F := by
      intro hm
      rcases mem_union.mp hm with hd | hr
      · exact outside i hi _ hd
      · obtain ⟨k,hk,eq⟩ := mem_image.mp hr
        obtain rfl := owner hk hi eq
        have := (inc k hk).injective eq
        omega
    have unique (i) (hi : i ∈ I) (k) (hk : k ∈ I) (j t : ℕ)
        (eq : q i (j+1)=q k (t+1)) : i=k ∧ j=t := by
      obtain rfl := owner hi hk eq
      exact ⟨rfl, Nat.succ.inj ((inc i hi).injective eq)⟩
    have atLeast : 1 ≤ (A:ℝ)/B := by
      have ge (p : ℕ) : 1 ≤ (if p ∈ P then (1+1/(p:ℝ)) else 1) := by
        split
        · exact le_add_of_nonneg_right (by positivity)
        · exact le_rfl
      apply ge_of_tendsto total.tendsto_prod_nat
      refine Eventually.of_forall (fun n => ?_)
      simpa using Finset.prod_le_prod (s := Finset.range n) (f := fun _ : ℕ => (1 : ℝ))
        (fun _ _ => zero_le_one) (fun p _ => ge p)
    have hA : 0 < A := Nat.pos_of_ne_zero fun h => by norm_num [h] at atLeast
    have hB : 0 < B := Nat.pos_of_ne_zero fun h => by norm_num [h] at atLeast
    obtain ⟨u,v,hu,hv,euler⟩ := forest_euler I F P q A B hA hB total
      (fun p hp => by have := large p (fsub hp); omega) cover out unique
    let C := I.sup (fun i => q i 0)
    let K := 2*u*I.card*(C+1)^I.card
    have hI : I.Nonempty := card_pos.mp (by omega)
    refine ⟨I,D,q,e,two,decomp,outside,dis,step,⟨K,?_⟩,⟨C*K,?_⟩⟩
    · intro cut
      exact binary_multiplier_spacing I hI q e u v hu hv big
        (fun i hi n => (step i hi n).1) (fun i hi n => (step i hi n).2) euler cut
    · intro cut
      obtain ⟨i,hi,_,bound⟩ := binary_ray_jumps I hI q e u v hu hv big
        (fun i hi n => (step i hi n).1) (fun i hi n => (step i hi n).2) euler cut
      exact ⟨i,hi,bound⟩
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Disjoint prime rays and their common jump restriction for a rational Euler
limit. The simple-profile specialization uses its positive rational target. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset
open Erdos1052.ForcedCore

theorem ray_model :
    let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
      {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
    let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
      ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
        L = (D : Set ℕ) ∪ chainFamily R Q ∧
        (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
        (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
    ∀ (L : Set ℕ) [DecidablePred (· ∈ L)] (A B : ℕ) (_hA : 0 < A) (_hB : 0 < B)
        (_pr : ∀ p ∈ L, p.Prime ∧ 3 ≤ p)
        (_total : HasProd (fun p : ℕ => if p ∈ L then 1+1/(p:ℝ) else 1) ((A:ℝ)/B))
        (_shape : HasMultipleBinaryTails L),
    ∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
          L = (D : Set ℕ) ∪ {p | ∃ i ∈ I, p ∈ Set.range (Q i)} ∧
          (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
          (∀ i ∈ I, StrictMono (Q i) ∧ ∀ n, (Q i n).Prime ∧ 0 < e i n ∧
            Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
          ∃ C : ℕ, ∀ cut : ℕ → ℕ, ∃ i ∈ I, Q i (cut i+1) ≤ C*(∏j∈I,Q j (cut j)) := by
  classical
  let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
    {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
  let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
    ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
      L = (D : Set ℕ) ∪ chainFamily R Q ∧
      (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
      (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
  have reduced (L : Set ℕ) [DecidablePred (· ∈ L)] (A B : ℕ) (_hA : 0 < A) (_hB : 0 < B)
      (pr : ∀ p ∈ L, p.Prime ∧ 3 ≤ p)
      (total : HasProd (fun p : ℕ => if p ∈ L then 1+1/(p:ℝ) else 1) ((A:ℝ)/B))
      (shape : HasMultipleBinaryTails L) : ∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {p | ∃ i ∈ I, p ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, StrictMono (Q i) ∧ ∀ n, (Q i n).Prime ∧ 0 < e i n ∧
          Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
        ∃ C : ℕ, ∀ cut : ℕ → ℕ, ∃ i ∈ I, Q i (cut i+1) ≤ C*(∏j∈I,Q j (cut j)) := by
    classical
    obtain ⟨I,D,Q,e,two,cover,outside,disjoint,steps,_,jumps⟩ :=
      forced_forest_jumps L A B (fun p hp => (pr p hp).2) (by
        convert total using 1
        funext p
        by_cases hp : p ∈ L <;> simp [hp]) shape
    refine ⟨I,D,Q,e,two,cover,outside,disjoint,?_,jumps⟩
    intro i hi
    have member (n : ℕ) : Q i n ∈ L := cover ▸ Or.inr ⟨i,hi,n,rfl⟩
    refine ⟨strictMono_nat_of_lt_succ (fun n => ?_),fun n => ⟨(pr _ (member n)).1,steps i hi n⟩⟩
    have exp : 2 ≤ 2^(e i n) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (steps i hi n).1
    have twice := Nat.mul_le_mul_right (Q i n) exp
    have step := (steps i hi n).2
    have pos := (pr _ (member n)).2
    omega
  exact @reduced

theorem profile_ray_model :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
    let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
    let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
    let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
      {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
    let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
      ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
        L = (D : Set ℕ) ∪ chainFamily R Q ∧
        (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
        (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
        (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
    ∀ (T : Finset ℕ) (E : ℕ → Option ℕ)
        (_prod : HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ))
        (_shape : HasMultipleBinaryTails (profileSimples E)),
    ∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
          profileSimples E = (D : Set ℕ) ∪ {p | ∃ i ∈ I, p ∈ Set.range (Q i)} ∧
          (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
          (∀ i ∈ I, StrictMono (Q i) ∧ ∀ n, (Q i n).Prime ∧ 0 < e i n ∧
            Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
          ∃ C : ℕ, ∀ cut : ℕ → ℕ, ∃ i ∈ I, Q i (cut i+1) ≤ C*(∏j∈I,Q j (cut j)) := by
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  let activeRepeated (T : Finset ℕ) (E : ℕ → Option ℕ) : Finset ℕ := T.filter (fun p => 2≤(E p).getD 0)
  let simpleFactor (E : ℕ → Option ℕ) (p : ℕ) : ℝ := if p.Prime ∧ p≠2 ∧ E p=some 1 then 1+1/(p:ℝ) else 1
  let simpleProfileTarget (T : Finset ℕ) (E : ℕ → Option ℕ) : ℚ := 2 / ∏ p∈activeRepeated T E, (1+1/(p:ℚ)^(E p).getD 0)
  let chainFamily (R : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Set ℕ :=
    {p | ∃ r ∈ R, p ∈ Set.range (Q r)}
  let HasMultipleBinaryTails (L : Set ℕ) : Prop :=
    ∃ (R D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ R.card ∧
      L = (D : Set ℕ) ∪ chainFamily R Q ∧
      (∀ r ∈ R, ∀ n, Q r n ∉ D) ∧
      (∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint (Set.range (Q r)) (Set.range (Q s))) ∧
      (∀ r ∈ R, ∀ n : ℕ, 0 < e r n ∧ Q r (n+1)+1 = 2^(e r n)*Q r n)
  have reduced (T : Finset ℕ) (E : ℕ → Option ℕ)
      (prod : HasProd (simpleFactor E) (simpleProfileTarget T E : ℝ))
      (shape : HasMultipleBinaryTails (profileSimples E)) : ∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        profileSimples E = (D : Set ℕ) ∪ {p | ∃ i ∈ I, p ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, StrictMono (Q i) ∧ ∀ n, (Q i n).Prime ∧ 0 < e i n ∧
          Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
        ∃ C : ℕ, ∀ cut : ℕ → ℕ, ∃ i ∈ I, Q i (cut i+1) ≤ C*(∏j∈I,Q j (cut j)) := by
    let t := simpleProfileTarget T E
    have positive : 0 < t := by
      dsimp [t,simpleProfileTarget]
      apply div_pos (by norm_num)
      exact Finset.prod_pos fun p hp => by positivity
    have intpos := Rat.num_pos.mpr positive
    have hn : 0 < t.num.natAbs := Int.natAbs_pos.mpr (ne_of_gt intpos)
    have target : ((t.num.natAbs : ℕ):ℝ)/(t.den:ℝ) = (t:ℝ) := by
      rw [Rat.cast_def]
      congr 1
      rw [Nat.cast_natAbs,abs_of_nonneg intpos.le]
    apply ray_model (profileSimples E) t.num.natAbs t.den hn t.den_pos _ _ shape
    · intro p hp
      have prime := hp.1
      have ne := hp.2.1
      exact ⟨prime,by have := prime.two_le; omega⟩
    · rw [target]
      exact prod
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset

theorem moving_arithmetic {U S : Finset ℕ} {n : ℕ} (data : (fun (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) =>
      U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
          (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
          (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
          (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
          (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
          (4 ∣ padicValNat 2 n) ∧
          (3 ∣ n) ∧
          (5 ∣ n) ∧
          (7 ∣ n) ∧
          (19 ∣ n) ∧
          (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
          (16 ∣ padicValNat 2 n) ∧
          (padicValNat 2 n % 64 ≠ 32) ∧
          (31 ∣ n) ∧
          (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
          (223 ∣ n) ∧
          (607 ∣ n) ∧
          (48 ≤ padicValNat 2 n) ∧
          (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
          (2 ≤ S.card) ∧
          (padicValNat 2 n % 128 = 64) ∧
          (¬ 274177 ^ 2 ∣ n) ∧
          (137089 ^ 2 ∣ n) ∧
          (n.factorization 137089 % 4 ≠ 2) ∧
          (n.factorization 137089 % 8 ≠ 4) ∧
          (n.factorization 137089 % 32 ≠ 16) ∧
          (n.factorization 137089 % 256 ≠ 128))) U n S) :
    let a := padicValNat 2 n
    let t := n.factorization 137089
    let g (N : Finset ℕ) := ∏p∈N,((p:ℚ)+1)/((p:ℚ)-2-N.card)
    let ok (N : Finset ℕ) := ∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p
    a%128=64 ∧ 137089^2∣n ∧ ¬274177^2∣n ∧ t%4≠2 ∧ t%8≠4 ∧ t%32≠16 ∧ t%256≠128 ∧
    (∀p : ℕ,p.Prime → p<2100 → (p∣n ↔ p∈({2,3,5,7,19,31,223,607}:Finset ℕ))) ∧
    ok S ∧ g S≤2101/2097 ∧ (∀N,S⊆N → ok N → g N≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) ∧
    5001/5000 < ∏p∈S,(1+5/(p:ℚ)) ∧ 2≤S.card ∧ ¬Squarefree (n/2^a) := by
  classical
  have two := (moving_physical data).2.1
  obtain ⟨_,_,ns,spec,size,upper,_,h3,h5,h7,h19,ext,_,_,h31,low,h223,h607,_,thick,rank,
    residue,old,rep,m4,m8,m32,m256⟩ := data
  refine ⟨residue,rep,old,m4,m8,m32,m256,?_,?_,upper,ext,thick,rank,ns⟩
  · intro p prime small
    constructor
    · intro dp
      rcases low p prime dp small with h|h|h|h|h|h|h|h <;> subst p <;> decide
    · intro hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with h|h|h|h|h|h|h|h <;> subst p <;> assumption
  · intro p hp
    exact ⟨((spec p).mp hp).1,size p hp⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Forced finite coordinates of the moving-support Euler profile. The
ancestor's admissibility bound excludes every repeated base below 2100. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.Erdos1052FermatBranch

private theorem smallOdd_facts :
    let smallOddBases : Finset ℕ := {3,5,7,19,31,223,607}
    ∀ {p : ℕ} (_mem : p∈smallOddBases),
    p.Prime ∧ p≠2 ∧ p<2100 := by
  classical
  let smallOddBases : Finset ℕ := {3,5,7,19,31,223,607}
  have reduced {p : ℕ} (mem : p∈smallOddBases) : p.Prime ∧ p≠2 ∧ p<2100 := by
    change p∈({3,5,7,19,31,223,607} : Finset ℕ) at mem
    fin_cases mem <;> norm_num
  exact @reduced

set_option maxRecDepth 8192 in
private theorem prime137089 : Nat.Prime 137089 := by norm_num

set_option maxRecDepth 8192 in
private theorem prime274177 : Nat.Prime 274177 := by norm_num

set_option maxHeartbeats 1000000 in
theorem small_moving_row :
    let smallOddBases : Finset ℕ := {3,5,7,19,31,223,607}
    ∀ {U S : Finset ℕ} {n : ℕ} (_row : (fun (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) =>
      U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
          (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
          (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
          (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
          (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
          (4 ∣ padicValNat 2 n) ∧
          (3 ∣ n) ∧
          (5 ∣ n) ∧
          (7 ∣ n) ∧
          (19 ∣ n) ∧
          (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
          (16 ∣ padicValNat 2 n) ∧
          (padicValNat 2 n % 64 ≠ 32) ∧
          (31 ∣ n) ∧
          (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
          (223 ∣ n) ∧
          (607 ∣ n) ∧
          (48 ≤ padicValNat 2 n) ∧
          (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
          (2 ≤ S.card) ∧
          (padicValNat 2 n % 128 = 64) ∧
          (¬ 274177 ^ 2 ∣ n) ∧
          (137089 ^ 2 ∣ n) ∧
          (n.factorization 137089 % 4 ≠ 2) ∧
          (n.factorization 137089 % 8 ≠ 4) ∧
          (n.factorization 137089 % 32 ≠ 16) ∧
          (n.factorization 137089 % 256 ≠ 128))) U n S),
    137089∈S ∧ 274177∉S ∧ n.factorization 274177=1 ∧
        ∀p : ℕ,p.Prime → p≠2 → p<2100 → n.factorization p=(if p∈smallOddBases then 1 else 0) := by
  let family (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) : Prop :=
    U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
        (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
        (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
        (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
        (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
        (4 ∣ padicValNat 2 n) ∧
        (3 ∣ n) ∧
        (5 ∣ n) ∧
        (7 ∣ n) ∧
        (19 ∣ n) ∧
        (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
        (16 ∣ padicValNat 2 n) ∧
        (padicValNat 2 n % 64 ≠ 32) ∧
        (31 ∣ n) ∧
        (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
        (223 ∣ n) ∧
        (607 ∣ n) ∧
        (48 ≤ padicValNat 2 n) ∧
        (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
        (2 ≤ S.card) ∧
        (padicValNat 2 n % 128 = 64) ∧
        (¬ 274177 ^ 2 ∣ n) ∧
        (137089 ^ 2 ∣ n) ∧
        (n.factorization 137089 % 4 ≠ 2) ∧
        (n.factorization 137089 % 8 ≠ 4) ∧
        (n.factorization 137089 % 32 ≠ 16) ∧
        (n.factorization 137089 % 256 ≠ 128))
  classical
  let smallOddBases : Finset ℕ := {3,5,7,19,31,223,607}
  have reduced {U S : Finset ℕ} {n : ℕ} (row : family U n S) : 137089∈S ∧ 274177∉S ∧ n.factorization 274177=1 ∧
      ∀p : ℕ,p.Prime → p≠2 → p<2100 → n.factorization p=(if p∈smallOddBases then 1 else 0) := by
    have two := (moving_physical row).2.1
    obtain ⟨_,hn,_,spec,size,upper,_,three,five,seven,nineteen,_,_,_,thirtyone,allowed,
      div223,div607,_,_,_,ha,noSq,sq,_⟩ := row
    have large := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (N:=S) (fun z hz => ⟨((spec z).mp hz).1,size z hz⟩) upper
    have div274 : 274177∣n := oddPrimeFromPower hn Nat.prime_two two prime274177 (by decide) (by
      rw [Nat.factorization_def n Nat.prime_two]
      exact fromResidue (d:=64) ha (by decide))
    refine ⟨(spec _).mpr ⟨prime137089,by decide,sq⟩,fun h => noSq ((spec _).mp h).2.2,
      simpleOfNotSquare hn.2.ne' prime274177 div274 noSq,?_⟩
    intro p prime ne low
    by_cases listed : p∈smallOddBases
    · rw [if_pos listed]
      have divides : p∣n := by
        change p∈({3,5,7,19,31,223,607} : Finset ℕ) at listed
        simp only [mem_insert,mem_singleton] at listed
        rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
      exact simpleOfNotSquare hn.2.ne' prime divides
        (fun sq => low.not_ge (large p ((spec p).mpr ⟨prime,ne,sq⟩)))
    · rw [if_neg listed]
      apply Nat.factorization_eq_zero_of_not_dvd
      intro divides
      rcases allowed p prime divides low with h|h|h|h|h|h|h|h
      · exact ne h
      all_goals apply listed; simp [smallOddBases,h]
  exact @reduced

theorem critical_small_profile :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    let smallOddBases : Finset ℕ := {3,5,7,19,31,223,607}
    ∀ {U T : Finset ℕ} {x : ℕ→ℕ} {R : ℕ→Finset ℕ}
        {E : ℕ→Option ℕ} (_rows : ∀i, (fun (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) =>
      U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
          (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
          (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
          (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
          (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
          (4 ∣ padicValNat 2 n) ∧
          (3 ∣ n) ∧
          (5 ∣ n) ∧
          (7 ∣ n) ∧
          (19 ∣ n) ∧
          (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
          (16 ∣ padicValNat 2 n) ∧
          (padicValNat 2 n % 64 ≠ 32) ∧
          (31 ∣ n) ∧
          (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
          (223 ∣ n) ∧
          (607 ∣ n) ∧
          (48 ≤ padicValNat 2 n) ∧
          (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
          (2 ≤ S.card) ∧
          (padicValNat 2 n % 128 = 64) ∧
          (¬ 274177 ^ 2 ∣ n) ∧
          (137089 ^ 2 ∣ n) ∧
          (n.factorization 137089 % 4 ≠ 2) ∧
          (n.factorization 137089 % 8 ≠ 4) ∧
          (n.factorization 137089 % 32 ≠ 16) ∧
          (n.factorization 137089 % 256 ≠ 128))) U (x i) (R i))
        (_held : ∀i, T ⊆ R i) (_escape : ∀i,∀p∈R i \ T,i<p)
        (_profile : ∀p : ℕ,(∀j,E p=some j → ∀ᶠ i in atTop,(x i).factorization p=j) ∧
          (E p=none → Tendsto (fun i => (x i).factorization p) atTop atTop)),
    137089∈T ∧ 274177∉T ∧ 274177∈profileSimples E ∧
        (∀p : ℕ,p.Prime → p≠2 → p<2100 → E p=some (if p∈smallOddBases then 1 else 0)) ∧
        (∀p : ℕ,p<2100 → (p∈profileSimples E ↔ p∈smallOddBases)) := by
  let family (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) : Prop :=
    U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
        (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
        (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
        (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
        (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
        (4 ∣ padicValNat 2 n) ∧
        (3 ∣ n) ∧
        (5 ∣ n) ∧
        (7 ∣ n) ∧
        (19 ∣ n) ∧
        (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
        (16 ∣ padicValNat 2 n) ∧
        (padicValNat 2 n % 64 ≠ 32) ∧
        (31 ∣ n) ∧
        (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
        (223 ∣ n) ∧
        (607 ∣ n) ∧
        (48 ≤ padicValNat 2 n) ∧
        (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
        (2 ≤ S.card) ∧
        (padicValNat 2 n % 128 = 64) ∧
        (¬ 274177 ^ 2 ∣ n) ∧
        (137089 ^ 2 ∣ n) ∧
        (n.factorization 137089 % 4 ≠ 2) ∧
        (n.factorization 137089 % 8 ≠ 4) ∧
        (n.factorization 137089 % 32 ≠ 16) ∧
        (n.factorization 137089 % 256 ≠ 128))
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  let smallOddBases : Finset ℕ := {3,5,7,19,31,223,607}
  have reduced {U T : Finset ℕ} {x : ℕ→ℕ} {R : ℕ→Finset ℕ}
      {E : ℕ→Option ℕ} (rows : ∀i, family U (x i) (R i))
      (held : ∀i, T ⊆ R i) (escape : ∀i,∀p∈R i \ T,i<p)
      (profile : ∀p : ℕ,(∀j,E p=some j → ∀ᶠ i in atTop,(x i).factorization p=j) ∧
        (E p=none → Tendsto (fun i => (x i).factorization p) atTop atTop)) : 137089∈T ∧ 274177∉T ∧ 274177∈profileSimples E ∧
      (∀p : ℕ,p.Prime → p≠2 → p<2100 → E p=some (if p∈smallOddBases then 1 else 0)) ∧
      (∀p : ℕ,p<2100 → (p∈profileSimples E ↔ p∈smallOddBases)) := by
    have row (i : ℕ) := small_moving_row (rows i)
    have fixed : 137089∈T := by
      by_contra out
      exact Nat.lt_irrefl _ (escape 137089 _ (mem_sdiff.mpr ⟨(row _).1,out⟩))
    have value (p k : ℕ) := profile_value_iff (fun i => (x i).factorization p) (E p)
      (profile p).1 (profile p).2 k
    have allSmall (p : ℕ) (prime : p.Prime) (ne : p≠2) (low : p<2100) :
        E p=some (if p∈smallOddBases then 1 else 0) := (value p _).mp
      (Eventually.of_forall fun i => (row i).2.2.2 p prime ne low)
    refine ⟨fixed,fun h => (row 0).2.1 (held 0 h),
      ⟨prime274177,by decide,(value _ _).mp (Eventually.of_forall fun i => (row i).2.2.1)⟩,
      allSmall,?_⟩
    intro p low
    constructor
    · rintro ⟨prime,ne,one⟩
      by_contra miss
      have eq := allSmall p prime ne low
      simp [miss,one] at eq
    · intro h
      obtain ⟨prime,ne,_⟩ := smallOdd_facts h
      exact ⟨prime,ne,by simpa only [if_pos h] using allSmall p prime ne low⟩
  exact @reduced

theorem small_profile :
    let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
    ∀ {U T : Finset ℕ} {x : ℕ→ℕ} {R : ℕ→Finset ℕ}
        {d : ℕ} {E : ℕ→Option ℕ}
        (_rows : ∀i, (fun (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) =>
      U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
          (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
          (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
          (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
          (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
          (4 ∣ padicValNat 2 n) ∧
          (3 ∣ n) ∧
          (5 ∣ n) ∧
          (7 ∣ n) ∧
          (19 ∣ n) ∧
          (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
          (16 ∣ padicValNat 2 n) ∧
          (padicValNat 2 n % 64 ≠ 32) ∧
          (31 ∣ n) ∧
          (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
          (223 ∣ n) ∧
          (607 ∣ n) ∧
          (48 ≤ padicValNat 2 n) ∧
          (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
          (2 ≤ S.card) ∧
          (padicValNat 2 n % 128 = 64) ∧
          (¬ 274177 ^ 2 ∣ n) ∧
          (137089 ^ 2 ∣ n) ∧
          (n.factorization 137089 % 4 ≠ 2) ∧
          (n.factorization 137089 % 8 ≠ 4) ∧
          (n.factorization 137089 % 32 ≠ 16) ∧
          (n.factorization 137089 % 256 ≠ 128))) U (x i) (R i) ∧ i<padicValNat 2 (x i) ∧ (R i).card=d ∧
          T⊆R i ∧ ∀p∈R i \ T,i<p)
        (_coords : ∀p : ℕ,(∀j,E p=some j → ∀ᶠ i in atTop,(x i).factorization p=j) ∧
          (E p=none → Tendsto (fun i => (x i).factorization p) atTop atTop)),
    137089∈T ∧ 274177∉T ∧ 274177∈profileSimples E ∧
          ∀p<2100,(p∈profileSimples E ↔ p∈({3,5,7,19,31,223,607}:Finset ℕ)) := by
  let family (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) : Prop :=
    U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
        (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
        (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
        (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
        (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
        (4 ∣ padicValNat 2 n) ∧
        (3 ∣ n) ∧
        (5 ∣ n) ∧
        (7 ∣ n) ∧
        (19 ∣ n) ∧
        (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
        (16 ∣ padicValNat 2 n) ∧
        (padicValNat 2 n % 64 ≠ 32) ∧
        (31 ∣ n) ∧
        (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
        (223 ∣ n) ∧
        (607 ∣ n) ∧
        (48 ≤ padicValNat 2 n) ∧
        (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
        (2 ≤ S.card) ∧
        (padicValNat 2 n % 128 = 64) ∧
        (¬ 274177 ^ 2 ∣ n) ∧
        (137089 ^ 2 ∣ n) ∧
        (n.factorization 137089 % 4 ≠ 2) ∧
        (n.factorization 137089 % 8 ≠ 4) ∧
        (n.factorization 137089 % 32 ≠ 16) ∧
        (n.factorization 137089 % 256 ≠ 128))
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  have reduced {U T : Finset ℕ} {x : ℕ→ℕ} {R : ℕ→Finset ℕ}
      {d : ℕ} {E : ℕ→Option ℕ}
      (rows : ∀i, family U (x i) (R i) ∧ i<padicValNat 2 (x i) ∧ (R i).card=d ∧
        T⊆R i ∧ ∀p∈R i \ T,i<p)
      (coords : ∀p : ℕ,(∀j,E p=some j → ∀ᶠ i in atTop,(x i).factorization p=j) ∧
        (E p=none → Tendsto (fun i => (x i).factorization p) atTop atTop)) : 137089∈T ∧ 274177∉T ∧ 274177∈profileSimples E ∧
        ∀p<2100,(p∈profileSimples E ↔ p∈({3,5,7,19,31,223,607}:Finset ℕ)) := by
    obtain ⟨a,b,c,_,s⟩ := critical_small_profile (fun i => (rows i).1)
      (fun i => (rows i).2.2.2.1) (fun i => (rows i).2.2.2.2) coords
    exact ⟨a,b,c,s⟩
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6

/- Three finite obstructions to a moving critical Euler-product profile. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1
open _root_.OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1.MovingF6
open Finset Filter

set_option maxHeartbeats 800000 in
theorem main :
    H1 → H2 → H3 →
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 := by
  let family (U : Finset ℕ) (n : ℕ) (S : Finset ℕ) : Prop :=
    U⊆S ∧ ((Erdos1052.IsUnitaryPerfect n) ∧
        (¬ Squarefree (n / 2 ^ padicValNat 2 n)) ∧
        (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) ∧
        (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
        (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) ∧
        (4 ∣ padicValNat 2 n) ∧
        (3 ∣ n) ∧
        (5 ∣ n) ∧
        (7 ∣ n) ∧
        (19 ∣ n) ∧
        (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) → ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 → (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) ∧
        (16 ∣ padicValNat 2 n) ∧
        (padicValNat 2 n % 64 ≠ 32) ∧
        (31 ∣ n) ∧
        (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) ∧
        (223 ∣ n) ∧
        (607 ∣ n) ∧
        (48 ≤ padicValNat 2 n) ∧
        (5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) ∧
        (2 ≤ S.card) ∧
        (padicValNat 2 n % 128 = 64) ∧
        (¬ 274177 ^ 2 ∣ n) ∧
        (137089 ^ 2 ∣ n) ∧
        (n.factorization 137089 % 4 ≠ 2) ∧
        (n.factorization 137089 % 8 ≠ 4) ∧
        (n.factorization 137089 % 32 ≠ 16) ∧
        (n.factorization 137089 % 256 ≠ 128))
  classical
  let profileSimples (E : ℕ → Option ℕ) : Set ℕ := {p | p.Prime ∧ p≠2 ∧ E p=some 1}
  have reduced  : H1 → H2 → H3 →
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3.H2 := by
    classical
    intro one two three
    apply bound_from_no_escape
    intro U box thick minimal unbounded
    obtain ⟨d,dk,T,inT,smaller,x,R,E,rows,descr,coords,unending,prod⟩ :=
      critical_escape (family U) U 44 (fun _ _ h => h.1)
        (fun _ _ h => moving_physical h) unbounded
    have rank : T.card<44 := smaller.trans_le dk
    have stable (p j : ℕ) := (coords p).1 j
    have small := small_profile rows coords
    have size (i : ℕ) : T.card<(R i).card := smaller.trans_eq (rows i).2.2.1.symm
    have outside (i B : ℕ) (big : B ≤ i) (p : ℕ) (hp : p∈R i \ T) : B<p :=
      big.trans_lt ((rows i).2.2.2.2 p hp)
    by_cases finite : ∀p∈T, E p≠none
    · have fixed := stable_finite_core stable finite
      let M := {p : ℕ | p∈profileSimples E ∧ ∃j : ℕ, 1+p=2^j}
      by_cases many : M.Infinite
      · obtain ⟨D,B,marks,bound⟩ := two U T E box thick minimal inT rank descr unending prod small finite many
        have ds : (D:Set ℕ)⊆profileSimples E := by
          intro p hp
          exact (marks hp).1
        have visible := stable_finite_simples stable ds
        obtain ⟨i,exps,found,large⟩ := (fixed.and (visible.and (eventually_ge_atTop B))).exists
        have row := rows i
        exact (large.trans_lt row.2.1).not_ge
          (bound (x i) (R i) (moving_physical row.1) (moving_arithmetic row.1) row.2.2.2.1 (size i) (outside i B large) exps found)
      · have mf : M.Finite := Set.not_infinite.mp many
        have shape := finite_profile_rays (fun i => (moving_physical (rows i).1).1)
          descr finite stable unending prod mf
        obtain ⟨I,D,Q,e,width,cover,head,disj,linked,jump⟩ := profile_ray_model T E prod shape
        obtain ⟨J,B,bound⟩ := three U T E box thick minimal inT rank descr unending prod small finite mf
          I D Q e width cover head disj linked jump
        let F := I.biUnion fun r => (range (J+1)).image (Q r)
        have sub : (F : Set ℕ)⊆profileSimples E := by
          intro p hp
          obtain ⟨r,hr,hp⟩ := mem_biUnion.mp hp
          obtain ⟨j,_,eq⟩ := mem_image.mp hp
          exact (congrArg (fun V : Set ℕ => p ∈ V) cover).mpr (Or.inr ⟨r,hr,j,eq⟩)
        obtain ⟨i,exps,found,large⟩ := (fixed.and
          ((stable_finite_simples stable sub).and (eventually_ge_atTop B))).exists
        have firstLevels (r : ℕ) (hr : r∈I) (j : ℕ) (hj : j≤J) : (x i).factorization (Q r j)=1 :=
          found _ (mem_biUnion.mpr ⟨r,hr,mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le hj),rfl⟩⟩)
        have row := rows i
        exact (large.trans_lt row.2.1).not_ge
          (bound (x i) (R i) (moving_physical row.1) (moving_arithmetic row.1) row.2.2.2.1 (size i) (outside i B large) exps firstLevels)
    · push Not at finite
      obtain ⟨s,mem,sink⟩ := finite
      obtain ⟨D,B,marks,bound⟩ := one U T E box thick minimal inT rank descr unending prod small s mem sink
      have huge := tendsto_atTop.mp ((coords s).2 sink) (B+1)
      obtain ⟨i,found,high,large⟩ := ((stable_finite_simples stable marks).and
        (huge.and (eventually_ge_atTop B))).exists
      have row := rows i
      exact (Nat.not_le_of_gt high)
        (bound (x i) (R i) (moving_physical row.1) (moving_arithmetic row.1) row.2.2.2.1 (size i) (outside i B large)
          (large.trans_lt row.2.1) found)
  exact @reduced

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3_H2_R1
