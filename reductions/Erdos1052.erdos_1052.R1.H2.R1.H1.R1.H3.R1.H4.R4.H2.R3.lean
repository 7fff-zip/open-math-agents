import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4

/-!
# Three persistent obstructions in the 3-free unitary-perfect branch

Every 3-free unitary-perfect integer has at least three repeatedly occurring
odd prime bases. This unconditional exclusion of zero, one, and two bases is
proved here from a weighted clearing of simple successor edges and an exact
finite calculation for the smooth leaves. The registered 3-free dyadic lower
bound of @mfmiami makes the 2-component negligible.

For arbitrary fixed m≥3 repeated bases, the supports may vary without any
restriction on their cardinality, prime values or exponents. In dyadic shell
k their simple primes count at most (k+3)^(m+1): descend to a smooth leaf,
whose m+1 exponents are all bounded, and note that each leaf has a unique
upward supplier orbit, doubling p−1 at each ascent. The resulting summable
reciprocal tail is uniform. Along growing examples the limiting abundance
of the persistent simple primes is rational and approached strictly from
below by its finite cutoffs. Each of the m exceptional factors has a rational
limit and stays at least as large as that limit.

Unless an infinite Mersenne family or an infinite collection of simple primes
p with a single fixed repeated z dividing p+1 persists, the persistent graph
has boundedly many ordinary chain starts. It must contain two genuine,
simultaneously realizable disjoint infinite ordinary chains. Otherwise its
primes are one infinite chain plus finitely many points, contradicting the
one-sided rational abundance gap from the finite-state prime-path method
of #51294. The earlier dyadic source allocation on that different branch is
due to @RGerhardt-Pressmind. Subbarao and Warren established the classical
unitary factor balance in Canad. Math. Bull. 9 (1966), 147–153.

The distinct sibling reductions by @novnski (#68319) and @Saevarl (#71042)
give product or reciprocal constraints on the finite repeated bases.
@Saevarl also reports a stronger numerical exclusion of eleven bases in
odd_binary_sources.md. The small-case assertion proved in this file is an
independent kernel proof and is used only to restrict the three obstructions.
The large-count compactness and infinite path alternatives apply at every
fixed number of exceptional bases.

CurioSAI Lab, @parton69, Codex, gpt-6.2-astra.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R3
open Finset Filter Topology OMA.R_Erdos1052_erdos_1052_R1
open scoped Classical Pointwise

/-- Exclude an infinite set of Mersenne primes all of whose finite subsets
occur together in eligible 3-free unitary-perfect integers at one fixed repeated-base count. -/
def H1 : Prop := ¬∃(m : ℕ) (A : Set ℕ),3 ≤ m ∧ A.Infinite ∧
    (∀p∈A,p.Prime ∧ ∃s : ℕ,p+1=2^s) ∧
    ∀F : Finset ℕ,(∀p∈F,p∈A) → ∃n : ℕ,
      let Z:=((n.primeFactors.erase 2).filter (fun p => 2≤n.factorization p))
      let X:=((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))
      ((¬3∣n ∧ 2≤Z.card ∧
        ¬((∀z∈Z,128≤z ∧ Z.card+3≤z) ∧
          (∏z∈Z,(((z:ℚ)+1)/((z:ℚ)-2-(Z.card:ℚ))))≤2101/2097) ∧
        2000≤X.card ∧ 2000≤padicValNat 2 n ∧ 10^7894<n) ∧ Erdos1052.IsUnitaryPerfect n ∧ Z.card=m) ∧ F⊆X

/-- Exclude one fixed repeated prime z and an infinite set of simple primes
p with z dividing p+1 whose finite subsets all occur together with z. -/
def H2 : Prop := ¬∃(m z : ℕ) (A : Set ℕ),3 ≤ m ∧ z.Prime ∧ A.Infinite ∧
    (∀p∈A,p.Prime ∧ z∣p+1) ∧ ∀F : Finset ℕ,(∀p∈F,p∈A) → ∃n : ℕ,
      let Z:=((n.primeFactors.erase 2).filter (fun p => 2≤n.factorization p))
      let X:=((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))
      ((¬3∣n ∧ 2≤Z.card ∧
        ¬((∀z∈Z,128≤z ∧ Z.card+3≤z) ∧
          (∏z∈Z,(((z:ℚ)+1)/((z:ℚ)-2-(Z.card:ℚ))))≤2101/2097) ∧
        2000≤X.card ∧ 2000≤padicValNat 2 n ∧ 10^7894<n) ∧ Erdos1052.IsUnitaryPerfect n ∧ Z.card=m) ∧ z∈Z ∧ F⊆X

/-- Exclude two disjoint infinite ordinary prime chains whose finite
prefixes always occur simultaneously at one fixed repeated-base count. -/
def H3 : Prop := ¬∃(m : ℕ) (u w : ℕ→ℕ),3 ≤ m ∧
    (∀i,(u i).Prime ∧ Odd (u i) ∧ ∃s : ℕ,0<s ∧ u (i+1)+1=2^s*u i) ∧
    (∀i,(w i).Prime ∧ Odd (w i) ∧ ∃s : ℕ,0<s ∧ w (i+1)+1=2^s*w i) ∧
    Disjoint (Set.range u) (Set.range w) ∧ ∀r : ℕ,∃n : ℕ,
      let Z:=((n.primeFactors.erase 2).filter (fun p => 2≤n.factorization p))
      let X:=((n.primeFactors.erase 2).filter (fun p => n.factorization p=1))
      ((¬3∣n ∧ 2≤Z.card ∧
        ¬((∀z∈Z,128≤z ∧ Z.card+3≤z) ∧
          (∏z∈Z,(((z:ℚ)+1)/((z:ℚ)-2-(Z.card:ℚ))))≤2101/2097) ∧
        2000≤X.card ∧ 2000≤padicValNat 2 n ∧ 10^7894<n) ∧ Erdos1052.IsUnitaryPerfect n ∧ Z.card=m) ∧ (∀i≤r,u i∈X) ∧ (∀i≤r,w i∈X)

theorem odd_order {u s : ℕ} (hu : Odd u) :
    (2^s*u).factorization 2=s := by
  have d : ¬2∣u := by
    obtain ⟨v,hv⟩:=hu
    omega
  have u0 : u ≠ 0 := fun h => d (h ▸ dvd_zero _)
  rw [Nat.factorization_mul (by positivity) u0,Finsupp.add_apply,Nat.prime_two.factorization_pow,
    Nat.factorization_eq_zero_of_not_dvd d]
  simp

theorem undo {d s p : ℕ→ℕ} {B r : ℕ} [Fact (p 0).Prime]
    (odd : ∀i ≤ r,Odd (d i)) (p2 : p 0 ≠ 2)
    (power : ∀i < r,p (i+1)+1=2^(s i)*p i)
    (lhs : ∀i < r,d (i+1)+B=2^(s i)*d i)
    {i j : ℕ} (hi : i < r) (hj : j < r)
    (hd : d (i+1)=d (j+1))
    (hm : (p (i+1):ZMod (p 0))=p (j+1)) :
    d i=d j ∧ (p i:ZMod (p 0))=p j := by
  have de : 2^(s i)*d i=2^(s j)*d j := by rw [←lhs i hi,hd,lhs j hj]
  have se := congrArg (fun n : ℕ => n.factorization 2) de
  rw [odd_order (odd i hi.le),odd_order (odd j hj.le)] at se
  rw [se] at de
  have two : (2:ZMod (p 0)) ≠ 0 := by
    have hn : ¬p 0∣2 := fun h => p2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left (Fact.out : (p 0).Prime).ne_one)
    simpa only [Nat.cast_two] using mt (ZMod.natCast_eq_zero_iff 2 (p 0)).mp hn
  have pl := congrArg (Nat.cast : ℕ → ZMod (p 0)) (power i hi)
  have pr := congrArg (Nat.cast : ℕ → ZMod (p 0)) (power j hj)
  push_cast at pl pr
  rw [se,hm] at pl
  exact ⟨Nat.eq_of_mul_eq_mul_left (by positivity) de,
    mul_left_cancel₀ (pow_ne_zero _ two) (pl.symm.trans pr)⟩

theorem state_bound {p s d : ℕ→ℕ} {B M r : ℕ}
    (prime : ∀i ≤ r,(p i).Prime) (p2 : p 0 ≠ 2) (distinct : ∀i,0 < i → i ≤ r → p 0 ≠ p i)
    (odd : ∀i ≤ r,Odd (d i)) (bound : ∀i ≤ r,d i ≤ M)
    (power : ∀i < r,p (i+1)+1=2^(s i)*p i)
    (lhs : ∀i < r,d (i+1)+B=2^(s i)*d i) :
    r+1 ≤ (M+1)*p 0 := by
  classical
  let _ : Fact (p 0).Prime := ⟨prime 0 (Nat.zero_le _)⟩
  have clash (i : ℕ) : ∀ j, i < j → j ≤ r → d i=d j → (p i:ZMod (p 0))=p j → False := by
    induction i with
    | zero =>
      intro j j0 jr _ eq
      have zero : (p j : ZMod (p 0))=0 := eq.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _))
      exact distinct j j0 jr ((Nat.prime_dvd_prime_iff_eq (prime 0 (by omega)) (prime j jr)).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp zero))
    | succ i ih =>
      rintro (_|j) less jr dd eq
      · omega
      · obtain ⟨de,pe⟩:=undo odd p2 power lhs (i:=i) (j:=j) (by omega) (by omega) dd eq
        exact ih j (by omega) (by omega) de pe
  let state (i : ℕ) : ℕ×ZMod (p 0) := (d i,p i)
  have inj : (Finset.range (r+1) : Set ℕ).InjOn state := by
    intro i mi j mj eq
    have ir := Finset.mem_range.mp mi
    have jr := Finset.mem_range.mp mj
    have hde := congrArg Prod.fst eq
    have hpe := congrArg Prod.snd eq
    dsimp [state] at hde hpe
    rcases lt_trichotomy i j with h|h|h
    · exact (clash i j h (by omega) hde hpe).elim
    · exact h
    · exact (clash j i h (by omega) hde.symm hpe.symm).elim
  have card := Finset.card_le_card_of_injOn (s:=Finset.range (r+1))
    (t:=(Finset.range (M+1)) ×ˢ (Finset.univ : Finset (ZMod (p 0)))) state (by
      intro i mi
      have ir := Finset.mem_range.mp mi
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by have := bound i (by omega);dsimp [state];omega),
        Finset.mem_univ _⟩) inj
  simpa [ZMod.card] using card

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem twoBaseReciprocalBound {X : Finset ℕ} {z w : ℕ}
    (pr : ∀p∈X,p.Prime ∧ Odd p)
    (closed : ∀q,q.Prime → q≠2 → q∉({z,w}:Finset ℕ) → ∀p∈X,q∣p+1 → q∈X)
    (unique : ∀q∈X,∀p∈X,∀r∈X,q∣p+1 → q∣r+1 → p=r)
    (zl : 5≤z) (wl : 7≤w) (ord : z<w) (zp : z.Prime) (wp : w.Prime)
    (noZ : z∉X) (noW : w∉X) (res : ∀p∈X,3<p ∧ p%6=1) :
    (∑p∈X,1/(p:ℝ))+1/(z:ℝ)^2+1/(w:ℝ)^2 ≤ 681/1000 := by
  classical
  let ExceptionalGraph (X E : Finset ℕ) : Prop :=
    (∀p∈X,p.Prime ∧ Odd p) ∧ (∀q∈E,q.Prime) ∧
    (∀q,q.Prime → q≠2 → q∉E → ∀p∈X,q∣p+1 → q∈X) ∧
    (∀q∈X,∀p∈X,∀r∈X,q∣p+1 → q∣r+1 → p=r)
  let basal (X : Finset ℕ) : Finset ℕ := X.filter (fun p => ∀q∈X,¬q∣p+1)
  let leafFee (p : ℕ) : ℝ := 1/(p:ℝ)+1/((p:ℝ)-1)
  have leaf_mass_bound {X E : Finset ℕ} (C : ExceptionalGraph X E) :
      (∑p∈X,1/(p:ℝ)) ≤ ∑p∈basal X,leafFee p := by
    classical
    let L:=basal X
    let Y:=X\L
    let W (p : ℕ) : ℝ:=1/((p:ℝ)-1)
    have incl : L⊆X:=filter_subset _ _
    have children (p : ℕ) (m : p∈Y) : ∃q∈X,q∣p+1 := by
      obtain ⟨pm,notL⟩:=Finset.mem_sdiff.mp m
      by_contra! no
      exact notL (mem_filter.mpr ⟨pm,no⟩)
    let child (p : ℕ) := if h : p∈Y then (children p h).choose else 0
    have child_spec (p : ℕ) (m : p∈Y) : child p∈X ∧ child p∣p+1 := by
      simp only [child,dif_pos m];exact (children p m).choose_spec
    have inject : Set.InjOn child Y := by
      intro p pm q qm eq
      exact C.2.2.2 _ (child_spec p pm).1 p (Finset.mem_sdiff.mp pm).1 q (Finset.mem_sdiff.mp qm).1
        (child_spec p pm).2 (eq ▸ (child_spec q qm).2)
    have nonneg (p : ℕ) (pm : p∈X) : 0≤W p := by
      have h : (1:ℝ)<p := by exact_mod_cast (C.1 p pm).1.one_lt
      dsimp [W];positivity
    have down (p : ℕ) (m : p∈Y) : 2*W p≤W (child p) := by
      have pm:=(Finset.mem_sdiff.mp m).1
      obtain ⟨qm,dv⟩:=child_spec p m
      have step : 2*child p≤p+1 := Nat.le_of_dvd (Nat.succ_pos _) ((C.1 _ qm).2.coprime_two_left.mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp (C.1 _ pm).2.add_one) dv)
      have rstep : 2*(child p:ℝ)≤p+1 := by exact_mod_cast step
      have pp : (1:ℝ)<p := by exact_mod_cast (C.1 _ pm).1.one_lt
      have qp : (1:ℝ)<child p := by exact_mod_cast (C.1 _ qm).1.one_lt
      dsimp [W];rw [mul_one_div]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      linarith
    have budget : 2*(∑p∈Y,W p)≤∑p∈X,W p := by
      calc
        _ = ∑p∈Y,2*W p := mul_sum ..
        _ ≤ ∑p∈Y,W (child p) := sum_le_sum down
        _ = ∑q∈Y.image child,W q := (sum_image inject).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
          intro q mq;obtain ⟨p,pm,rfl⟩:=mem_image.mp mq;exact (child_spec p pm).1)
          (fun i h _ => nonneg i h)
    have split := sum_sdiff (f:=W) incl
    change (∑p∈Y,W p)+(∑p∈L,W p)=_ at split
    have spend : (∑p∈Y,1/(p:ℝ))≤∑p∈Y,W p := sum_le_sum (fun p mp => by
      have hp : (1:ℝ)<p := by exact_mod_cast (C.1 p (Finset.mem_sdiff.mp mp).1).1.one_lt
      exact one_div_le_one_div_of_le (by linarith) (by linarith))
    change (∑p∈X,1/(p:ℝ)) ≤ ∑p∈L,((1/(p:ℝ))+W p)
    rw [sum_add_distrib,←sum_sdiff (f:=fun p : ℕ => 1/(p:ℝ)) incl]
    change (∑p∈Y,1/(p:ℝ))+(∑p∈L,1/(p:ℝ))≤_
    linarith
  have leaf_smooth {X E : Finset ℕ} (C : ExceptionalGraph X E) {b : ℕ} (bm : b∈basal X) :
      (b+1).primeFactors⊆insert 2 E := by
    obtain ⟨inX,leaf⟩:=mem_filter.mp bm
    intro q hq
    have pr:=Nat.prime_of_mem_primeFactors hq
    have dv:=Nat.dvd_of_mem_primeFactors hq
    by_contra miss
    obtain ⟨q2,qe⟩:=not_or.mp (mt mem_insert.mpr miss)
    exact leaf q (C.2.2.1 q pr q2 qe b inX dv) dv
  let choices : List ℕ := [5,7,11,13,17,19,23,29,31]
  let unit (v : ℕ) : ℕ := 1000000 / v + 1
  let smoothValue (z w s t u : ℕ) : ℕ := 2^s*z^t*w^u
  let survivor (p : ℕ) : Bool := decide (3<p ∧ p%6=1) && choices.all (fun q => decide (p=q ∨ p%q≠0))
  let cost (z w i t u : ℕ) : ℕ :=
    let y:=smoothValue z w (i+1) t u
    let b:=y-1
    if (z=31 ∧ 0<t) ∨ (w=31 ∧ 0<u) ∨
        (survivor b=true ∧ (b≠z ∨ z=31) ∧ (b≠w ∨ w=31))
    then unit b+unit (b-1) else 0
  let box (z w : ℕ) := ∑i∈range 13,∑t∈range 6,∑u∈range 6,cost z w i t u
  let certificate (z w : ℕ) := box z w+unit (z^2)+unit (w^2)
  have checked_pairs (z w : ℕ) (zc : z∈choices) (wc : w∈choices)
      (ord : z<w ∨ z=31 ∧ w=31) : certificate z w ≤ 679000 := by
    have check : choices.all (fun z => choices.all (fun w => decide
        ((z<w ∨ z=31 ∧ w=31) → certificate z w ≤ 679000)))=true := by decide +kernel
    have inner:=List.all_eq_true.mp check z zc
    exact (of_decide_eq_true (List.all_eq_true.mp inner w wc)) ord
  have clipped_choice {z : ℕ} (pr : z.Prime) (lo : 5≤z) : min z 31∈choices := by
    by_cases hi : z<31
    · rw [min_eq_left hi.le]
      interval_cases z <;> first | decide | exact (by decide : ¬Nat.Prime _) pr | (exfalso; revert pr; decide)
    · rw [min_eq_right (by omega)];decide
  have unit_major {v : ℕ} (pos : 0<v) : 1/(v:ℝ) ≤ (unit v:ℝ)/1000000 := by
    have bound : (1000000:ℝ)≤(v:ℝ)*(unit v) := by exact_mod_cast (Nat.lt_mul_div_succ 1000000 pos).le
    apply (div_le_div_iff₀ (by exact_mod_cast pos) (by norm_num)).mpr
    linarith
  have prime_survives {p : ℕ} (pr : p.Prime) (lo : 3<p) (res : p%6=1) : survivor p=true := by
    simp only [survivor,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨lo,res⟩,fun q qm => ?_⟩
    apply Classical.or_iff_not_imp_left.mpr
    intro ne zero
    have dv:=Nat.dvd_of_mod_eq_zero zero
    rcases (Nat.dvd_prime pr).mp dv with one|eq
    · subst q;revert qm;decide
    · exact ne eq.symm
  have cost_bound {z w b i t u : ℕ} (zl : 5≤z) (wl : 5≤w)
      (pr : b.Prime) (lo : 3<b) (res : b%6=1) (bz : b≠z) (bw : b≠w)
      (val : b+1=smoothValue z w (i+1) t u) :
      leafFee b ≤ (cost (min z 31) (min w 31) i t u:ℝ)/1000000 := by
    let Z:=min z 31
    let W:=min w 31
    let y:=smoothValue Z W (i+1) t u
    have val_le : y≤b+1 := by
      rw [val];change 2^(i+1)*Z^t*W^u≤2^(i+1)*z^t*w^u
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (min_le_left ..) _)) (Nat.pow_le_pow_left (min_le_left ..) _)
    have zpos : 2≤Z:=le_min (by omega) (by decide)
    have wpos : 2≤W:=le_min (by omega) (by decide)
    have small {a A d : ℕ} (eq : A=min a 31) (no : ¬(A=31 ∧ 0<d)) : A^d=a^d := by
      by_cases zero : d=0
      · simp [zero]
      have lt : a<31 := by
        by_contra! bad
        exact no ⟨eq.trans (min_eq_right bad),Nat.pos_of_ne_zero zero⟩
      rw [eq,min_eq_left lt.le]
    by_cases large : (Z=31 ∧ 0<t) ∨ (W=31 ∧ 0<u)
    · have lower : 3≤y := by
        dsimp [y,smoothValue]
        have sh : 2≤2^(i+1) := calc
          2=2^1 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
        have t0 : 0<Z^t := pow_pos (by omega) _
        have u0 : 0<W^u := pow_pos (by omega) _
        rcases large with ⟨_,tp⟩|⟨_,up⟩
        · have doubled : 2≤Z^t := calc
            2≤Z := zpos
            _ = Z^1 := by simp
            _ ≤ _ := Nat.pow_le_pow_right (by omega) tp
          nlinarith only [Nat.mul_le_mul sh doubled,Nat.mul_le_mul_right (2^(i+1)*Z^t) (show 1≤W^u by omega)]
        · have doubled : 2≤W^u := calc
            2≤W := wpos
            _ = W^1 := by simp
            _ ≤ _ := Nat.pow_le_pow_right (by omega) up
          nlinarith only [Nat.mul_le_mul_right (2^(i+1)) (show 1≤Z^t by omega),
            Nat.mul_le_mul (show 2≤2^(i+1)*Z^t from sh.trans (Nat.le_mul_of_pos_right _ t0)) doubled]
      change leafFee b≤(cost Z W i t u:ℝ)/1000000
      unfold cost
      rw [if_pos (large.elim (fun l => Or.inl l) (fun r => Or.inr (Or.inl r)))]
      change leafFee b≤((unit (y-1)+unit ((y-1)-1):ℕ):ℝ)/1000000
      have one : 1/(b:ℝ)≤(unit (y-1):ℝ)/1000000 :=
        (one_div_le_one_div_of_le (by exact_mod_cast (show 0<y-1 by omega))
          (by exact_mod_cast (show y-1≤b by omega))).trans (unit_major (by omega))
      have two : 1/((b:ℝ)-1)≤(unit ((y-1)-1):ℝ)/1000000 := by
        apply (one_div_le_one_div_of_le (by exact_mod_cast (show 0<(y-1)-1 by omega)) _).trans (unit_major (by omega))
        have le : (y-1)-1≤b-1 := by omega
        have cast : (((y-1)-1:ℕ):ℝ)≤((b-1:ℕ):ℝ) := by exact_mod_cast le
        rwa [Nat.cast_sub (by omega : 1≤b),Nat.cast_one] at cast
      unfold leafFee;push_cast;linarith
    · have eq : y=b+1 := by
        dsimp [y,smoothValue]
        rw [small rfl (fun h => large (Or.inl h)),small rfl (fun h => large (Or.inr h))]
        exact val.symm
      have nz : b≠Z ∨ Z=31 := by
        by_cases e : Z=31
        · exact Or.inr e
        · have h:Z=z := min_eq_left (by by_contra! bad;exact e (min_eq_right bad.le))
          exact Or.inl (h.symm ▸ bz)
      have nw : b≠W ∨ W=31 := by
        by_cases e : W=31
        · exact Or.inr e
        · have h:W=w := min_eq_left (by by_contra! bad;exact e (min_eq_right bad.le))
          exact Or.inl (h.symm ▸ bw)
      change leafFee b≤(cost Z W i t u:ℝ)/1000000
      simp only [cost,show smoothValue Z W (i+1) t u=b+1 from eq,Nat.add_one_sub_one,
        if_pos (show (Z=31 ∧ 0<t) ∨ (W=31 ∧ 0<u) ∨ survivor b=true ∧ (b≠Z ∨ Z=31) ∧ (b≠W ∨ W=31)
          from Or.inr (Or.inr ⟨prime_survives pr lo res,nz,nw⟩)),Nat.cast_add]
      have one:=unit_major (v:=b) (by omega)
      have two:=unit_major (v:=b-1) (by omega)
      rw [Nat.cast_sub (by omega : 1≤b),Nat.cast_one] at two
      unfold leafFee;linarith
  let geometric (d k i : ℕ) : ℝ := if k ≤ i then (1/(d:ℝ))^i else 0
  have geometric_nonneg (d k i : ℕ) : 0≤geometric d k i := by unfold geometric;split <;> positivity
  have geometric_cap (d k N : ℕ) (lo : 2≤d) :
      (∑i∈range N,geometric d k i)≤((d:ℝ)/(d-1))*(1/d)^k := by
    let x:ℝ:=1/d
    have d1 : (1:ℝ)<d:=by exact_mod_cast (show 1<d by omega)
    have dx : 0≤x := by dsimp [x];positivity
    have dx1 : x<1 := (div_lt_one (by linarith : (0:ℝ)<d)).mpr d1
    have upper : (1-x)⁻¹=(d:ℝ)/(d-1) := by dsimp [x];field_simp
    have head : (∑i∈range k,geometric d k i)=0 := sum_eq_zero (fun i hi => by
      simp [geometric,not_le.mpr (mem_range.mp hi)])
    rcases le_total N k with low|high
    · have le := sum_le_sum_of_subset_of_nonneg (f:=geometric d k) (range_mono low)
        (fun i _ _ => geometric_nonneg _ _ _)
      rw [head] at le
      exact le.trans (by positivity)
    obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le high
    rw [sum_range_add,head,zero_add]
    have fac (i : ℕ) : geometric d k (k+i)=x^i*x^k := by
      simp [geometric,x,pow_add,mul_comm]
    simp only [fac,←sum_mul]
    have summable:=summable_geometric_of_lt_one dx dx1
    have le : (∑i∈range n,x^i)≤(1-x)⁻¹ := by
      rw [←tsum_geometric_of_lt_one dx dx1]
      exact summable.sum_le_tsum _ (fun i _ => pow_nonneg dx i)
    rw [upper] at le
    exact mul_le_mul_of_nonneg_right le (pow_nonneg dx k)
  have cube_cap (F : Finset (ℕ×ℕ×ℕ)) (a b c : ℕ) :
      (∑v∈F,geometric 2 a v.1*geometric 5 b v.2.1*geometric 7 c v.2.2)≤
        ((2:ℝ)/(2-1))*(1/2)^a*(((5:ℝ)/(5-1))*(1/5)^b)*(((7:ℝ)/(7-1))*(1/7)^c) := by
    let N:=F.sup (fun v => max v.1 (max v.2.1 v.2.2))+1
    let G:=range N ×ˢ (range N ×ˢ range N)
    have inc : F⊆G := by
      rintro ⟨i,t,u⟩ hit
      have hi : max i (max t u)<N := Nat.lt_succ_of_le (le_sup (f:=fun v : ℕ×ℕ×ℕ => max v.1 (max v.2.1 v.2.2)) hit)
      change (i,t,u)∈range N ×ˢ (range N ×ˢ range N)
      simp only [mem_product,mem_range];omega
    have le:=sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ×ℕ×ℕ => geometric 2 a v.1*geometric 5 b v.2.1*geometric 7 c v.2.2)
      inc (fun v _ _ => mul_nonneg (mul_nonneg (geometric_nonneg ..) (geometric_nonneg ..)) (geometric_nonneg ..))
    apply le.trans
    have expand : (∑v∈G,geometric 2 a v.1*geometric 5 b v.2.1*geometric 7 c v.2.2)=
        (∑i∈range N,geometric 2 a i)*(∑t∈range N,geometric 5 b t)*(∑u∈range N,geometric 7 c u) := by
      dsimp [G];rw [sum_product]
      simp only [sum_product,←mul_sum,←sum_mul]
    rw [expand]
    exact mul_le_mul (mul_le_mul (geometric_cap 2 a N (by decide)) (geometric_cap 5 b N (by decide))
      (sum_nonneg (fun _ _ => geometric_nonneg ..)) (by positivity)) (geometric_cap 7 c N (by decide))
      (sum_nonneg (fun _ _ => geometric_nonneg ..)) (by positivity)
  have outside_cost (F : Finset (ℕ×ℕ×ℕ)) (z w : ℕ) (zl : 5≤z) (wl : 7≤w)
      (out : ∀v∈F,13≤v.1 ∨ 6≤v.2.1 ∨ 6≤v.2.2) :
      (∑v∈F,4/((2:ℝ)^(v.1+1)*(z:ℝ)^v.2.1*(w:ℝ)^v.2.2))≤1/500 := by
    let f (a b c : ℕ) (v : ℕ×ℕ×ℕ) := geometric 2 a v.1*geometric 5 b v.2.1*geometric 7 c v.2.2
    have major (v : ℕ×ℕ×ℕ) (h : v∈F) : 4/((2:ℝ)^(v.1+1)*(z:ℝ)^v.2.1*(w:ℝ)^v.2.2) ≤
        2*(f 13 0 0 v+f 0 6 0 v+f 0 0 6 v) := by
      have A : 0≤f 13 0 0 v := mul_nonneg (mul_nonneg (geometric_nonneg ..) (geometric_nonneg ..)) (geometric_nonneg ..)
      have B : 0≤f 0 6 0 v := mul_nonneg (mul_nonneg (geometric_nonneg ..) (geometric_nonneg ..)) (geometric_nonneg ..)
      have C : 0≤f 0 0 6 v := mul_nonneg (mul_nonneg (geometric_nonneg ..) (geometric_nonneg ..)) (geometric_nonneg ..)
      have d : (2:ℝ)^(v.1+1)*5^v.2.1*7^v.2.2 ≤ (2:ℝ)^(v.1+1)*(z:ℝ)^v.2.1*(w:ℝ)^v.2.2 := by
        gcongr <;> exact_mod_cast (by assumption : _)
      have bound : 4/((2:ℝ)^(v.1+1)*(z:ℝ)^v.2.1*(w:ℝ)^v.2.2) ≤ 2*f 0 0 0 v := by
        apply (div_le_div_of_nonneg_left (by norm_num) (by positivity) d).trans_eq
        dsimp [f,geometric];simp only [one_div,inv_pow,pow_succ];field_simp;ring
      apply bound.trans
      rcases out v h with a|b|c
      · have eq : f 13 0 0 v=f 0 0 0 v := by simp [f,geometric,a]
        linarith
      · have eq : f 0 6 0 v=f 0 0 0 v := by simp [f,geometric,b]
        linarith
      · have eq : f 0 0 6 v=f 0 0 0 v := by simp [f,geometric,c]
        linarith
    have le:=sum_le_sum major
    simp only [←mul_sum,sum_add_distrib] at le
    have A:=cube_cap F 13 0 0
    have B:=cube_cap F 0 6 0
    have C:=cube_cap F 0 0 6
    change (∑v∈F,f 13 0 0 v)≤_ at A
    change (∑v∈F,f 0 6 0 v)≤_ at B
    change (∑v∈F,f 0 0 6 v)≤_ at C
    norm_num at A B C
    linarith
  have leaf_encoding {z w : ℕ} {X : Finset ℕ}
      (C : ExceptionalGraph X {z,w}) (zl : 5≤z) (ord : z<w) (b : ℕ) (mem : b∈basal X) :
      ∃i t u : ℕ,b+1=smoothValue z w (i+1) t u := by
    let y:=b+1
    have inc : y.primeFactors⊆{2,z,w} := leaf_smooth C mem
    have pos : y≠0 := Nat.succ_ne_zero b
    have prod : (∏q∈({2,z,w}:Finset ℕ),q^y.factorization q)=y := by
      apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization pos).symm
      apply (prod_subset inc _).symm
      intro q _ out
      have zero : y.factorization q=0 := by
        simpa only [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] using out
      simp [zero]
    have z2 : 2≠z := by omega
    have w2 : 2≠w := by omega
    have zw:=ord.ne
    simp [z2,w2,zw] at prod
    have two : 2∣y := even_iff_two_dvd.mp (C.1 b (mem_filter.mp mem).1).2.add_one
    have epos := Nat.prime_two.factorization_pos_of_dvd pos two
    refine ⟨y.factorization 2-1,y.factorization z,y.factorization w,?_⟩
    change y=2^(y.factorization 2-1+1)*z^y.factorization z*w^y.factorization w
    rw [Nat.sub_add_cancel epos]
    simpa [mul_assoc] using prod.symm
  have bounded_leaf_fee {z w : ℕ} {X : Finset ℕ} (C : ExceptionalGraph X {z,w})
      (zl : 5≤z) (wl : 7≤w) (ord : z<w) (zp : z.Prime) (wp : w.Prime)
      (noZ : z∉X) (noW : w∉X) (res : ∀p∈X,3<p ∧ p%6=1) :
      (∑p∈basal X,leafFee p)+1/(z:ℝ)^2+1/(w:ℝ)^2 ≤ 681/1000 := by
    classical
    let L:=basal X
    have encode (b : ℕ) (h : b∈L) : ∃v : ℕ×ℕ×ℕ,
        b+1=smoothValue z w (v.1+1) v.2.1 v.2.2 := by
      obtain ⟨i,t,u,eq⟩:=leaf_encoding C zl ord b h
      exact ⟨(i,t,u),eq⟩
    let index (b : ℕ) : ℕ×ℕ×ℕ := if h : b∈L then (encode b h).choose else (0,0,0)
    have form (b : ℕ) (bm : b∈L) : b+1=smoothValue z w ((index b).1+1) (index b).2.1 (index b).2.2 := by
      simpa only [index,dif_pos bm] using (encode b bm).choose_spec
    let value (v : ℕ×ℕ×ℕ) := smoothValue z w (v.1+1) v.2.1 v.2.2
    let full:=L.image index
    let grid:=range 13 ×ˢ (range 6 ×ˢ range 6)
    let small:=full∩grid
    let large:=full\small
    let Z:=min z 31
    let W:=min w 31
    have inj : Set.InjOn index L := by
      intro b bm c cm e
      have b' : b+1=value (index b) := form b bm
      have c' : c+1=value (index c) := form c cm
      rw [e,←c'] at b';omega
    have origin {v : ℕ×ℕ×ℕ} (m : v∈full) : ∃b∈L,value v=b+1 := by
      obtain ⟨b,bm,rfl⟩:=mem_image.mp m
      exact ⟨b,bm,(form b bm).symm⟩
    have exact_sum : (∑p∈L,leafFee p)=∑v∈full,leafFee (value v-1) := by
      dsimp [full];rw [sum_image inj]
      apply sum_congr rfl
      intro b bm
      change leafFee b=leafFee (smoothValue z w ((index b).1+1) (index b).2.1 (index b).2.2-1)
      rw [←form b bm,Nat.add_one_sub_one]
    let fee (v : ℕ×ℕ×ℕ) := cost Z W v.1 v.2.1 v.2.2
    have small_bound : (∑v∈small,leafFee (value v-1)) ≤ (box Z W:ℝ)/1000000 := by
      have each (v : ℕ×ℕ×ℕ) (m : v∈small) : leafFee (value v-1)≤(fee v:ℝ)/1000000 := by
        obtain ⟨b,bm,eq⟩:=origin (mem_inter.mp m).1
        rw [eq,Nat.add_one_sub_one]
        have bx:=(mem_filter.mp bm).1
        exact cost_bound zl (by omega) (C.1 b bx).1 (res b bx).1 (res b bx).2
          (fun h => noZ (h ▸ bx)) (fun h => noW (h ▸ bx)) eq.symm
      have eq : (∑v∈grid,fee v)=box Z W := by
        dsimp [grid,box,fee];simp only [sum_product]
      calc
        _ ≤ ∑v∈small,(fee v:ℝ)/1000000 := sum_le_sum each
        _ = (∑v∈small,fee v:ℕ)/ (1000000:ℝ) := by push_cast;rw [sum_div]
        _ ≤ (∑v∈grid,fee v:ℕ)/ (1000000:ℝ) := by
          have le : (∑v∈small,fee v)≤∑v∈grid,fee v := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => Nat.zero_le _)
          exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by norm_num)
        _ = _ := by rw [eq]
    have large_bound : (∑v∈large,leafFee (value v-1))≤1/500 := by
      have lower (v : ℕ×ℕ×ℕ) (m : v∈large) :
          leafFee (value v-1)≤4/((2:ℝ)^(v.1+1)*(z:ℝ)^v.2.1*(w:ℝ)^v.2.2) := by
        obtain ⟨b,bm,eq⟩:=origin (Finset.mem_sdiff.mp m).1
        rw [eq,Nat.add_one_sub_one]
        have real_eq : (2:ℝ)^(v.1+1)*(z:ℝ)^v.2.1*(w:ℝ)^v.2.2=b+1 := by exact_mod_cast eq
        rw [real_eq]
        have bp : (3:ℝ)<b := by exact_mod_cast (res b (mem_filter.mp bm).1).1
        have one : 1/(b:ℝ)≤2/(b+1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
        have two : 1/((b:ℝ)-1)≤2/(b+1) := (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
        unfold leafFee
        calc _ ≤ 2/(b+1:ℝ)+2/(b+1:ℝ) := add_le_add one two
             _ = _ := by ring
      apply (sum_le_sum lower).trans (outside_cost large z w zl wl _)
      intro v m
      obtain ⟨fm,no⟩:=Finset.mem_sdiff.mp m
      have ng : v∉grid := fun g => no (mem_inter.mpr ⟨fm,g⟩)
      simp only [grid,mem_product,mem_range] at ng
      omega
    have zwl : Z<W ∨ Z=31 ∧ W=31 := by dsimp [Z,W];omega
    have cap:=checked_pairs Z W (clipped_choice zp zl) (clipped_choice wp (by omega)) zwl
    have cap' : (box Z W:ℝ)+(unit (Z^2):ℝ)+(unit (W^2):ℝ)≤679000 := by exact_mod_cast cap
    have base_charge (x : ℕ) (xl : 5≤x) :
        1/(x:ℝ)^2 ≤ (unit ((min x 31)^2):ℝ)/1000000 := by
      let y:=min x 31
      have yp : 0<y := lt_min (by omega) (by decide)
      have le : y^2≤x^2 := Nat.pow_le_pow_left (min_le_left ..) _
      have bound:=unit_major (v:=y^2) (pow_pos yp _)
      rw [Nat.cast_pow] at bound
      exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le)).trans bound
    have su : small⊆full:=inter_subset_left
    have split:=sum_sdiff (f:=fun v => leafFee (value v-1)) su
    change (∑v∈large,leafFee (value v-1))+(∑v∈small,leafFee (value v-1))=_ at split
    change (∑p∈L,leafFee p)+1/(z:ℝ)^2+1/(w:ℝ)^2 ≤ _
    have cz : 1/(z:ℝ)^2 ≤ (unit (Z^2):ℝ)/1000000 := base_charge z zl
    have cw : 1/(w:ℝ)^2 ≤ (unit (W^2):ℝ)/1000000 := base_charge w (by omega)
    rw [exact_sum,←split]
    linarith
  have G : ExceptionalGraph X {z,w} := ⟨pr,by
    intro q h
    rcases mem_insert.mp h with rfl|m
    · exact zp
    · exact (mem_singleton.mp m) ▸ wp,closed,unique⟩
  linarith only [leaf_mass_bound G,bounded_leaf_fee G zl wl ord zp wp noZ noW res]

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem atLeastThreeOddSquares {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n)
    (E : Finset ℕ) (spec : ∀p,p∈E ↔ p.Prime ∧ p≠2 ∧ p^2∣n) : 3≤E.card := by
  classical
  let ExceptionalGraph (X E : Finset ℕ) : Prop :=
    (∀p∈X,p.Prime ∧ Odd p) ∧ (∀q∈E,q.Prime) ∧
    (∀q,q.Prime → q≠2 → q∉E → ∀p∈X,q∣p+1 → q∈X) ∧
    (∀q∈X,∀p∈X,∀r∈X,q∣p+1 → q∣r+1 → p=r)
  let simple (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
  let abundance (P : Finset ℕ) : ℝ := ∏p∈P,(1+(p:ℝ)⁻¹)
  let atomN (p : ℕ) : ℝ := 1+(p:ℝ)⁻¹
  have atomN_pos (p : ℕ) : 0<atomN p := by dsimp [atomN];positivity
  let repeated (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).filter (fun p => 2≤n.factorization p)
  have repeated_spec {n : ℕ} (hn : n≠0) (p : ℕ) :
      p∈repeated n ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
    constructor
    · rintro h
      obtain ⟨om,e⟩:=mem_filter.mp h
      obtain ⟨ne,pm⟩:=mem_erase.mp om
      have pr:=Nat.prime_of_mem_primeFactors pm
      exact ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn).mpr e⟩
    · rintro ⟨pr,ne,sq⟩
      have hi:=(pr.pow_dvd_iff_le_factorization hn).mp sq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn⟩⟩,hi⟩
  have simple_data {n p : ℕ} (h : p∈simple n) :
      p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨m,e⟩:=mem_filter.mp h
    exact ⟨(mem_erase.mp m).2,(mem_erase.mp m).1,e⟩
  have simple_base_graph {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      ExceptionalGraph (simple n) (repeated n) ∧ ∀c∈simple n,∀p∈simple n,¬c*c∣p+1 := by
    have order (c : ℕ) (cm : c∈simple n) :
        (∑p∈n.primeFactors,(1+p^n.factorization p).factorization c)=1 := by
      obtain ⟨_,c2,ce⟩:=simple_data cm
      rw [←Nat.factorization_prod_apply (fun p _ => by positivity),prod_eq_two_mul hn,
        Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
        Finsupp.single_apply,if_neg (Ne.symm c2),zero_add,ce]
    have term {p c : ℕ} (hp : p∈simple n) :
        (1+p^n.factorization p).factorization c=(p+1).factorization c := by
      rw [(simple_data hp).2.2,pow_one,add_comm]
    have succdiv {p : ℕ} (hp : p∈simple n) : p+1∣2*n := by
      rw [←prod_eq_two_mul hn]
      have dv:=Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) (simple_data hp).1
      simpa only [(simple_data hp).2.2,pow_one,Nat.add_comm 1 p] using dv
    refine ⟨⟨fun p m => ?_,fun q m => ((repeated_spec hn.2.ne' q).mp m).1,?_,?_⟩,?_⟩
    · obtain ⟨pm,p2,_⟩:=simple_data m
      have pr:=Nat.prime_of_mem_primeFactors pm
      exact ⟨pr,pr.odd_of_ne_two p2⟩
    · intro q qp q2 qc p pm dv
      have qn:= (qp.odd_of_ne_two q2).coprime_two_left.symm.dvd_of_dvd_mul_left (dv.trans (succdiv pm))
      have mem:=Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
      have val:=qp.factorization_pos_of_dvd hn.2.ne' qn
      have no : ¬2≤n.factorization q := fun h => qc (mem_filter.mpr ⟨mem_erase.mpr ⟨q2,mem⟩,h⟩)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨q2,mem⟩,by omega⟩
    · intro c cm p pm q qm cp cq
      by_contra ne
      have sub : ({p,q}:Finset ℕ)⊆n.primeFactors := by simp [insert_subset_iff,(simple_data pm).1,(simple_data qm).1]
      let f:=fun p : ℕ => (1+p^n.factorization p).factorization c
      have le:=sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
      simp [ne,f,order c cm,term pm,term qm] at le
      have pr:=Nat.prime_of_mem_primeFactors (simple_data cm).1
      have a : 0<(p+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) cp
      have b : 0<(q+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) cq
      omega
    · intro c cm p pm dvd
      have pr:=Nat.prime_of_mem_primeFactors (simple_data cm).1
      have two : 2≤(p+1).factorization c := (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (show c^2∣p+1 by simpa [pow_two] using dvd)
      have le:=single_le_sum (f:=fun q : ℕ => (1+q^n.factorization q).factorization c)
        (fun _ _ => Nat.zero_le _) (simple_data pm).1
      rw [term pm,order c cm] at le
      omega
  have split_abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      abundance (simple n)*(∏q∈repeated n,atomN (q^n.factorization q))=2/(1+((2:ℝ)⁻¹)^n.factorization 2) := by
    let f (q : ℕ):=atomN (q^n.factorization q)
    have n0:=hn.2.ne'
    have all : (∏p∈n.primeFactors,f p)=2 := by
      have num : (∏p∈n.primeFactors,(1+(p:ℝ)^n.factorization p))=2*n := by exact_mod_cast prod_eq_two_mul hn
      have den : (∏p∈n.primeFactors,(p:ℝ)^n.factorization p)=n := by exact_mod_cast prod_primeFactors_pow_self n0
      have each (p : ℕ) (mp : p∈n.primeFactors) : f p=(1+(p:ℝ)^n.factorization p)/(p:ℝ)^n.factorization p := by
        have pos : (p:ℝ)^n.factorization p≠0 := pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors mp).ne_zero)
        simp only [f,atomN,Nat.cast_pow,add_div,div_self pos,one_div];ring
      rw [prod_congr rfl each,prod_div_distrib,num,den,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr n0)]
    have oddset : (n.primeFactors.erase 2)=simple n∪repeated n := by
      ext p
      simp only [simple,repeated,mem_union,mem_filter]
      constructor
      · intro m
        have pos : 0<n.factorization p := Finsupp.mem_support_iff.mp (show p∈n.factorization.support from mem_of_mem_erase m)
          |> Nat.pos_of_ne_zero
        by_cases one : n.factorization p=1
        · exact Or.inl ⟨m,one⟩
        · exact Or.inr ⟨m,by omega⟩
      · rintro (⟨m,_⟩|⟨m,_⟩) <;> exact m
    have sep : Disjoint (simple n) (repeated n) := by
      apply disjoint_left.mpr
      intro p a b
      have one:=(simple_data a).2.2
      have two:=(mem_filter.mp b).2
      omega
    have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,n0⟩
    rw [←mul_prod_erase _ _ two,oddset,prod_union sep] at all
    have simpleProd : (∏q∈simple n,f q)=abundance (simple n) := prod_congr rfl
      (fun q m => by simp [f,atomN,(simple_data m).2.2])
    rw [simpleProd] at all
    have p2 : f 2=1+((2:ℝ)⁻¹)^n.factorization 2 := by simp [f,atomN]
    rw [p2] at all
    apply (eq_div_iff (by positivity)).mpr
    exact (mul_comm ..).trans all
  have extend_bases {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n)
      (small : (repeated n).card≤2) :
      ∃z w : ℕ, z.Prime ∧ w.Prime ∧ 5≤z ∧ 7≤w ∧ z<w ∧ z∉simple n ∧ w∉simple n ∧
        repeated n⊆{z,w} := by
    have n0:=hn.2.ne'
    have props (p : ℕ) (m : p∈repeated n) : p.Prime ∧ 5≤p ∧ p∉simple n := by
      obtain ⟨pp,ne,sq⟩:=(repeated_spec n0 p).mp m
      have p3 : p≠3 := by rintro rfl; exact no3 ((dvd_pow_self 3 (by decide : 2≠0)).trans sq)
      have p5 : 5≤p := by
        by_contra! low
        interval_cases p <;> contradiction
      refine ⟨pp,p5,?_⟩
      intro h
      have a:=(mem_filter.mp h).2
      have b:=(mem_filter.mp m).2
      omega
    obtain ⟨a,na,ap⟩:=Nat.exists_infinite_primes (n+5)
    obtain ⟨b,ab,bp⟩:=Nat.exists_infinite_primes (a+1)
    let T:=insert a (insert b (repeated n))
    have inc : repeated n⊆T := fun _ m => mem_insert_of_mem (mem_insert_of_mem m)
    have aa : ({a,b}:Finset ℕ)⊆T:=by simp [T,insert_subset_iff]
    have atLeast : 2≤T.card := by
      have le:=card_le_card aa
      simpa [show a≠b by omega] using le
    obtain ⟨E,rep,sub,count⟩:=exists_subsuperset_card_eq inc small atLeast
    have bound (p : ℕ) (m : p∈E) : p.Prime ∧ 5≤p ∧ p∉simple n := by
      rcases mem_insert.mp (sub m) with e|m'
      · subst p
        refine ⟨ap,by omega,fun f => ?_⟩
        have le:=Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp f).1))
        omega
      rcases mem_insert.mp m' with e|m''
      · subst p
        refine ⟨bp,by omega,fun f => ?_⟩
        have le:=Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp f).1))
        omega
      exact props p m''
    obtain ⟨p,q,pq,same⟩:=card_eq_two.mp count
    have pm : p∈E := by simp [same]
    have qm : q∈E := by simp [same]
    have pp:=bound p pm
    have qp:=bound q qm
    have after {x y : ℕ} (x5 : 5≤x) (yp : y.Prime) (xy : x<y) : 7≤y := by
      by_contra! bad
      have eq : y=6 := by omega
      exact (by decide : ¬Nat.Prime 6) (eq ▸ yp)
    rcases lt_or_gt_of_ne pq with lt|gt
    · exact ⟨p,q,pp.1,qp.1,pp.2.1,after pp.2.1 qp.1 lt,lt,pp.2.2,qp.2.2,same ▸ rep⟩
    · exact ⟨q,p,qp.1,pp.1,qp.2.1,after qp.2.1 pp.1 gt,gt,qp.2.2,pp.2.2,by simpa [same,pair_comm] using rep⟩
  have no_three_pair {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n)
      (dy : 10≤n.factorization 2) : 3≤(repeated n).card := by
    classical
    by_contra! few
    obtain ⟨z,w,zp,wp,zl,wl,zw,zn,wn,sub⟩:=extend_bases hn no3 (by omega)
    let X:=simple n
    have graph:=(simple_base_graph hn).1
    have G : ExceptionalGraph X {z,w} := ⟨graph.1,by
      intro q qm;rcases mem_insert.mp qm with rfl|m;exact zp
      exact (mem_singleton.mp m) ▸ wp,
      fun q qp q2 qe => graph.2.2.1 q qp q2 (fun m => qe (sub m)),graph.2.2.2⟩
    have res (p : ℕ) (m : p∈X) : 3<p ∧ p%6=1 := by
      obtain ⟨erase,e⟩:=mem_filter.mp m
      obtain ⟨p2,pm⟩:=mem_erase.mp erase
      have pp:=Nat.prime_of_mem_primeFactors pm
      have notp : ¬3∣p := fun d => no3 (d.trans (Nat.dvd_of_mem_primeFactors pm))
      have dv : p+1∣2*n := by
        rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
        have h:=Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) pm
        simpa only [e,pow_one,Nat.add_comm 1 p] using h
      have notq : ¬3∣p+1 := fun d => no3 ((Nat.Prime.dvd_mul Nat.prime_three).mp (d.trans dv)
        |>.resolve_left (by decide))
      obtain ⟨j,odd⟩:=pp.odd_of_ne_two p2
      have pos:=pp.two_le
      have rem3 : p%6%3=p%3 := Nat.mod_mod_of_dvd _ (by decide : 3∣6)
      have rem2 : p%6%2=p%2 := Nat.mod_mod_of_dvd _ (by decide : 2∣6)
      have rem:=Nat.mod_lt p (by decide : 0<6)
      have one3 : p%3=1 := by omega
      have one2 : p%2=1 := by omega
      constructor
      · omega
      · have solve (r : ℕ) (hr : r<6) (h2 : r%2=1) (h3 : r%3=1) : r=1 := by
          interval_cases r <;> omega
        exact solve _ rem (rem2.trans one2) (rem3.trans one3)
    have fees:=twoBaseReciprocalBound G.1 G.2.2.1 G.2.2.2 zl wl zw zp wp zn wn res
    have ord := split_abundance hn
    have nz : abundance X≠0 := by unfold abundance; positivity
    have dyadic_eq : 1+((2:ℝ)⁻¹)^n.factorization 2=atomN (2^n.factorization 2) := by simp [atomN]
    have all : abundance X*(∏q∈repeated n,atomN (q^n.factorization q))*atomN (2^n.factorization 2)=2 :=
      (eq_div_iff (atomN_pos _).ne').mp (dyadic_eq ▸ ord)
    have logs:=congrArg Real.log all
    rw [Real.log_mul (mul_ne_zero nz (prod_ne_zero_iff.mpr (fun _ _ => (atomN_pos _).ne'))) (atomN_pos _).ne',
      Real.log_mul nz (prod_ne_zero_iff.mpr (fun _ _ => (atomN_pos _).ne')),
      Real.log_prod (s:=repeated n) (f:=fun q => atomN (q^n.factorization q)) (fun _ _ => (atomN_pos _).ne')] at logs
    have one (p : ℕ) : Real.log (atomN p)≤1/(p:ℝ) := by
      simpa [atomN,one_div] using Real.log_le_sub_one_of_pos (atomN_pos p)
    have sx : Real.log (abundance X)≤∑p∈X,1/(p:ℝ) := by
      unfold abundance;rw [Real.log_prod (fun p _ => by positivity)]
      exact sum_le_sum (fun p _ => one p)
    have ex : (∑q∈repeated n,Real.log (atomN (q^n.factorization q)))≤1/(z:ℝ)^2+1/(w:ℝ)^2 := by
      calc
        _ ≤ ∑q∈repeated n,(1/(q:ℝ)^2) := sum_le_sum (fun q qm => by
          have exp:=(mem_filter.mp qm).2
          have pr:=graph.2.1 q qm
          have bnd : (q:ℝ)^2≤(q:ℝ)^n.factorization q := pow_le_pow_right₀ (by exact_mod_cast pr.one_lt.le) exp
          apply (one _).trans;rw [Nat.cast_pow];exact one_div_le_one_div_of_le (by positivity [pr.pos]) bnd)
        _ ≤ ∑q∈({z,w}:Finset ℕ),(1/(q:ℝ)^2) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
        _ = _ := by simp [zw.ne]
    have dt : Real.log (atomN (2^n.factorization 2))≤1/1024 := by
      apply (one _).trans
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact one_div_le_one_div_of_le (by norm_num) (show 1024≤(2:ℝ)^n.factorization 2 from
        (show (1024:ℝ)=2^10 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) dy)
    linarith [Real.log_two_gt_d9]
  have high:=(OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.valuation_and_size_lower_bounds hn no3).1
  rw [←Nat.factorization_def n Nat.prime_two] at high
  have shape : E=repeated n := by ext p;exact (spec p).trans (repeated_spec hn.2.ne' p).symm
  rw [shape];exact no_three_pair hn no3 (by omega)

theorem common_gap {ι : Type*} (I : Finset ι) {δ : ι→ℝ} (pos : ∀i∈I,0<δ i) :
    ∃ε : ℝ,0<ε ∧ ∀i∈I,ε≤δ i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert a S ha ih =>
    obtain ⟨u,up,ub⟩:=ih (fun i h => pos i (mem_insert_of_mem h))
    refine ⟨min u (δ a),lt_min up (pos a (by simp)),?_⟩
    intro i h
    rcases mem_insert.mp h with rfl|h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (ub i h)

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem cutoff_one_path_gap (m N D : ℕ) (np : 0<N) (dp : 0<D) :
    ∃ε : ℝ, 0<ε ∧ ∀ (X : Finset ℕ) (r : ℕ) (p s : ℕ→ℕ),
      (∀i≤r,(p i).Prime ∧ Odd (p i)) →
      (∀i<r,0<s i) → (∀i<r,p (i+1)+1=2^(s i)*p i) →
      (range r).image (fun i => p (i+1))⊆X →
      (X\(range r).image (fun i => p (i+1))).card ≤ m →
      (∏x∈X,(1+(x:ℝ)⁻¹))<(N:ℝ)/D → (∏x∈X,(1+(x:ℝ)⁻¹))≤(N:ℝ)/D-ε := by
  classical
  let Path := {w : ℕ×(ℕ→ℕ)×(ℕ→ℕ) //
    (∀i≤w.1,(w.2.1 i).Prime ∧ Odd (w.2.1 i)) ∧
    (∀i<w.1,0<w.2.2 i) ∧
    (∀i<w.1,w.2.1 (i+1)+1=2^(w.2.2 i)*w.2.1 i)}
  let pathLen (w : Path) := w.val.1
  let value (w : Path) := w.val.2.1
  let shift (w : Path) := w.val.2.2
  have isPrime (w : Path) (i : ℕ) (hi : i≤pathLen w) : (value w i).Prime ∧ Odd (value w i) := w.property.1 i hi
  have positiveShift (w : Path) (i : ℕ) (hi : i<pathLen w) : 0<shift w i := w.property.2.1 i hi
  have successor (w : Path) (i : ℕ) (hi : i<pathLen w) : value w (i+1)+1=2^(shift w i)*value w i := w.property.2.2 i hi
  let elapsed (s : ℕ→ℕ) (i : ℕ) := ∑j∈range i,s j
  let pathTime (w : Path) (i : ℕ) : ℕ := elapsed (shift w) i
  have time_zero (w : Path) : (pathTime w) 0=0 := by simp [pathTime,elapsed]
  have time_succ (w : Path) (i : ℕ) : (pathTime w) (i+1)=(pathTime w) i+(shift w) i := Finset.sum_range_succ ..
  let pathNorm (w : Path) : ℝ := ((value w) (pathLen w):ℝ)/2^((pathTime w) (pathLen w))
  let pathWeight (w : Path) : ℝ := ((value w) 0:ℝ)/(pathNorm w)
  have norm_pos (w : Path) : 0<(pathNorm w) := div_pos
    (by exact_mod_cast ((isPrime w) _ le_rfl).1.pos) (by positivity)
  have atLeastTwo (w : Path) (i : ℕ) (hi : i<(pathLen w)) : 2≤2^((shift w) i) := by
    calc 2=2^1 := rfl
         _ ≤ _ := Nat.pow_le_pow_right (by decide) ((positiveShift w) i hi)
  have increasing (w : Path) (i : ℕ) (hi : i<(pathLen w)) : (value w) i<(value w) (i+1) := by
    have h:=(successor w) i hi
    have lo:=((isPrime w) i hi.le).1.two_le
    nlinarith only [Nat.mul_le_mul_right ((value w) i) ((atLeastTwo w) i hi),h,lo]
  have distinct_start (w : Path) (i : ℕ) : 0 < i → i≤(pathLen w) → (value w) 0≠(value w) i := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ hi
      have grow (j : ℕ) (h : j≤(pathLen w)) : (value w) 0≤(value w) j := by
        induction j with
        | zero => rfl
        | succ j ih => exact (ih (by omega)).trans ((increasing w) j (by omega)).le
      exact ((grow i (by omega)).trans_lt ((increasing w) i (by omega))).ne
  let pathTail (w : Path) (i : ℕ) : ℝ := (value w) i-2^((pathTime w) i)*(pathNorm w)
  have tail_last (w : Path) : (pathTail w) (pathLen w)=0 := by
    dsimp [pathTail,pathNorm];field_simp;ring
  have tail_step (w : Path) (i : ℕ) (hi : i<(pathLen w)) :
      (2:ℝ)^((shift w) i)*(pathTail w) i=(pathTail w) (i+1)+1 := by
    have h:=congrArg (Nat.cast : ℕ→ℝ) ((successor w) i hi)
    push_cast at h
    dsimp [pathTail];rw [(time_succ w),pow_add]
    linear_combination -h
  have tail_bounds (w : Path) (i : ℕ) (hi : i≤(pathLen w)) : 0≤(pathTail w) i ∧ (pathTail w) i≤1 := by
    refine Nat.decreasingInduction (motive:=fun j _ => 0≤(pathTail w) j ∧ (pathTail w) j≤1) ?_ ?_ hi
    · intro j hj ih
      have h:=(tail_step w) j hj
      have t : (2:ℝ)≤2^((shift w) j) := by exact_mod_cast (atLeastTwo w) j hj
      have p : (0:ℝ)<2^((shift w) j) := by positivity
      exact ⟨nonneg_of_mul_nonneg_right (h ▸ (by linarith : 0≤(pathTail w) (j+1)+1)) p,
        by by_contra! bad;nlinarith only [mul_le_mul_of_nonneg_right t (by linarith : 0≤(pathTail w) j),ih.2,h,bad]⟩
    · simp [tail_last]
  have weight_bounds (w : Path) : 1≤(pathWeight w) ∧ (pathWeight w)≤1+1/(((value w) 0:ℝ)-1) := by
    have t:=(tail_bounds w) 0 (Nat.zero_le _)
    dsimp only [pathTail] at t
    rw [time_zero,pow_zero,one_mul] at t
    have n:=(norm_pos w)
    have p : (2:ℝ)≤(value w) 0 := by exact_mod_cast ((isPrime w) 0 (Nat.zero_le _)).1.two_le
    unfold pathWeight
    constructor
    · apply (le_div_iff₀ n).mpr;linarith [t.1]
    · have p1 : 0 < ((value w) 0:ℝ)-1 := by linarith
      calc
        _ ≤ ((value w) 0:ℝ)/(((value w) 0:ℝ)-1) := div_le_div_of_nonneg_left (by positivity) p1 (by linarith [t.2])
        _ = _ := by field_simp [p1.ne'];ring
  let horizon (B q : ℕ) := (4*B)*((B+1)*q)
  have nat_pow_le {x u : ℕ} (h : x≤u) : (2:ℝ)^x≤2^u := pow_le_pow_right₀ (by norm_num) h
  have norm_gap (w : Path) {A B : ℕ} (ha : Even A) (hb : Odd B) :
      1/((2:ℝ)*2^(horizon B ((value w) 0))) ≤ |(B:ℝ)*(pathNorm w)-A| := by
    by_contra! near
    let K := (B+1)*(value w) 0
    let H := horizon B ((value w) 0)
    let er : ℝ := (B:ℝ)*(pathNorm w)-A
    let D (i : ℕ) : ℤ := (B:ℤ)*(value w) i-(A:ℤ)*2^((pathTime w) i)
    have bsign : 0<B := by obtain ⟨v,hv⟩:=hb;omega
    have oddD (i : ℕ) (hi : i≤(pathLen w)) : Odd (D i) := by
      obtain ⟨v,hv⟩:= hb.mul ((isPrime w) i hi).2
      obtain ⟨a,aa⟩:= ha
      have hw : (B:ℤ)*(value w) i=2*(v:ℤ)+1 := by exact_mod_cast hv
      have ha' : (A:ℤ)=(a:ℤ)+a := by exact_mod_cast aa
      refine ⟨(v:ℤ)-a*2^((pathTime w) i),?_⟩
      dsimp [D];rw [hw,ha'];ring
    have diff (i : ℕ) : (D i:ℝ)=(B:ℝ)*(pathTail w) i+2^((pathTime w) i)*er := by
      dsimp [D,pathTail,er];push_cast;ring
    have tiny (i : ℕ) (hi : (pathTime w) i≤H) : |(2:ℝ)^((pathTime w) i)*er|<1/2 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0≤(2:ℝ)^((pathTime w) i))]
      have ne : |er|<1/((2:ℝ)*2^H) := near
      have ppos : (0:ℝ)<2*2^H := by positivity
      have m:=(lt_div_iff₀ ppos).mp ne
      nlinarith only [mul_le_mul_of_nonneg_right (nat_pow_le hi) (abs_nonneg er),m]
    have rangeD (i : ℕ) (hi : i≤(pathLen w)) (ht : (pathTime w) i≤H) : 1≤D i ∧ D i≤B := by
      have h := abs_lt.mp (tiny i ht)
      have t := (tail_bounds w) i hi
      have r := diff i
      have neg : (-1:ℝ)<D i := by nlinarith only [r,h.1,mul_nonneg (Nat.cast_nonneg B) t.1]
      have pos : (D i:ℝ)<(B:ℝ)+1 := by
        nlinarith only [r,h.2,mul_le_mul_of_nonneg_left t.2 (Nat.cast_nonneg B : (0:ℝ)≤B)]
      have lo : (-1:ℤ)<D i := by exact_mod_cast neg
      have hi' : D i<(B:ℤ)+1 := by exact_mod_cast pos
      obtain ⟨v,hv⟩:=oddD i hi
      omega
    have small_step (i : ℕ) (hi : i<(pathLen w)) (ht : (pathTime w) i≤H) : (shift w) i≤4*B := by
      have rd:=rangeD i hi.le ht
      have low : (1:ℝ)≤D i := by exact_mod_cast rd.1
      have t:=abs_lt.mp (tiny i ht)
      have δ : (1:ℝ)/2<(B:ℝ)*(pathTail w) i := by linarith [diff i,t.2]
      have cap : (2:ℝ)^((shift w) i)*(pathTail w) i≤2 := by rw [(tail_step w) i hi];linarith [((tail_bounds w) (i+1) (by omega)).2]
      have r : (2:ℝ)^((shift w) i)≤4*B := by
        nlinarith only [mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg B : (0:ℝ)≤B),
          mul_le_mul_of_nonneg_left δ.le (show (0:ℝ)≤2^((shift w) i) by positivity)]
      have np : 2^((shift w) i)≤4*B := by exact_mod_cast r
      exact (Nat.le_of_lt Nat.lt_two_pow_self).trans np
    have times (i : ℕ) : i≤(pathLen w) → i≤K → (pathTime w) i≤(4*B)*i := by
      induction i with
      | zero => simp [time_zero]
      | succ i ih =>
        intro len cap
        have ti:=ih (by omega) (by omega)
        have small : (pathTime w) i≤H := ti.trans (Nat.mul_le_mul_left _ (by omega : i≤K))
        rw [(time_succ w),Nat.mul_succ]
        exact Nat.add_le_add ti (small_step i (by omega) small)
    have all (i : ℕ) (l : i≤(pathLen w)) (k : i≤K) : (pathTime w) i≤H :=
      (times i l k).trans (Nat.mul_le_mul_left _ k)
    have len : (pathLen w)<K := by
      by_contra! bad
      let d (i : ℕ) := (D i).toNat
      have dn (i : ℕ) (hi : i≤K) : (d i:ℤ)=D i := Int.toNat_of_nonneg
        (by have := (rangeD i (hi.trans bad) (all i (hi.trans bad) hi)).1;omega)
      have od (i : ℕ) (hi : i≤K) : Odd (d i) := by
        have := oddD i (hi.trans bad)
        rw [←dn i hi] at this
        exact_mod_cast this
      have bound (i : ℕ) (hi : i≤K) : d i≤B := by
        have h:= (rangeD i (hi.trans bad) (all i (hi.trans bad) hi)).2
        rw [←dn i hi] at h
        exact_mod_cast h
      have step (i : ℕ) (hi : i<K) : d (i+1)+B=2^((shift w) i)*d i := by
        zify
        rw [dn (i+1) (by omega),dn i hi.le]
        have h := congrArg (Nat.cast : ℕ→ℤ) ((successor w) i (by omega))
        push_cast at h
        dsimp [D];rw [(time_succ w),pow_add]
        linear_combination (B:ℤ)*h
      have p2 : (value w) 0≠2 := by obtain ⟨v,hv⟩:=((isPrime w) 0 (by omega)).2;omega
      have fin:=state_bound (fun i h => ((isPrime w) i (h.trans bad)).1) p2
        (fun i hi h => (distinct_start w) i hi (h.trans bad)) od bound
        (fun i hi => (successor w) i (hi.trans_le bad)) step
      dsimp [K] at fin
      omega
    have good := all (pathLen w) le_rfl len.le
    have lo:= (rangeD (pathLen w) le_rfl good).1
    have real : (1:ℝ)≤D (pathLen w) := by exact_mod_cast lo
    rw [diff (pathLen w),(tail_last w),mul_zero,zero_add] at real
    linarith [(abs_lt.mp (tiny (pathLen w) good)).2]
  let pathMasses : Set ℝ := closure (Set.range pathWeight)
  have odds_excluded {N D : ℕ} (hN : Odd N) (hD : Even D) (Dpos : 0<D) :
      (N:ℝ)/D ∉ pathMasses := by
    have dpos : (0:ℝ)<D := by exact_mod_cast Dpos
    by_cases order : N<D
    · have sub : pathMasses⊆Set.Ici (1:ℝ) := closure_minimal (by rintro _ ⟨w,rfl⟩;exact (weight_bounds w).1) isClosed_Ici
      intro h
      have hn : (N:ℝ)<D := by exact_mod_cast order
      exact (not_lt_of_ge (sub h)) ((div_lt_one dpos).mpr hn)
    have nd : D+1≤N := by obtain ⟨u,hu⟩:=hN;obtain ⟨v,hv⟩:=hD;omega
    let C:=D+2
    let T:ℝ:=1+1/(D+1:ℝ)
    let E:ℝ:=1/(2*2^(horizon N C))
    have cl : pathMasses⊆Set.Iic T ∪ {x : ℝ | E≤C*|(N:ℝ)-D*x|} := by
      apply closure_minimal _ (isClosed_Iic.union (isClosed_le continuous_const
        (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id)).abs)))
      rintro _ ⟨w,rfl⟩
      by_cases large : C≤(value w) 0
      · left
        have hp : (D:ℝ)+1≤((value w) 0:ℝ)-1 := by
          have := (show (D:ℝ)+2≤(value w) 0 by exact_mod_cast large)
          linarith
        exact (weight_bounds w).2.trans (by dsimp [T];gcongr)
      · right
        have hq : (value w) 0≤C := by omega
        have hor : horizon N ((value w) 0)≤horizon N C :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
        have ε : E ≤ 1/((2:ℝ)*2^(horizon N ((value w) 0))) := by
          dsimp [E]
          gcongr; norm_num
        have gap:=(norm_gap w) (hD.mul_right ((value w) 0)) hN
        have gw:=gap.trans (le_mul_of_one_le_right (abs_nonneg _) (weight_bounds w).1)
        have pos:=(norm_pos w)
        have id : ((N:ℝ)*(pathNorm w)-(D*(value w) 0:ℕ))*(pathWeight w) = ((value w) 0:ℝ)*(N-D*(pathWeight w)) := by
          unfold pathWeight;push_cast;field_simp
        rw [←abs_of_nonneg (zero_le_one.trans (weight_bounds w).1),←abs_mul,id,abs_mul,
          abs_of_nonneg (Nat.cast_nonneg _)] at gw
        change E≤(C:ℝ)*|(N:ℝ)-D*(pathWeight w)|
        exact (ε.trans gw).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hq : ((value w) 0:ℝ)≤(C:ℝ)) (abs_nonneg _))
    intro inside
    rcases cl inside with far|gap
    · change (N:ℝ)/D≤T at far
      have hn : (D:ℝ)+1≤N := by exact_mod_cast nd
      have hi : T<(N:ℝ)/D := by
        apply (lt_div_iff₀ dpos).mpr
        dsimp [T]
        have dp : (0:ℝ)<D+1 := by positivity
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right hn dp.le]
      exact far.not_gt hi
    · change E≤(C:ℝ)*|(N:ℝ)-D*(N/D)| at gap
      rw [mul_div_cancel₀ _ dpos.ne',sub_self,abs_zero,mul_zero] at gap
      exact (by dsimp [E];positivity : 0<E).not_ge gap
  let abundance (P : Finset ℕ) : ℝ := ∏p∈P,(1+(p:ℝ)⁻¹)
  let vertices (w : Path) : Finset ℕ := (range ((pathLen w)+1)).image (value w)
  let upperVertices (w : Path) : Finset ℕ := (range (pathLen w)).image (fun i => (value w) (i+1))
  have start_mem (w : Path) : (value w) 0∈(vertices w) := mem_image.mpr ⟨0,by simp,rfl⟩
  have vertices_eq (w : Path) : (vertices w)=insert ((value w) 0) (upperVertices w) := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      cases i with
      | zero => simp
      | succ i => exact mem_insert_of_mem (mem_image.mpr ⟨i,by simpa using hi,rfl⟩)
    · intro h
      rcases mem_insert.mp h with rfl|m
      · exact (start_mem w)
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp m
        exact mem_image.mpr ⟨i+1,by simpa using hi,rfl⟩
  have increase_on (w : Path) {i j : ℕ} (hi : i<j) (hj : j≤(pathLen w)) : (value w) i<(value w) j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have inc:=(increasing w) j (by omega)
      by_cases h : i=j
      · exact h ▸ inc
      · exact (ih (by omega) (by omega)).trans inc
  have upper_abundance (w : Path) : abundance (upperVertices w)=(pathWeight w) := by
    let f (i : ℕ) := (value w) (i+1)
    have hinj : Set.InjOn f (range (pathLen w)) := by
      intro i hi j hj eq
      have ci:=mem_range.mp hi
      have cj:=mem_range.mp hj
      rcases lt_trichotomy i j with h|h|h
      · exact False.elim (((increase_on w) (by omega : i+1 < j+1) (by omega)).ne eq)
      · exact h
      · exact False.elim (((increase_on w) (by omega : j+1 < i+1) (by omega)).ne eq.symm)
    have telescope (i : ℕ) (hi : i≤(pathLen w)) :
        (∏j∈range i,(1+((value w) (j+1):ℝ)⁻¹))*((value w) i)=2^((pathTime w) i)*((value w) 0) := by
      induction i with
      | zero => simp [time_zero]
      | succ i ih =>
        have pre:=ih (by omega)
        have pos : ((value w) (i+1):ℝ)≠0 := by exact_mod_cast ((isPrime w) _ hi).1.ne_zero
        have h:=congrArg (Nat.cast : ℕ→ℝ) ((successor w) i (by omega))
        push_cast at h
        rw [prod_range_succ,(time_succ w),pow_add]
        calc
          _ = (∏j∈range i,(1+((value w) (j+1):ℝ)⁻¹))*(((value w) (i+1):ℝ)+1) := by field_simp
          _ = _ := by rw [h];linear_combination (2:ℝ)^((shift w) i)*pre
    change (∏p∈(range (pathLen w)).image f,(1+(p:ℝ)⁻¹))=_
    rw [prod_image hinj]
    unfold pathWeight pathNorm
    field_simp
    apply (eq_div_iff (by exact_mod_cast ((isPrime w) (pathLen w) le_rfl).1.ne_zero)).mpr
    simpa [f,one_div,mul_comm] using telescope (pathLen w) le_rfl
  let drop (w : Path) (_hr : 0<pathLen w) : Path :=
    ⟨(pathLen w-1,fun i => value w (i+1),fun i => shift w (i+1)),
      fun i h => isPrime w _ (by omega),fun i h => positiveShift w _ (by omega),
      fun i h => successor w _ (by omega)⟩
  have upper_drop {w : Path} (hr : 0 < (pathLen w)) :
      (upperVertices w)=insert ((value w) 1) (upperVertices (drop w hr)) := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩:=mem_image.mp h
      cases i with
      | zero => simp
      | succ i =>
        refine mem_insert_of_mem (mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩)
        have := mem_range.mp hi
        change i<(pathLen w)-1
        omega
    · intro h
      rcases mem_insert.mp h with rfl|m
      · exact mem_image.mpr ⟨0,mem_range.mpr hr,rfl⟩
      · obtain ⟨i,hi,rfl⟩:=mem_image.mp m
        have t:=mem_range.mp hi
        change i<(pathLen w)-1 at t
        exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩
  have weight_drop {w : Path} (hr : 0 < (pathLen w)) :
      (pathWeight w)=(1+((value w) 1:ℝ)⁻¹)*(pathWeight (drop w hr)) := by
    have no : (value w) 1∉(upperVertices (drop w hr)) := by
      rintro h
      obtain ⟨i,hi,eq⟩:=mem_image.mp h
      have t:=mem_range.mp hi
      change i<(pathLen w)-1 at t
      exact ((increase_on w) (by omega : 1 < i+1+1) (by omega)).ne eq.symm
    rw [←(upper_abundance w),upper_drop hr,←upper_abundance (drop w hr)]
    exact Finset.prod_insert no
  have weight_le_first {w : Path} (hr : 0 < (pathLen w)) :
      (pathWeight w)≤1+2/(((value w) 1:ℝ)-1) := by
    have p : (2:ℝ)≤(value w) 1 := by exact_mod_cast ((isPrime w) _ hr).1.two_le
    have b:=(weight_bounds (drop w hr)).2
    change (pathWeight (drop w hr))≤1+1/(((value w) 1:ℝ)-1) at b
    rw [weight_drop hr]
    calc
      _ ≤ (1+((value w) 1:ℝ)⁻¹)*(1+1/(((value w) 1:ℝ)-1)) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by field_simp [show ((value w) 1:ℝ)≠0 by linarith,show ((value w) 1:ℝ)-1≠0 by linarith];ring
  have weight_empty {w : Path} (h : (pathLen w)=0) : (pathWeight w)=1 := by
    rw [←(upper_abundance w)]
    simp [upperVertices,h,abundance]
  let BelowGap (S : Set ℝ) (R : ℝ) : Prop := ∃ ε : ℝ, 0<ε ∧ ∀x∈S,x<R → x≤R-ε
  have gap_of_not_mem_closure {S : Set ℝ} {R : ℝ} (h : R∉closure S) : BelowGap S R := by
    obtain ⟨ε,ep,sub⟩:=Metric.isOpen_iff.mp (isClosed_closure (s:=S)).isOpen_compl R h
    refine ⟨ε,ep,fun x xs below => ?_⟩
    by_contra! close
    have inball : x∈Metric.ball R ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (by linarith)];linarith
    exact (sub inball) (subset_closure xs)
  have path_step {R : ℝ} (next : ∀p : ℕ,p.Prime → Odd p →
      BelowGap (Set.range pathWeight) (R/(1+(p:ℝ)⁻¹))) : BelowGap (Set.range pathWeight) R := by
    by_cases hi : 1<R
    · obtain ⟨C,large⟩:=exists_nat_gt (1+4/(R-1))
      let small:=(range C).filter (fun p => p.Prime ∧ Odd p)
      have pick (p : ℕ) : ∃ε : ℝ, 0<ε ∧ (p∈small → ∀y∈Set.range pathWeight,
          y<R/(1+(p:ℝ)⁻¹) → y≤R/(1+(p:ℝ)⁻¹)-ε) := by
        by_cases m : p∈small
        · obtain ⟨ε,pos,h⟩:=next p (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
          exact ⟨ε,pos,fun _ => h⟩
        · exact ⟨1,by norm_num,fun h => (m h).elim⟩
      choose δ hδ hb using pick
      obtain ⟨ε,pos,unif⟩:=common_gap small (fun p _ => hδ p)
      let gap:=min ((R-1)/2) ε
      refine ⟨gap,lt_min (by linarith) pos,?_⟩
      rintro x ⟨w,rfl⟩ lt
      have first : gap≤(R-1)/2 := min_le_left _ _
      by_cases empty : (pathLen w)=0
      · rw [weight_empty empty];linarith
      have hr : 0<(pathLen w) := Nat.pos_of_ne_zero empty
      let q:=(value w) 1
      by_cases big : C≤q
      · have qbig : 1+4/(R-1)<(q:ℝ) := large.trans_le (by exact_mod_cast big)
        have rp : 0<R-1 := by linarith
        have qp : (0:ℝ)<q-1 := by have := (div_pos (by norm_num : (0:ℝ)<4) rp);linarith
        have cut : 2/((q:ℝ)-1)≤(R-1)/2 := by
          apply (div_le_iff₀ qp).mpr
          have mul:= (div_lt_iff₀ rp).mp (by linarith : 4/(R-1)<q-1)
          linarith
        have lim := (weight_le_first (w:=w)) hr
        change (pathWeight w)≤1+2/((q:ℝ)-1) at lim
        linarith
      · have qs : q∈small := mem_filter.mpr ⟨mem_range.mpr (by omega),(isPrime w) 1 hr⟩
        let A:ℝ:=1+(q:ℝ)⁻¹
        have a1 : 1≤A := by dsimp [A];simp
        have a0 : 0<A := zero_lt_one.trans_le a1
        have split : (pathWeight w)=A*(pathWeight (drop w hr)):=(weight_drop (w:=w)) hr
        have yl : (pathWeight (drop w hr))<R/A := (lt_div_iff₀ a0).mpr (by rw [mul_comm,←split];exact lt)
        have yb:=hb q qs _ ⟨drop w hr,rfl⟩ yl
        change (pathWeight (drop w hr))≤R/A-δ q at yb
        have minus:=mul_le_mul_of_nonneg_left yb a0.le
        rw [mul_sub,mul_div_cancel₀ _ a0.ne',←split] at minus
        have gm : gap≤δ q := (min_le_right _ _).trans (unif q qs)
        have scale : δ q≤A*δ q := le_mul_of_one_le_left (hδ q).le a1
        linarith
    · refine ⟨1,by norm_num,?_⟩
      rintro _ ⟨w,rfl⟩ below
      linarith [(weight_bounds w).1]
  have path_rational_gap (N D : ℕ) (n0 : 0<N) (d0 : 0<D) :
      BelowGap (Set.range pathWeight) ((N:ℝ)/D) := by
    have step (k : ℕ) : ∀u D : ℕ,Odd u → 0<D →
        BelowGap (Set.range pathWeight) (((2^k*u:ℕ):ℝ)/D) := by
      induction k with
      | zero =>
        intro u D odd pos
        simp only [pow_zero,one_mul]
        apply path_step
        intro p prim podd
        have hD : Even (D*(p+1)) := (podd.add_one).mul_left D
        have no:=odds_excluded (odd.mul podd) hD (Nat.mul_pos pos (Nat.succ_pos p))
        have eq : (u:ℝ)/D/(1+(p:ℝ)⁻¹)=((u*p:ℕ):ℝ)/((D*(p+1):ℕ):ℝ) := by
          have p0 : (p:ℝ)≠0 := by exact_mod_cast prim.ne_zero
          push_cast;field_simp
        rw [eq];exact gap_of_not_mem_closure no
      | succ k ih =>
        intro u D odd pos
        apply path_step
        intro p prim podd
        obtain ⟨v,pv⟩:=podd
        have new:=ih (u*p) (D*(v+1)) (odd.mul ⟨v,pv⟩) (Nat.mul_pos pos (Nat.succ_pos v))
        have eq : (((2^(k+1)*u:ℕ):ℝ)/D)/(1+(p:ℝ)⁻¹)=((2^k*(u*p):ℕ):ℝ)/((D*(v+1):ℕ):ℝ) := by
          have p0 : (p:ℝ)≠0 := by exact_mod_cast prim.ne_zero
          have e : (p:ℝ)+1=2*(v+1:ℝ) := by exact_mod_cast (show p+1=2*(v+1) by omega)
          push_cast;field_simp;rw [e,pow_succ];ring
        rw [eq];exact new
    obtain ⟨k,u,odd,eq⟩:=Nat.exists_eq_two_pow_mul_odd n0.ne'
    exact eq ▸ step k u D odd d0
  let atomN (x : ℕ) : ℝ := 1+(x:ℝ)⁻¹
  have atomN_one_le (x : ℕ) : 1≤atomN x := by simp [atomN]
  have atomN_pos (x : ℕ) : 0<atomN x := zero_lt_one.trans_le (atomN_one_le x)
  let mixedMass : ℕ→Set ℝ := Nat.rec (Set.range pathWeight) (fun _ S => S * Set.range atomN)
  have mixed_ge_one {m : ℕ} {x : ℝ} (h : x∈mixedMass m) : 1≤x := by
    induction m generalizing x with
    | zero => obtain ⟨w,rfl⟩:=h;exact (weight_bounds w).1
    | succ m ih =>
      obtain ⟨y,yh,z,⟨n,rfl⟩,rfl⟩:=h
      exact one_le_mul_of_one_le_of_one_le (ih yh) (atomN_one_le n)
  have mixed_mono {j m : ℕ} (h : j ≤ m) : mixedMass j⊆mixedMass m := by
    induction h with
    | refl => rfl
    | step h ih =>
      intro x hx
      have h1 : (1:ℝ)∈Set.range atomN := ⟨0,by simp [atomN]⟩
      simpa [mixedMass] using Set.mul_mem_mul (ih hx) h1
  have product_mixed (w : Path) (F : Finset ℕ) : (pathWeight w)*abundance F∈mixedMass F.card := by
    induction F using Finset.induction_on with
    | empty => simp [abundance,mixedMass]
    | insert p F hp ih =>
      rw [card_insert_of_notMem hp]
      have hmem:=Set.mul_mem_mul ih (Set.mem_range_self p : atomN p∈Set.range atomN)
      simpa [mixedMass,abundance,atomN,prod_insert hp,mul_left_comm,mul_assoc,mul_comm] using hmem
  have mixed_rational_gap (m N D : ℕ) (n0 : 0<N) (d0 : 0<D) :
      BelowGap (mixedMass m) ((N:ℝ)/D) := by
    induction m generalizing N D with
    | zero => exact path_rational_gap N D n0 d0
    | succ m ih =>
      let R:ℝ:=(N:ℝ)/D
      have Rpos : 0<R := by dsimp [R];positivity
      obtain ⟨δ,δpos,hδ⟩:=ih N D n0 d0
      change ∀y∈mixedMass m,y<R → y≤R-δ at hδ
      obtain ⟨C,large⟩:=exists_nat_gt (2*R/δ)
      have each (p : ℕ) : BelowGap (mixedMass m) (R/atomN p) := by
        cases p with
        | zero => simpa [R,atomN] using ih N D n0 d0
        | succ n =>
          have np : ((n+1:ℕ):ℝ)≠0 := by positivity
          have eq : R/atomN (n+1)=((N*(n+1):ℕ):ℝ)/((D*(n+1+1):ℕ):ℝ) := by
            dsimp [R,atomN];push_cast at *;field_simp
          rw [eq];exact ih _ _ (by positivity) (by positivity)
      choose η ηpos bounds using each
      obtain ⟨ε,εpos,unif⟩:=common_gap (range C) (fun p _ => ηpos p)
      refine ⟨min ε (δ/2),lt_min εpos (by linarith),?_⟩
      rintro x ⟨y,yh,z,⟨p,rfl⟩,rfl⟩ lt
      change y*atomN p<R at lt
      change y*atomN p≤R-min ε (δ/2)
      have yp : 0<y := zero_lt_one.trans_le (mixed_ge_one yh)
      have yr : y<R := lt_of_le_of_lt (le_mul_of_one_le_right yp.le (atomN_one_le p)) lt
      by_cases hp : p<C
      · have hb:=bounds p y yh ((lt_div_iff₀ (atomN_pos p)).mpr lt)
        have scale:=mul_le_mul_of_nonneg_right hb (atomN_pos p).le
        rw [sub_mul,div_mul_cancel₀ _ (atomN_pos p).ne'] at scale
        have bigger:=le_mul_of_one_le_right (ηpos p).le (atomN_one_le p)
        have small: min ε (δ/2)≤η p := (min_le_left _ _).trans (unif p (mem_range.mpr hp))
        linarith
      · have lp : 2*R/δ<(p:ℝ) := large.trans_le (by exact_mod_cast (show C≤p by omega))
        have p0 : (0:ℝ)<p := (div_pos (by linarith) δpos).trans lp
        have yb:=hδ y yh yr
        have e : y/(p:ℝ)≤δ/2 := by
          apply (div_le_iff₀ p0).mpr
          linarith [(div_lt_iff₀ δpos).mp lp]
        have small : min ε (δ/2)≤δ/2 := min_le_right _ _
        dsimp [atomN];rw [mul_add,mul_one,←div_eq_mul_inv];linarith
  obtain ⟨ε,pos,gap⟩:=mixed_rational_gap m N D np dp
  refine ⟨ε,pos,fun X r p s pr sh edge sub count below => ?_⟩
  let w : Path:=⟨(r,p,s),pr,sh,edge⟩
  let F:=X\(upperVertices w)
  have su : (upperVertices w)⊆X:=sub
  have eq : (pathWeight w)*abundance F=abundance X := by rw [←(upper_abundance w),mul_comm];exact prod_sdiff su
  change abundance X≤(N:ℝ)/D-ε
  exact gap (abundance X) (eq ▸ mixed_mono count (product_mixed w F)) below

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem coherent_two_rays (S : Set ℕ) (T : ℕ→Finset ℕ)
    (cut : ∀k p,p∈T k ↔ p≤2^k ∧ p∈S)
    (pr : ∀p∈S,p.Prime ∧ Odd p)
    (unique : ∀p∈S,∀q∈S,∀r∈S,(∃s : ℕ,0<s ∧ q+1=2^s*p) → (∃s : ℕ,0<s ∧ r+1=2^s*p) → q=r)
    (K : ℕ) (bound : ∀k,((T k).filter (fun q => ∀p∈T k,¬∃s : ℕ,0<s ∧ q+1=2^s*p)).card≤K)
    (Q : ℚ) (qp : 0<Q) (lim : Tendsto (fun k => (∏p∈T k,(1+(p:ℝ)⁻¹))) atTop (𝓝 (Q:ℝ)))
    (below : ∀k,(∏p∈T k,(1+(p:ℝ)⁻¹))<(Q:ℝ)) :
    ∃u w : ℕ→ℕ, (∀i,u i∈S ∧ (∃s : ℕ,0<s ∧ u (i+1)+1=2^s*u i)) ∧
      (∀i,w i∈S ∧ (∃s : ℕ,0<s ∧ w (i+1)+1=2^s*w i)) ∧ Disjoint (Set.range u) (Set.range w) := by
  classical
  let abundance (X : Finset ℕ) : ℝ := ∏p∈X,(1+(p:ℝ)⁻¹)
  let link (p q : ℕ) : Prop := ∃s : ℕ, 0<s ∧ q+1=2^s*p
  let starts (X : Finset ℕ) : Finset ℕ := X.filter fun q => ∀p∈X,¬link p q
  have mem_starts {X : Finset ℕ} {q : ℕ} :
      q∈starts X ↔ q∈X ∧ ∀p∈X,¬link p q := by
    classical
    exact mem_filter
  have link_less {p q : ℕ} (p2 : 2≤p) (h : link p q) : p<q := by
    obtain ⟨s,hs,eq⟩:=h
    have big : 2≤2^s := by
      calc 2=2^1 := rfl
           _ ≤ _ := Nat.pow_le_pow_right (by decide) hs
    nlinarith only [Nat.mul_le_mul_right p big,eq,p2]
  let orbit (f : ℕ→ℕ) (x : ℕ) : Set ℕ := Set.range (fun i : ℕ => f^[i] x)
  have orbit_after_hit {f : ℕ→ℕ} {b c : ℕ} (meet : ¬Disjoint (orbit f b) (orbit f c)) :
      ((orbit f b)\(orbit f c)).Finite := by
    obtain ⟨p,⟨i,hit⟩,j,eq⟩:=Set.not_disjoint_iff.mp meet
    apply ((range i).finite_toSet.image (fun k : ℕ => f^[k] b)).subset
    rintro q ⟨⟨k,rfl⟩,notc⟩
    by_cases lt : k < i
    · exact ⟨k,mem_range.mpr lt,rfl⟩
    · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : i≤k)
      exfalso;apply notc
      refine ⟨j+t,?_⟩
      change f^[j+t] c=f^[i+t] b
      change f^[i] b=p at hit
      change f^[j] c=p at eq
      rw [Nat.add_comm j t,Nat.add_comm i t,Function.iterate_add_apply,Function.iterate_add_apply,hit,eq]
  have finite_orbit_dichotomy (S : Set ℕ) (L : Finset ℕ) (f : ℕ→ℕ)
      (cover : ∀p∈S,∃b∈L,p∈orbit f b) :
      (∃ b∈L,∃ c∈L,(orbit f b).Infinite ∧ (orbit f c).Infinite ∧ Disjoint (orbit f b) (orbit f c)) ∨
        S.Finite ∨ ∃b∈L,(orbit f b).Infinite ∧ (S\orbit f b).Finite := by
    classical
    by_cases many : ∃ b∈L,∃ c∈L,(orbit f b).Infinite ∧ (orbit f c).Infinite ∧ Disjoint (orbit f b) (orbit f c)
    · exact Or.inl many
    right
    by_cases some : ∃b∈L,(orbit f b).Infinite
    · right
      obtain ⟨b,bm,bi⟩:=some
      refine ⟨b,bm,bi,?_⟩
      have fin (c : ℕ) (cm : c∈L) : ((orbit f c)\(orbit f b)).Finite := by
        by_cases finite : (orbit f c).Finite
        · exact finite.subset Set.sdiff_subset
        exact orbit_after_hit (fun sep => many ⟨c,cm,b,bm,finite,bi,sep⟩)
      apply (L.finite_toSet.biUnion (fun c cm => fin c cm)).subset
      rintro p ⟨sp,notb⟩
      obtain ⟨c,cm,cp⟩:=cover p sp
      exact Set.mem_iUnion₂.mpr ⟨c,cm,cp,notb⟩
    · left
      have fin (b : ℕ) (bm : b∈L) : (orbit f b).Finite := by
        by_contra inf;exact some ⟨b,bm,inf⟩
      apply (L.finite_toSet.biUnion (fun b bm => fin b bm)).subset
      intro p sp
      obtain ⟨b,bm,bp⟩:=cover p sp
      exact Set.mem_iUnion₂.mpr ⟨b,bm,bp⟩
  have graph_orbits (S : Set ℕ) (R : ℕ→ℕ→Prop)
      (smaller : ∀{p q},p∈S → q∈S → R p q → p<q)
      (unique : ∀p∈S,∀q∈S,∀r∈S,R p q → R p r → q=r) :
      ∃f : ℕ→ℕ, (∀p∈S,f p∈S) ∧ (∀p∈S,f p=p ∨ R p (f p)) ∧
        ∀p∈S,∃b,b∈S ∧ (∀c∈S,¬R c b) ∧ p∈orbit f b := by
    classical
    let f (p : ℕ) := if h : ∃q∈S,R p q then h.choose else p
    have defn {p q : ℕ} (sp : p∈S) (sq : q∈S) (edge : R p q) : f p=q := by
      have h : ∃q∈S,R p q := ⟨q,sq,edge⟩
      dsimp only [f];rw [dif_pos h];exact unique p sp _ h.choose_spec.1 q sq h.choose_spec.2 edge
    have morph (p : ℕ) (sp : p∈S) : f p∈S ∧ (f p=p ∨ R p (f p)) := by
      dsimp only [f]
      split
      next h => exact ⟨h.choose_spec.1,Or.inr h.choose_spec.2⟩
      next => exact ⟨sp,Or.inl rfl⟩
    refine ⟨f,fun p h => (morph p h).1,fun p h => (morph p h).2,?_⟩
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro sp
      by_cases bot : ∀c∈S,¬R c p
      · exact ⟨p,sp,bot,0,rfl⟩
      push Not at bot
      obtain ⟨c,sc,ed⟩:=bot
      obtain ⟨b,sb,bot,k,hit⟩:=ih c (smaller sc sp ed) sc
      exact ⟨b,sb,bot,k+1,by change f^[k+1] b=p;change f^[k] b=c at hit;rw [Function.iterate_succ_apply',hit,defn sc sp ed]⟩
  have infinite_orbit_chain {S : Set ℕ} {R : ℕ→ℕ→Prop} {f : ℕ→ℕ} {b : ℕ}
      (mem : b∈S) (stay : ∀p∈S,f p∈S) (step : ∀p∈S,f p=p ∨ R p (f p))
      (inf : (orbit f b).Infinite) :
      (∀k,f^[k] b∈S) ∧ (∀k,R (f^[k] b) (f^[k+1] b)) := by
    have all (k : ℕ) : f^[k] b∈S := by
      induction k with
      | zero => exact mem
      | succ k ih => rw [Function.iterate_succ_apply'];exact stay _ ih
    refine ⟨all,fun k => ?_⟩
    rw [Function.iterate_succ_apply']
    rcases step _ (all k) with fix|edge
    · exfalso;apply inf
      apply ((range (k+1)).finite_toSet.image (fun i : ℕ => f^[i] b)).subset
      rintro p ⟨i,rfl⟩
      by_cases early : i≤k
      · exact ⟨i,mem_range.mpr (by omega),rfl⟩
      · obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k ≤ i)
        refine ⟨k,mem_range.mpr (by omega),?_⟩
        change f^[k] b=f^[k+t] b
        rw [Nat.add_comm k t,Function.iterate_add_apply]
        exact ((show Function.IsFixedPt f (f^[k] b) from fix).iterate t).symm
    · exact edge
  have coherent_gap {S : Set ℕ} (u : ℕ→ℕ) (inside : ∀i,u i∈S)
      (pr : ∀i,(u i).Prime ∧ Odd (u i))
      (step : ∀i,∃s : ℕ,0<s ∧ u (i+1)+1=2^s*u i)
      (outside : (S\Set.range u).Finite) (Q : ℚ) (qp : 0<Q)
      (T : ℕ→Finset ℕ) (cut : ∀k p,p∈T k ↔ p≤2^k ∧ p∈S)
      (lim : Tendsto (fun k => abundance (T k)) atTop (𝓝 (Q:ℝ)))
      (below : ∀k,abundance (T k)<(Q:ℝ)) : False := by
    classical
    have mono : StrictMono u := strictMono_nat_of_lt_succ
      (fun i => link_less (pr i).1.two_le (step i))
    let F:=insert (u 0) outside.toFinset
    have hn:=Rat.num_pos.mpr qp
    have cast : (Q.num.toNat:ℝ)=Q.num := by exact_mod_cast Int.toNat_of_nonneg hn.le
    have ratio : (Q.num.toNat:ℝ)/Q.den=(Q:ℝ) := by rw [cast,←Rat.cast_def]
    obtain ⟨ε,pos,gap⟩:=cutoff_one_path_gap F.card Q.num.toNat Q.den (by omega) Q.den_pos
    rw [ratio] at gap
    have near:=lim.eventually (lt_mem_nhds (show (Q:ℝ)-ε<Q by linarith))
    have far : ∀ᶠ k : ℕ in atTop,u 0≤2^k := (eventually_ge_atTop (u 0)).mono
      (fun k h => h.trans (Nat.lt_two_pow_self (n:=k)).le)
    obtain ⟨k,pre,close⟩:=(far.and near).exists
    let I:=(range (2^k+1)).filter (fun i => u i≤2^k)
    have ne : I.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by positivity),pre⟩⟩
    let r:=I.max' ne
    have top : u r≤2^k := (mem_filter.mp (max'_mem I ne)).2
    choose s posS edge using step
    let V:=(range r).image (fun i => u (i+1))
    have sub : V⊆T k := by
      intro p m
      obtain ⟨i,hi,rfl⟩:=mem_image.mp m
      exact (cut k _).mpr ⟨(mono.monotone (mem_range.mp hi)).trans top,inside _⟩
    have rest : T k\V⊆F := by
      intro p hp
      obtain ⟨tx,miss⟩:=Finset.mem_sdiff.mp hp
      obtain ⟨low,sp⟩:=(cut k p).mp tx
      by_cases hit : p∈Set.range u
      · obtain ⟨i,rfl⟩:=hit
        by_cases zero : i=0
        · exact zero ▸ mem_insert_self _ _
        obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero zero
        have im : j+1∈I := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((mono.id_le (j+1)).trans low)),low⟩
        have bound:=(le_max' I _ im : j+1≤r)
        exact (miss (mem_image.mpr ⟨j,mem_range.mpr bound,rfl⟩)).elim
      · exact mem_insert_of_mem (outside.mem_toFinset.mpr ⟨sp,hit⟩)
    exact close.not_ge (gap _ r u s (fun i _ => pr i) (fun i _ => posS i)
      (fun i _ => edge i) sub (card_le_card rest) (below k))
  have stable_start_finite (S : Set ℕ) (T : ℕ→Finset ℕ)
      (cut : ∀k p,p∈T k ↔ p≤2^k ∧ p∈S) (K : ℕ) (bound : ∀k,(starts (T k)).card≤K) :
      {p : ℕ | p∈S ∧ ∀q∈S,¬link q p}.Finite := by
    by_contra bad
    obtain ⟨F,sub,count⟩:=Set.Infinite.exists_subset_card_eq bad (K+1)
    let k:=F.sup id+1
    have incl : F⊆starts (T k) := by
      intro p pm
      obtain ⟨sp,bot⟩:=sub pm
      have le : p≤F.sup id := le_sup (f:=id) pm
      have pow : k<2^k := Nat.lt_two_pow_self
      have l : F.sup id<k:=Nat.lt_succ_self _
      exact mem_starts.mpr ⟨(cut k p).mpr ⟨by omega,sp⟩,fun q mq ed => bot q ((cut k q).mp mq).2 ed⟩
    have le:=(card_le_card incl).trans (bound k)
    omega
  have finite:=stable_start_finite S T cut K bound
  let L:=finite.toFinset
  obtain ⟨f,stay,step,reach⟩:=graph_orbits S link (fun mp _ ed => link_less (pr _ mp).1.two_le ed) unique
  have reach' (p : ℕ) (pm : p∈S) : ∃b∈L,p∈orbit f b := by
    obtain ⟨b,sb,bot,path⟩:=reach p pm
    exact ⟨b,finite.mem_toFinset.mpr ⟨sb,bot⟩,path⟩
  have sb {b : ℕ} (bm : b∈L) : b∈S := (finite.mem_toFinset.mp bm).1
  rcases finite_orbit_dichotomy S L f reach' with ⟨b,bm,c,cm,bi,ci,sep⟩|fin|⟨b,bm,inf,out⟩
  · obtain ⟨inB,edB⟩:=infinite_orbit_chain (sb bm) stay step bi
    obtain ⟨inC,edC⟩:=infinite_orbit_chain (sb cm) stay step ci
    exact ⟨fun j => f^[j] b,fun j => f^[j] c,fun j => ⟨inB j,edB j⟩,fun j => ⟨inC j,edC j⟩,sep⟩
  · exfalso
    let k0:=fin.toFinset.sup id
    have fixed {k : ℕ} (h : k0≤k) : T k=fin.toFinset := by
      ext p
      rw [cut,fin.mem_toFinset]
      refine ⟨And.right,fun sp => ⟨?_,sp⟩⟩
      calc p≤k0 := le_sup (f:=id) (fin.mem_toFinset.mpr sp)
           _ ≤ k := h
           _ ≤ _ := Nat.lt_two_pow_self.le
    have constant : Tendsto (fun k => abundance (T k)) atTop (𝓝 (abundance fin.toFinset)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop k0] with k hk
      rw [fixed hk]
    have eq:=tendsto_nhds_unique constant lim
    have lt : abundance (T k0)<(Q:ℝ):=below k0
    rw [fixed (le_refl k0),eq] at lt
    exact lt.false
  · exfalso
    obtain ⟨inside,edges⟩:=infinite_orbit_chain (sb bm) stay step inf
    exact coherent_gap (fun j => f^[j] b) inside (fun i => pr _ (inside i)) edges out Q qp T cut lim below

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4.H2 := by
  classical
  let ExceptionalGraph (X E : Finset ℕ) : Prop :=
    (∀p∈X,p.Prime ∧ Odd p) ∧ (∀q∈E,q.Prime) ∧
    (∀q,q.Prime → q≠2 → q∉E → ∀p∈X,q∣p+1 → q∈X) ∧
    (∀q∈X,∀p∈X,∀r∈X,q∣p+1 → q∣r+1 → p=r)
  let simple (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => n.factorization p=1)
  let abundance (P : Finset ℕ) : ℝ := ∏p∈P,(1+(p:ℝ)⁻¹)
  let atomN (p : ℕ) : ℝ := 1+(p:ℝ)⁻¹
  have atomN_pos (p : ℕ) : 0<atomN p := by dsimp [atomN];positivity
  have atomN_one_le (p : ℕ) : 1≤atomN p := by simp [atomN]
  let link (p q : ℕ) : Prop := ∃s : ℕ, 0<s ∧ q+1=2^s*p
  let starts (X : Finset ℕ) : Finset ℕ := by
    classical
    exact X.filter fun q => ∀p∈X,¬link p q
  have mem_starts {X : Finset ℕ} {q : ℕ} :
      q∈starts X ↔ q∈X ∧ ∀p∈X,¬link p q := by
    classical
    exact mem_filter
  let children (X : Finset ℕ) (p : ℕ) := X.filter fun c => c∣p+1
  let mersenne (X : Finset ℕ) : Finset ℕ := X.filter fun p => p+1=2^((p+1).factorization 2)
  let leaves (X : Finset ℕ) := X.filter fun q => (children X q).card=0
  let branches (X : Finset ℕ) := X.filter fun q => 2 ≤ (children X q).card
  let shell (X : Finset ℕ) (k : ℕ) := X.filter (fun p => 2^k≤p-1 ∧ p-1<2^(k+1))
  let upperSlice (X : Finset ℕ) (k : ℕ) := X.filter (fun p => 2^k≤p-1)
  let lowerSlice (X : Finset ℕ) (k : ℕ) := X.filter (fun p => p-1<2^k)
  let logMass (X : Finset ℕ) : ℝ := ∑p∈X,Real.log (1+(p:ℝ)⁻¹)
  have logMass_eq (X : Finset ℕ) : logMass X=Real.log (abundance X) := by
    unfold logMass abundance
    rw [Real.log_prod (fun _ _ => by positivity)]
  let persistent {ι : Type} (U : Ultrafilter ι) (X : ι→Finset ℕ) : Set ℕ := {p | ∀ᶠ i in U,p∈X i}
  let stableSlice {ι : Type} (U : Ultrafilter ι) (X : ι→Finset ℕ) (k : ℕ) : Finset ℕ :=
    (range (2^k+1)).filter (fun p => p∈persistent U X)
  have simultaneous {ι : Type} {U : Ultrafilter ι} {X : ι→Finset ℕ} (F : Finset ℕ)
      (inS : ∀p∈F,p∈persistent U X) : ∀ᶠ i in U,F⊆X i :=
    (Finset.eventually_all F).mpr inS
  have stableSlice_agrees {ι : Type} (U : Ultrafilter ι) (X : ι→Finset ℕ) (k : ℕ) :
      ∀ᶠ i in U,lowerSlice (X i) k=stableSlice U X k := by
    have any (p : ℕ) : ∀ᶠ i in U,p∈X i ↔ p∈persistent U X := by
      by_cases stable : p∈persistent U X
      · exact (stable : ∀ᶠ i in U,p∈X i).mono (fun i h => ⟨fun _ => stable,fun _ => h⟩)
      · have notp : ∀ᶠ i in U,p∉X i := U.eventually_not.mpr stable
        exact notp.mono (fun i h => ⟨fun m => (h m).elim,fun m => (stable m).elim⟩)
    filter_upwards [(Finset.eventually_all (range (2^k+1))).mpr (fun p _ => any p)] with i agreement
    ext p
    simp only [lowerSlice,stableSlice,mem_filter,mem_range]
    have pos : 0<2^k := by positivity
    by_cases h : p≤2^k
    · have eq := agreement p (mem_range.mpr (by omega))
      exact ⟨fun m => ⟨by omega,eq.mp m.1⟩,fun m => ⟨eq.mpr m.2,by omega⟩⟩
    · omega
  have advance {p q : ℕ} (po : Odd p) (qo : Odd q) (dv : q∣p+1) : 2*q≤p+1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (qo.coprime_two_left.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp po.add_one) dv)
  have leaf_form {X E : Finset ℕ} (C : ExceptionalGraph X E) (p : ℕ) (pm : p∈X)
      (leaf : ∀q∈X,¬q∣p+1) : (p+1).primeFactors⊆insert 2 E := by
    intro q qm
    have prime:=Nat.prime_of_mem_primeFactors qm
    have dvd:=Nat.dvd_of_mem_primeFactors qm
    by_contra bad
    simp only [mem_insert,not_or] at bad
    exact leaf q (C.2.2.1 q prime bad.1 bad.2 p pm dvd) dvd
  have from_leaf {X E : Finset ℕ} (C : ExceptionalGraph X E) :
      ∃ up : ℕ→ℕ, ∀p∈X,∃b∈X,((b+1).primeFactors⊆insert 2 E) ∧
        ∃d : ℕ,up^[d] b=p ∧ (∀i≤d,up^[i] b∈X) ∧
          (∀i<d,2*(up^[i] b-1)≤up^[i+1] b-1) := by
    classical
    let up (q : ℕ) := if h : ∃p∈X,q∣p+1 then h.choose else 0
    refine ⟨up,?_⟩
    intro p
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      intro hp
      by_cases h : ∀q∈X,¬q∣p+1
      · exact ⟨p,hp,leaf_form C p hp h,0,rfl,fun i hi => by simpa [show i=0 by omega] using hp,
          fun i hi => by omega⟩
      push Not at h
      obtain ⟨q,hq,dv⟩:=h
      have tr:=advance (C.1 p hp).2 (C.1 q hq).2 dv
      have qlo:=(C.1 q hq).1.two_le
      obtain ⟨b,bh,leaf,d,hit,all,grow⟩:=ih q (by omega) hq
      have ex : ∃t∈X,q∣t+1 := ⟨p,hp,dv⟩
      have step : up q=p := by
        dsimp only [up];rw [dif_pos ex];exact C.2.2.2 q hq _ ex.choose_spec.1 p hp ex.choose_spec.2 dv
      have next : up^[d+1] b=p := by rw [Function.iterate_succ_apply',hit,step]
      refine ⟨b,bh,leaf,d+1,next,?_,?_⟩
      · intro i hi
        by_cases old : i≤d
        · exact all i old
        · exact (show i=d+1 by omega) ▸ next ▸ hp
      · intro i hi
        by_cases old : i<d
        · exact grow i old
        · rw [show i=d by omega,hit,next];omega
  have values_mono {up : ℕ→ℕ} {b d : ℕ} (grow : ∀i<d,2*(up^[i] b-1)≤up^[i+1] b-1) :
      ∀{i j},i≤j → j≤d → up^[i] b-1≤up^[j] b-1 := by
    intro i j
    induction j with
    | zero => intro e _;simp [show i=0 by omega]
    | succ j ih =>
      intro le jd
      by_cases e : i=j+1
      · simp [e]
      · have old:=ih (by omega) (by omega)
        have last:=grow j (by omega)
        omega
  have graham_shell_card {X E : Finset ℕ} (C : ExceptionalGraph X E) (k : ℕ) :
      (shell X k).card ≤ (k+3)^(E.card+1) := by
    classical
    obtain ⟨up,reach⟩:=from_leaf C
    let base (p : ℕ) := if h : p∈X then (reach p h).choose else 0
    have source (p : ℕ) (pm : p∈X) : base p∈X ∧ ((base p+1).primeFactors⊆insert 2 E) ∧
        ∃d : ℕ,up^[d] (base p)=p ∧ (∀i≤d,up^[i] (base p)∈X) ∧
          (∀i<d,2*(up^[i] (base p)-1)≤up^[i+1] (base p)-1) := by
      simp only [base,dif_pos pm];exact (reach p pm).choose_spec
    let T:=insert 2 E
    let rootCandidates:Finset ℕ := Finset.univ.image
      (fun e : ↥T→Fin (k+3) => (∏r : ↥T,r.val^(e r).val)-1)
    have to_univ {p : ℕ} (pm : p∈shell X k) : base p∈rootCandidates := by
      obtain ⟨m,lo,hi⟩:=mem_filter.mp pm
      obtain ⟨bm,inc,d,hit,_,growth⟩:=source p m
      have monotone:=values_mono growth (i:=0) (j:=d) (Nat.zero_le _) le_rfl
      rw [hit,Function.iterate_zero_apply] at monotone
      have b2:=(C.1 _ bm).1.two_le
      have bound : base p+1<2^(k+3) := by
        have plus : 2^(k+3)=4*2^(k+1) := by rw [show k+3=k+1+2 by omega,pow_add];ring
        have pos : 0<2^(k+1) := by positivity
        omega
      have rp (r : ↥T) : r.val.Prime := by
        rcases mem_insert.mp r.property with eq|im
        · rw [eq];exact Nat.prime_two
        · exact C.2.1 _ im
      have small (r : ↥T) : (base p+1).factorization r.val < k+3 := by
        have le := Nat.pow_le_pow_left (rp r).two_le ((base p+1).factorization r.val)
        have dvd : r.val^((base p+1).factorization r.val) ∣ base p+1 := Nat.ordProj_dvd _ _
        exact (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
          ((le.trans (Nat.le_of_dvd (Nat.succ_pos _) dvd)).trans_lt bound)
      let e (r : ↥T) : Fin (k+3) := ⟨_,small r⟩
      have form : (∏r : ↥T,r.val^(e r).val)=base p+1 := by
        change (∏r∈T.attach,r.val^((base p+1).factorization r.val))=base p+1
        rw [Finset.prod_attach T (fun r => r^((base p+1).factorization r))]
        apply Eq.trans _ (Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero (base p))).symm
        apply (Finset.prod_subset inc _).symm
        intro q _ out
        have z : (base p+1).factorization q=0 := by
          simpa only [←Nat.support_factorization,Finsupp.mem_support_iff,not_not] using out
        simp [z]
      exact mem_image.mpr ⟨e,mem_univ _,by rw [form];omega⟩
    have collision (p : ℕ) (pm : p∈shell X k) (q : ℕ) (qm : q∈shell X k) (eq : base p=base q) : p=q := by
      obtain ⟨px,pl,ph⟩:=mem_filter.mp pm
      obtain ⟨qx,ql,qh⟩:=mem_filter.mp qm
      obtain ⟨_,_,i,pi,_,pg⟩:=source p px
      obtain ⟨_,_,j,qj,_,qg⟩:=source q qx
      rw [←eq] at qj qg
      rcases lt_trichotomy i j with h|h|h
      · have grow:=qg i h
        have after:=values_mono qg (i:=i+1) (j:=j) h le_rfl
        rw [pi] at grow;rw [qj] at after;rw [pow_succ] at qh;omega
      · rw [h,qj] at pi;exact pi.symm
      · have grow:=pg j h
        have after:=values_mono pg (i:=j+1) (j:=i) h le_rfl
        rw [qj] at grow;rw [pi] at after;rw [pow_succ] at ph;omega
    have count:=card_le_card_of_injOn (s:=shell X k) (t:=rootCandidates) base (fun p m => to_univ m)
      (fun p hp q hq eq => collision p hp q hq eq)
    have size : T.card≤E.card+1 := Finset.card_insert_le _ _
    refine count.trans (card_image_le.trans ?_)
    simpa only [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] using
      Nat.pow_le_pow_right (by omega : 0<k+3) size
  let shellTerm (d k : ℕ) : ℝ := ((k:ℝ)+3)^d/2^k
  let shellTail (d k : ℕ) : ℝ := ∑'i : ℕ,shellTerm d (i+k)
  have shellTerm_summable (d : ℕ) : Summable (shellTerm d) := by
    have geo:=summable_pow_mul_geometric_of_norm_lt_one d (by norm_num : ‖(1/2:ℝ)‖<1)
    have shift:=(summable_nat_add_iff 3).mpr geo
    apply (shift.mul_left 8).congr
    intro n
    simp only [shellTerm,Nat.cast_add,Nat.cast_ofNat,pow_add,one_div,inv_pow]
    ring
  have shellTail_tendsto (d : ℕ) : Tendsto (shellTail d) atTop (𝓝 0) :=
    tendsto_sum_nat_add (shellTerm d)
  have shellTail_nonneg (d k : ℕ) : 0≤ shellTail d k := tsum_nonneg (fun i => by unfold shellTerm;positivity)
  have error_step (d k : ℕ) : shellTerm d k+shellTail d (k+1)=shellTail d k := by
    have sum:=(summable_nat_add_iff k).mpr (shellTerm_summable d)
    simpa only [shellTail,zero_add,Nat.add_right_comm,Nat.add_assoc] using sum.tsum_eq_zero_add.symm
  have shell_weight {X E : Finset ℕ} (C : ExceptionalGraph X E) (k : ℕ) :
      (∑p∈shell X k,(p:ℝ)⁻¹)≤ shellTerm (E.card+1) k := by
    have cut (p : ℕ) (pm : p∈shell X k) : (p:ℝ)⁻¹≤1/(2:ℝ)^k := by
      have le : 2^k≤p := (mem_filter.mp pm).2.1.trans (Nat.sub_le _ _)
      rw [one_div];exact inv_anti₀ (by positivity) (by exact_mod_cast le)
    calc
      _ ≤ ∑_p∈shell X k,(1/(2:ℝ)^k) := sum_le_sum cut
      _ = ((shell X k).card:ℝ)/2^k := by simp [div_eq_mul_inv]
      _ ≤ _ := by unfold shellTerm;gcongr;exact_mod_cast graham_shell_card C k
  have graham_reciprocal_tail {X E : Finset ℕ} (C : ExceptionalGraph X E) (k : ℕ) :
      (∑p∈upperSlice X k,(p:ℝ)⁻¹)≤ shellTail (E.card+1) k := by
    have bound (n : ℕ) : ∀j : ℕ,upperSlice X (j+n)=∅ →
        (∑p∈upperSlice X j,(p:ℝ)⁻¹)≤ shellTail (E.card+1) j := by
      induction n with
      | zero =>
        intro j h
        change upperSlice X j=∅ at h
        rw [h,sum_empty];exact shellTail_nonneg _ j
      | succ n ih =>
        intro j h
        have plus : j+1+n=j+(n+1) := by omega
        have rest:=ih (j+1) (plus ▸ h)
        have union : upperSlice X j=shell X j ∪ upperSlice X (j+1) := by
          ext p;simp only [upperSlice,shell,mem_filter,mem_union]
          have growth : 2^j≤2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
          constructor
          · rintro ⟨xm,lo⟩
            by_cases mid : p-1<2^(j+1)
            · exact Or.inl ⟨xm,lo,mid⟩
            · exact Or.inr ⟨xm,by omega⟩
          · rintro (⟨xm,lo,_⟩|⟨xm,lo⟩)
            · exact ⟨xm,lo⟩
            · exact ⟨xm,growth.trans lo⟩
        have sep : Disjoint (shell X j) (upperSlice X (j+1)) := by
          apply disjoint_left.mpr
          intro p ps pt
          exact (mem_filter.mp ps).2.2.not_ge (mem_filter.mp pt).2
        rw [union,sum_union sep]
        exact (add_le_add (shell_weight C j) rest).trans_eq (error_step _ j)
    let n:=X.sup id+1
    apply bound n k
    apply eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨xp,big⟩:=mem_filter.mp h
    have small : p≤X.sup id := le_sup (f:=id) xp
    have pow : n<2^n := Nat.lt_two_pow_self
    have lift : 2^n≤2^(k+n) := Nat.pow_le_pow_right (by decide) (by omega)
    have more : X.sup id<n := Nat.lt_succ_self _
    omega
  have logMass_slice {X E : Finset ℕ} (C : ExceptionalGraph X E) (k : ℕ) :
      logMass X≤logMass (lowerSlice X k)+shellTail (E.card+1) k := by
    have cover : X=lowerSlice X k∪upperSlice X k := by
      ext p
      simp only [lowerSlice,upperSlice,mem_union,mem_filter]
      constructor
      · intro m
        by_cases lo : p-1<2^k
        · exact Or.inl ⟨m,lo⟩
        · exact Or.inr ⟨m,by omega⟩
      · rintro (⟨m,_⟩|⟨m,_⟩) <;> exact m
    have sep : Disjoint (lowerSlice X k) (upperSlice X k) := by
      apply disjoint_left.mpr
      intro p pl ph
      exact (mem_filter.mp pl).2.not_ge (mem_filter.mp ph).2
    have logterm (p : ℕ) : Real.log (1+(p:ℝ)⁻¹)≤(p:ℝ)⁻¹ := by
      simpa using Real.log_le_sub_one_of_pos (by positivity : 0<1+(p:ℝ)⁻¹)
    calc
      logMass X = logMass (lowerSlice X k)+logMass (upperSlice X k) := by
        conv_lhs => rw [cover]
        exact sum_union sep
      _ ≤ _ := add_le_add (le_refl _) ((sum_le_sum (fun i _ => logterm i)).trans (graham_reciprocal_tail C k))
  have abundance_pos (X : Finset ℕ) : 0<abundance X := by unfold abundance;positivity
  have abundance_mono {X Y : Finset ℕ} (sub : X⊆Y) : abundance X≤abundance Y :=
    prod_le_prod_of_subset_of_one_le sub (fun p _ => (atomN_pos p).le) (fun p _ _ => atomN_one_le p)
  have stable_abundance {ι : Type} (U : Ultrafilter ι) (X : ι→Finset ℕ) (E : ι→Finset ℕ) (m : ℕ)
      (card : ∀i,(E i).card=m) (graph : ∀i,ExceptionalGraph (X i) (E i))
      {R : ℝ} (rp : 0<R) (lim : Tendsto (fun i => abundance (X i)) U (𝓝 R))
      (below : ∀ᶠ i in U,abundance (X i)<R) :
      Tendsto (fun k => abundance (stableSlice U X k)) atTop (𝓝 R) ∧
        ∀k,abundance (stableSlice U X k)<R := by
    have low (k : ℕ) : abundance (stableSlice U X k)<R := by
      obtain ⟨i,match',lt⟩:=((stableSlice_agrees U X k).and below).exists
      exact (abundance_mono (match' ▸ (filter_subset _ (X i)))).trans_lt lt
    have ll : Tendsto (fun i => logMass (X i)) U (𝓝 (Real.log R)) := by
      simpa only [logMass_eq,Function.comp_def] using (Real.continuousAt_log rp.ne').tendsto.comp lim
    have high (k : ℕ) : Real.log R≤logMass (stableSlice U X k)+shellTail (m+1) k := by
      apply le_of_tendsto ll
      filter_upwards [stableSlice_agrees U X k] with i agree
      simpa only [agree,card i] using logMass_slice (graph i) k
    have bottom (k : ℕ) : logMass (stableSlice U X k)≤Real.log R := by
      rw [logMass_eq];exact (Real.log_lt_log (abundance_pos _) (low k)).le
    have min_lim : Tendsto (fun k => Real.log R-shellTail (m+1) k) atTop (𝓝 (Real.log R)) := by
      simpa [Pi.sub_def] using (tendsto_const_nhds (x:=Real.log R)).sub (shellTail_tendsto (m+1))
    have cut_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le min_lim tendsto_const_nhds
      (fun k => by linarith [high k] : ∀k,Real.log R-shellTail (m+1) k≤logMass (stableSlice U X k)) bottom
    refine ⟨?_,low⟩
    have exp := Real.continuous_exp.continuousAt.tendsto.comp cut_lim
    simpa [Function.comp_def,logMass_eq,Real.exp_log (abundance_pos _),Real.exp_log rp] using exp
  have persistent_bases_finite {ι : Type} (U : Ultrafilter ι) (E : ι→Finset ℕ)
      (m : ℕ) (card : ∀i,(E i).card ≤ m) : (persistent U E).Finite := by
    by_contra bad
    obtain ⟨F,sub,size⟩:=Set.Infinite.exists_subset_card_eq bad (m+1)
    obtain ⟨i,inside⟩:=(simultaneous (U:=U) (X:=E) F (fun _ h => sub h)).exists
    have le:=(card_le_card inside).trans (card i)
    omega
  have atom_limit {ι : Type} (U : Ultrafilter ι) (v : ι→ℕ) :
      ∃b : ℕ,Tendsto (fun i => atomN (v i)) U (𝓝 (atomN b)) ∧
        ∀ᶠ i in U,atomN b≤atomN (v i) := by
    by_cases ex : ∃b : ℕ,∀ᶠ i in U,v i=b
    · obtain ⟨b,h⟩:=ex
      exact ⟨b,tendsto_const_nhds.congr' (h.mono (fun i eq => (congrArg atomN eq).symm)),
        h.mono (fun i eq => by rw [eq])⟩
    have high : Tendsto v U atTop := by
      apply tendsto_atTop.mpr
      intro B
      have miss (t : ℕ) : ∀ᶠ i in U,v i≠t := U.eventually_not.mpr (fun h => ex ⟨t,h⟩)
      filter_upwards [(Finset.eventually_all (range B)).mpr (fun t _ => miss t)] with i h
      by_contra! small
      exact h (v i) (mem_range.mpr small) rfl
    have seq : Tendsto atomN atTop (𝓝 1) := by
      change Tendsto (fun p : ℕ => 1+(p:ℝ)⁻¹) atTop (𝓝 1)
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_nhds_zero_nat (𝕜:=ℝ))
    refine ⟨0,by simpa [Function.comp_def,atomN] using seq.comp high,Eventually.of_forall (fun i => ?_)⟩
    simp [atomN]
  have finite_atom_limits {ι : Type} (U : Ultrafilter ι) (m : ℕ) (v : Fin m→ι→ℕ) :
      ∃C : ℚ,0<C ∧ Tendsto (fun i => ∏j,atomN (v j i)) U (𝓝 (C:ℝ)) ∧
        ∀ᶠ i in U,(C:ℝ)≤∏j,atomN (v j i) := by
    choose b lim ge using fun j => atom_limit U (v j)
    let C:ℚ:=∏j,(1+(b j:ℚ)⁻¹)
    have cast : (C:ℝ)=∏j,atomN (b j) := by simp [C,atomN]
    refine ⟨C,Finset.prod_pos (fun _ _ => by positivity),?_,?_⟩
    · rw [cast];exact tendsto_finsetProd _ (fun j _ => lim j)
    · rw [cast]
      filter_upwards [(Finset.eventually_all univ).mpr (fun j _ => ge j)] with i all
      exact prod_le_prod (fun j _ => (atomN_pos _).le) (fun j m => all j m)
  have simple_mass_limit {ι : Type} (U : Ultrafilter ι) (m : ℕ) (extra : Fin m→ι→ℕ)
      (X : ι→Finset ℕ) (a : ι→ℕ) (grow : Tendsto a U atTop)
      (mass : ∀i,abundance (X i)*(∏j,atomN (extra j i))=2/(1+((2:ℝ)⁻¹)^(a i))) :
      ∃Q : ℚ,0<Q ∧ Tendsto (fun i => abundance (X i)) U (𝓝 (Q:ℝ)) ∧
        ∀ᶠ i in U,abundance (X i)<(Q:ℝ) := by
    obtain ⟨C,pos,lim,lower⟩:=finite_atom_limits U m extra
    have cp : 0<(C:ℝ) := by exact_mod_cast pos
    have decay : Tendsto (fun i => ((2:ℝ)⁻¹)^(a i)) U (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp grow
    have den : Tendsto (fun i => 1+((2:ℝ)⁻¹)^(a i)) U (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add decay
    have norm : Tendsto (fun i => abundance (X i)*(∏j,atomN (extra j i))) U (𝓝 2) := by
      have h:=(tendsto_const_nhds (x:=(2:ℝ))).div den (by norm_num)
      have h' : Tendsto (fun i => (2:ℝ)/(1+((2:ℝ)⁻¹)^(a i))) U (𝓝 2) := by simpa [Pi.div_def] using h
      exact h'.congr (fun i => (mass i).symm)
    refine ⟨2/C,by positivity,?_,?_⟩
    · rw [Rat.cast_div,Rat.cast_ofNat]
      apply (norm.div lim cp.ne').congr'
      exact Eventually.of_forall (fun i => mul_div_cancel_right₀ _ (Finset.prod_pos (fun j _ => atomN_pos _) : 0<∏j,atomN (extra j i)).ne')
    · filter_upwards [lower] with i le
      rw [Rat.cast_div,Rat.cast_ofNat];apply (lt_div_iff₀ cp).mpr
      have xp : 0≤abundance (X i) := by unfold abundance;positivity
      calc
        _ ≤ abundance (X i)*∏j,atomN (extra j i) := mul_le_mul_of_nonneg_left le xp
        _ = _ := mass i
        _ < 2 := div_lt_self (by norm_num) (lt_add_of_pos_right _ (by positivity))
  have power_two {v : ℕ} (h0 : v≠0) (only : ∀p,p.Prime → p∣v → p=2) :
      ∃s : ℕ, v=2^s := by
    obtain ⟨s,m,nd,eq⟩:=Nat.exists_eq_pow_mul_and_not_dvd h0 2 (by decide)
    have m1 : m=1 := by
      by_contra notone
      obtain ⟨p,pr,d⟩:=Nat.exists_prime_and_dvd notone
      have x:=only p pr (d.trans (eq ▸ dvd_mul_left _ _))
      exact nd (x ▸ d)
    exact ⟨s,by simpa [m1] using eq⟩
  let charged (X E : Finset ℕ) : Finset ℕ := X.filter fun p => ∃q∈E,q∣p+1
  have branch_count {X E : Finset ℕ} (C : ExceptionalGraph X E) :
      (branches X).card ≤ (leaves X).card := by
    classical
    have disjoint : (X:Set ℕ).PairwiseDisjoint (children X) := by
      intro p mp q mq ne
      apply disjoint_left.mpr
      intro c cp cq
      obtain ⟨mc,dp⟩:=mem_filter.mp cp
      exact ne (C.2.2.2 c mc p mp q mq dp (mem_filter.mp cq).2)
    have sub : X.biUnion (children X)⊆X := by
      rintro c m
      obtain ⟨p,_,mem⟩:=mem_biUnion.mp m
      exact (mem_filter.mp mem).1
    have children_le := card_le_card sub
    rw [card_biUnion disjoint] at children_le
    have lower : X.card+(branches X).card ≤ (∑p∈X,(children X p).card)+(leaves X).card := by
      calc
        _ = ∑p∈X,(1+(if 2 ≤ (children X p).card then 1 else 0)) := by simp [branches,sum_add_distrib]
        _  ≤  ∑p∈X,((children X p).card+(if (children X p).card=0 then 1 else 0)) := by
          apply sum_le_sum
          intro p _
          split_ifs <;> omega
        _ = _ := by simp [leaves,sum_add_distrib]
    omega
  have mersenne_starts {X E : Finset ℕ} (C : ExceptionalGraph X E)
      (square : ∀c∈X,∀p∈X,¬c*c∣p+1) :
      (starts X).card ≤ 2*(mersenne X).card+3*(charged X E).card := by
    classical
    let J:=charged X E
    have uncharged (p : ℕ) (hp : p∈X) (no : p∉J) : ∀z∈E,¬z∣p+1 :=
      fun z ze d => no (mem_filter.mpr ⟨hp,z,ze,d⟩)
    have leaf_cover : leaves X⊆mersenne X ∪ J := by
      intro p m
      obtain ⟨hp,zero⟩:=mem_filter.mp m
      by_cases ch : p∈J
      · exact mem_union_right _ ch
      have dz:=uncharged p hp ch
      obtain ⟨s,ds⟩:=power_two (Nat.succ_ne_zero p) (by
        intro q hq dv
        by_contra q2
        have qz : q∉E := fun h => dz q h dv
        have mq:=C.2.2.1 q hq q2 qz p hp dv
        have pos:=card_pos.mpr (show (children X p).Nonempty from ⟨q,mem_filter.mpr ⟨mq,dv⟩⟩)
        omega)
      apply mem_union_left _ (mem_filter.mpr ⟨hp,?_⟩)
      change p+1=2^s at ds
      rw [ds,Nat.prime_two.factorization_pow]
      simp
    have singular {p : ℕ} (hp : p∈X) (dz : ∀z∈E,¬z∣p+1) (one : (children X p).card=1) :
        ∃ c∈X,link c p := by
      obtain ⟨c,cs⟩:=card_eq_one.mp one
      obtain ⟨hc,div⟩:=mem_filter.mp (show c∈children X p by simp [cs])
      obtain ⟨v,eq⟩:=div
      have v0 : v≠0 := by rintro rfl;simp at eq
      obtain ⟨s,vs⟩:=power_two v0 (by
        intro q hq d
        by_contra q2
        have dv : q∣p+1 := d.trans (eq ▸ dvd_mul_left _ _)
        have qz : q∉E := fun h => dz q h dv
        have mq:=C.2.2.1 q hq q2 qz p hp dv
        have inc : q∈children X p := mem_filter.mpr ⟨mq,dv⟩
        have same : q=c := by simpa [cs] using inc
        subst q
        obtain ⟨u,ue⟩:=d
        exact square c hc p hp ⟨u,by rw [eq,ue];ring⟩)
      have form : p+1=2^s*c := by rw [eq,vs,mul_comm]
      have pos : 0<s := by
        by_contra! sz
        have eq1 : p+1=c := by simpa [show s=0 by omega] using form
        obtain ⟨v,hv⟩:=(C.1 p hp).2
        obtain ⟨u,hu⟩:=(C.1 c hc).2
        omega
      exact ⟨c,hc,s,pos,form⟩
    have all : starts X⊆(leaves X∪branches X)∪J := by
      intro p h
      obtain ⟨hp,none⟩:=mem_starts.mp h
      by_cases ch : p∈J
      · exact mem_union_right _ ch
      apply mem_union_left
      by_cases zero : (children X p).card=0
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,zero⟩)
      by_cases big : 2 ≤ (children X p).card
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,big⟩)
      obtain ⟨c,hc,hd⟩:=singular hp (uncharged p hp ch) (by omega)
      exact (none c hc hd).elim
    have leaf:=(card_le_card leaf_cover).trans (card_union_le _ _)
    have br:=branch_count C
    have count:=(card_le_card all).trans (card_union_le _ _)
    have add:=card_union_le (leaves X) (branches X)
    change (starts X).card≤2*(mersenne X).card+3*J.card
    omega
  have persistent_graph {ι : Type} (U : Ultrafilter ι) (X E : ι→Finset ℕ)
      (G : ∀i,ExceptionalGraph (X i) (E i))
      (square : ∀i,∀c∈X i,∀p∈X i,¬c*c∣p+1)
      (finite : (persistent U E).Finite) (k : ℕ) :
      ExceptionalGraph (stableSlice U X k) finite.toFinset ∧
        ∀c∈stableSlice U X k,∀p∈stableSlice U X k,¬c*c∣p+1 := by
    let T:=stableSlice U X k
    have cut (p : ℕ) : p∈T ↔ p≤2^k ∧ p∈persistent U X := by
      simp only [T,stableSlice,mem_filter,mem_range,Nat.lt_succ_iff]
    have ps (p : ℕ) (m : p∈T) : ∀ᶠ i in U,p∈X i := ((cut p).mp m).2
    have prime (p : ℕ) (m : p∈T) : p.Prime ∧ Odd p := by
      obtain ⟨i,pm⟩:=(ps p m).exists
      exact (G i).1 p pm
    refine ⟨⟨prime,?_,?_,?_⟩,?_⟩
    · intro z zm
      obtain ⟨i,zi⟩:=(finite.mem_toFinset.mp zm : ∀ᶠ i in U,z∈E i).exists
      exact (G i).2.1 z zi
    · intro q qp q2 qe p pt dv
      have miss : ∀ᶠ i in U,q∉E i := U.eventually_not.mpr (fun h => qe (finite.mem_toFinset.mpr h))
      have stable : p∈persistent U X := ps _ pt
      have inside : q∈persistent U X := by
        filter_upwards [miss,stable] with i bad px
        exact (G i).2.2.1 q qp q2 bad p px dv
      have size : 2*q≤p+1 := Nat.le_of_dvd (Nat.succ_pos _)
        ((qp.odd_of_ne_two q2).coprime_two_left.mul_dvd_of_dvd_of_dvd
          (even_iff_two_dvd.mp (prime p pt).2.add_one) dv)
      have pl:=((cut p).mp pt).1
      have ql:=qp.two_le
      exact (cut q).mpr ⟨by omega,inside⟩
    · intro c tc p tp q tq dv ew
      obtain ⟨i,ci,pi,qi⟩:=((ps c tc).and ((ps p tp).and (ps q tq))).exists
      exact (G i).2.2.2 c ci p pi q qi dv ew
    · intro c tc p tp
      obtain ⟨i,ci,pi⟩:=((ps c tc).and (ps p tp)).exists
      exact square i c ci p pi
  let repeated (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).filter (fun p => 2≤n.factorization p)
  have repeated_spec {n : ℕ} (hn : n≠0) (p : ℕ) :
      p∈repeated n ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
    constructor
    · rintro h
      obtain ⟨om,e⟩:=mem_filter.mp h
      obtain ⟨ne,pm⟩:=mem_erase.mp om
      have pr:=Nat.prime_of_mem_primeFactors pm
      exact ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn).mpr e⟩
    · rintro ⟨pr,ne,sq⟩
      have hi:=(pr.pow_dvd_iff_le_factorization hn).mp sq
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn⟩⟩,hi⟩
  have simple_data {n p : ℕ} (h : p∈simple n) :
      p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by
    obtain ⟨m,e⟩:=mem_filter.mp h
    exact ⟨(mem_erase.mp m).2,(mem_erase.mp m).1,e⟩
  have simple_base_graph {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      ExceptionalGraph (simple n) (repeated n) ∧ ∀c∈simple n,∀p∈simple n,¬c*c∣p+1 := by
    have order (c : ℕ) (cm : c∈simple n) :
        (∑p∈n.primeFactors,(1+p^n.factorization p).factorization c)=1 := by
      obtain ⟨_,c2,ce⟩:=simple_data cm
      rw [←Nat.factorization_prod_apply (fun p _ => by positivity),prod_eq_two_mul hn,
        Nat.factorization_mul (by decide) hn.2.ne',Finsupp.add_apply,Nat.prime_two.factorization,
        Finsupp.single_apply,if_neg (Ne.symm c2),zero_add,ce]
    have term {p c : ℕ} (hp : p∈simple n) :
        (1+p^n.factorization p).factorization c=(p+1).factorization c := by
      rw [(simple_data hp).2.2,pow_one,add_comm]
    have succdiv {p : ℕ} (hp : p∈simple n) : p+1∣2*n := by
      rw [←prod_eq_two_mul hn]
      have dv:=Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) (simple_data hp).1
      simpa only [(simple_data hp).2.2,pow_one,Nat.add_comm 1 p] using dv
    refine ⟨⟨fun p m => ?_,fun q m => ((repeated_spec hn.2.ne' q).mp m).1,?_,?_⟩,?_⟩
    · obtain ⟨pm,p2,_⟩:=simple_data m
      have pr:=Nat.prime_of_mem_primeFactors pm
      exact ⟨pr,pr.odd_of_ne_two p2⟩
    · intro q qp q2 qc p pm dv
      have qn:= (qp.odd_of_ne_two q2).coprime_two_left.symm.dvd_of_dvd_mul_left (dv.trans (succdiv pm))
      have mem:=Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩
      have val:=qp.factorization_pos_of_dvd hn.2.ne' qn
      have no : ¬2≤n.factorization q := fun h => qc (mem_filter.mpr ⟨mem_erase.mpr ⟨q2,mem⟩,h⟩)
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨q2,mem⟩,by omega⟩
    · intro c cm p pm q qm cp cq
      by_contra ne
      have sub : ({p,q}:Finset ℕ)⊆n.primeFactors := by simp [insert_subset_iff,(simple_data pm).1,(simple_data qm).1]
      let f:=fun p : ℕ => (1+p^n.factorization p).factorization c
      have le:=sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)
      simp [ne,f,order c cm,term pm,term qm] at le
      have pr:=Nat.prime_of_mem_primeFactors (simple_data cm).1
      have a : 0<(p+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) cp
      have b : 0<(q+1).factorization c := pr.factorization_pos_of_dvd (Nat.succ_ne_zero _) cq
      omega
    · intro c cm p pm dvd
      have pr:=Nat.prime_of_mem_primeFactors (simple_data cm).1
      have two : 2≤(p+1).factorization c := (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mp (show c^2∣p+1 by simpa [pow_two] using dvd)
      have le:=single_le_sum (f:=fun q : ℕ => (1+q^n.factorization q).factorization c)
        (fun _ _ => Nat.zero_le _) (simple_data pm).1
      rw [term pm,order c cm] at le
      omega
  have count_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      (simple n).card≤n.factorization 2+1 := by
    have all:=card_odd_primeFactors_le hn
    rw [Finset.filter_ne', ←Nat.factorization_def n Nat.prime_two] at all
    exact (card_filter_le ..).trans all
  have split_abundance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      abundance (simple n)*(∏q∈repeated n,atomN (q^n.factorization q))=2/(1+((2:ℝ)⁻¹)^n.factorization 2) := by
    let f (q : ℕ):=atomN (q^n.factorization q)
    have n0:=hn.2.ne'
    have all : (∏p∈n.primeFactors,f p)=2 := by
      have num : (∏p∈n.primeFactors,(1+(p:ℝ)^n.factorization p))=2*n := by exact_mod_cast prod_eq_two_mul hn
      have den : (∏p∈n.primeFactors,(p:ℝ)^n.factorization p)=n := by exact_mod_cast prod_primeFactors_pow_self n0
      have each (p : ℕ) (mp : p∈n.primeFactors) : f p=(1+(p:ℝ)^n.factorization p)/(p:ℝ)^n.factorization p := by
        have pos : (p:ℝ)^n.factorization p≠0 := pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors mp).ne_zero)
        simp only [f,atomN,Nat.cast_pow,add_div,div_self pos,one_div];ring
      rw [prod_congr rfl each,prod_div_distrib,num,den,mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr n0)]
    have oddset : (n.primeFactors.erase 2)=simple n∪repeated n := by
      ext p
      simp only [simple,repeated,mem_union,mem_filter]
      constructor
      · intro m
        have pos : 0<n.factorization p := Finsupp.mem_support_iff.mp (show p∈n.factorization.support from mem_of_mem_erase m)
          |> Nat.pos_of_ne_zero
        by_cases one : n.factorization p=1
        · exact Or.inl ⟨m,one⟩
        · exact Or.inr ⟨m,by omega⟩
      · rintro (⟨m,_⟩|⟨m,_⟩) <;> exact m
    have sep : Disjoint (simple n) (repeated n) := by
      apply disjoint_left.mpr
      intro p a b
      have one:=(simple_data a).2.2
      have two:=(mem_filter.mp b).2
      omega
    have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn,n0⟩
    rw [←mul_prod_erase _ _ two,oddset,prod_union sep] at all
    have simpleProd : (∏q∈simple n,f q)=abundance (simple n) := prod_congr rfl
      (fun q m => by simp [f,atomN,(simple_data m).2.2])
    rw [simpleProd] at all
    have p2 : f 2=1+((2:ℝ)⁻¹)^n.factorization 2 := by simp [f,atomN]
    rw [p2] at all
    apply (eq_div_iff (by positivity)).mpr
    exact (mul_comm ..).trans all
  let samples (P : ℕ→Prop) (m n : ℕ) := P n ∧ Erdos1052.IsUnitaryPerfect n ∧ (repeated n).card=m
  let mersenne_obstruction (P : ℕ→Prop) (m : ℕ) : Prop :=
    ∃S : Set ℕ,S.Infinite ∧ (∀p∈S,p.Prime ∧ ∃s : ℕ,p+1=2^s) ∧
      ∀F : Finset ℕ,(∀p∈F,p∈S) → ∃n,samples P m n ∧ F⊆simple n
  let charged_obstruction (P : ℕ→Prop) (m : ℕ) : Prop :=
    ∃ (z : ℕ) (S : Set ℕ),z.Prime ∧ S.Infinite ∧ (∀p∈S,p.Prime ∧ z∣p+1) ∧
      ∀F : Finset ℕ,(∀p∈F,p∈S) → ∃n,samples P m n ∧ z∈repeated n ∧ F⊆simple n
  let paths_obstruction (P : ℕ→Prop) (m : ℕ) : Prop :=
    ∃u w : ℕ→ℕ,(∀i,(u i).Prime ∧ Odd (u i) ∧ link (u i) (u (i+1))) ∧
      (∀i,(w i).Prime ∧ Odd (w i) ∧ link (w i) (w (i+1))) ∧
      Disjoint (Set.range u) (Set.range w) ∧
      ∀r : ℕ,∃n,samples P m n ∧ (∀i≤r,u i∈simple n) ∧ (∀i≤r,w i∈simple n)
  have exceptional_alternatives (P : ℕ→Prop) (m : ℕ)
      (unbounded : ∀B : ℕ,∃n,samples P m n ∧ B≤(simple n).card) :
      mersenne_obstruction P m ∨ charged_obstruction P m ∨ paths_obstruction P m := by
    classical
    choose n good big using fun B => unbounded (B+1)
    let U:=Ultrafilter.of (atTop : Filter ℕ)
    let X:=fun i => simple (n i)
    let E:=fun i => repeated (n i)
    let a:=fun i => (n i).factorization 2
    have grow : Tendsto a U atTop := by
      apply tendsto_atTop.mpr
      intro B
      filter_upwards [(eventually_ge_atTop B).filter_mono (Ultrafilter.of_le _)] with i hi
      have l:=big i
      have u:=count_simple (good i).2.1
      dsimp [a];omega
    have ec (i : ℕ) : (E i).card=m := (good i).2.2
    let enum (i : ℕ) := (Fintype.equivFinOfCardEq (show Fintype.card ↥(E i)=m by simpa using ec i)).symm
    let extra (j : Fin m) (i : ℕ):= (enum i j).val^(n i).factorization (enum i j).val
    have eq (i : ℕ) : (∏j,atomN (extra j i))=∏q∈E i,atomN (q^(n i).factorization q) := by
      calc
        _ = ∏q : ↥(E i),atomN (q.val^(n i).factorization q.val) :=
          Fintype.prod_equiv (enum i) _ _ (fun _ => rfl)
        _ = ∏q∈E i,atomN (q^(n i).factorization q) := by
          change (∏q∈(E i).attach,atomN (q.val^(n i).factorization q.val))=_
          exact Finset.prod_attach (E i) (fun q => atomN (q^(n i).factorization q))
    have mass (i : ℕ) : abundance (X i)*(∏j,atomN (extra j i))=2/(1+((2:ℝ)⁻¹)^a i) := by
      rw [eq i];exact split_abundance (good i).2.1
    obtain ⟨Q,qp,lim,lt⟩:=simple_mass_limit U m extra X a grow mass
    have graph (i : ℕ) : ExceptionalGraph (X i) (E i) := (simple_base_graph (good i).2.1).1
    obtain ⟨steady,below⟩:=stable_abundance U X E m ec graph (by exact_mod_cast qp) lim lt
    let S:=persistent U X
    let T:=stableSlice U X
    have cut (k p : ℕ) : p∈T k ↔ p≤2^k ∧ p∈S := by simp only [T,S,stableSlice,mem_filter,mem_range,Nat.lt_succ_iff]
    have primes (p : ℕ) (hp : p∈S) : p.Prime ∧ Odd p := by
      obtain ⟨i,pi⟩:=(hp : ∀ᶠ i in U,p∈X i).exists
      exact (graph i).1 p pi
    let M:Set ℕ:={p | p∈S ∧ p+1=2^((p+1).factorization 2)}
    by_cases finitM : M.Finite
    · right
      have finE:=persistent_bases_finite U E m (fun i => (ec i).le)
      let D:=finE.toFinset
      let cloud (z : ℕ) : Set ℕ:={p | p∈S ∧ z∣p+1}
      by_cases clouds : ∀z∈D,(cloud z).Finite
      · right
        let C:Set ℕ:=⋃z∈(D:Set ℕ),cloud z
        have finC : C.Finite := D.finite_toSet.biUnion clouds
        have graphT (k : ℕ) := persistent_graph U X E graph
          (fun i => (simple_base_graph (good i).2.1).2) finE k
        let K:=2*finitM.toFinset.card+3*finC.toFinset.card
        have width (k : ℕ) : (starts (T k)).card≤K := by
          have ms : mersenne (T k)⊆finitM.toFinset := by
            intro p h
            obtain ⟨pm,mer⟩:=mem_filter.mp h
            exact finitM.mem_toFinset.mpr ⟨((cut k p).mp pm).2,mer⟩
          have cs : charged (T k) D⊆finC.toFinset := by
            intro p h
            obtain ⟨pm,z,ze,dv⟩:=mem_filter.mp h
            exact finC.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨z,ze,((cut k p).mp pm).2,dv⟩)
          have le:=mersenne_starts (graphT k).1 (graphT k).2
          have l:=card_le_card ms
          have r:=card_le_card cs
          change (starts (T k)).card≤2*(mersenne (T k)).card+3*(charged (T k) D).card at le
          dsimp only [K];omega
        have uniq (c : ℕ) (cm : c∈S) (p : ℕ) (pm : p∈S) (q : ℕ) (qm : q∈S) :
            link c p → link c q → p=q := by
          obtain ⟨i,ci,pi,qi⟩:=((cm : ∀ᶠ i in U,c∈X i).and (pm.and qm)).exists
          rintro ⟨s,_,ed⟩ ⟨t,_,ew⟩
          exact (graph i).2.2.2 c ci p pi q qi (ed ▸ dvd_mul_left _ _) (ew ▸ dvd_mul_left _ _)
        obtain ⟨u,w,us,ws,sep⟩:=coherent_two_rays S T cut primes uniq K width Q qp steady below
        refine ⟨u,w,fun i => ⟨(primes _ (us i).1).1,(primes _ (us i).1).2,(us i).2⟩,
          fun i => ⟨(primes _ (ws i).1).1,(primes _ (ws i).1).2,(ws i).2⟩,sep,fun r => ?_⟩
        have ui:=(Finset.eventually_all (range (r+1))).mpr (fun i _ => (us i).1)
        have wi:=(Finset.eventually_all (range (r+1))).mpr (fun i _ => (ws i).1)
        obtain ⟨k,gu,gw⟩:=(ui.and wi).exists
        exact ⟨n k,good k,fun i h => gu i (mem_range.mpr (by omega)),fun i h => gw i (mem_range.mpr (by omega))⟩
      · left
        push Not at clouds
        obtain ⟨z,zd,inf⟩:=clouds
        have zstable : ∀ᶠ i in U,z∈E i := finE.mem_toFinset.mp zd
        obtain ⟨i,zi⟩:=zstable.exists
        refine ⟨z,cloud z,(graph i).2.1 z zi,inf,fun p h => ⟨(primes p h.1).1,h.2⟩,?_⟩
        intro F subset
        have seen:=simultaneous (U:=U) (X:=X) F (fun p h => (subset p h).1)
        obtain ⟨k,zk,inc⟩:=(zstable.and seen).exists
        exact ⟨n k,good k,zk,inc⟩
    · left
      refine ⟨M,finitM,fun p h => ⟨(primes p h.1).1,_,h.2⟩,?_⟩
      intro F sub
      obtain ⟨i,hit⟩:=(simultaneous (U:=U) (X:=X) F (fun p h => (sub p h).1)).exists
      exact ⟨n i,good i,hit⟩
  let P (n : ℕ) : Prop :=
    let Z:=repeated n
    let X:=simple n
    ¬3∣n ∧ 2≤Z.card ∧
        ¬((∀z∈Z,128≤z ∧ Z.card+3≤z) ∧
          (∏z∈Z,(((z:ℚ)+1)/((z:ℚ)-2-(Z.card:ℚ))))≤2101/2097) ∧
        2000≤X.card ∧ 2000≤padicValNat 2 n ∧ 10^7894<n
  intro noM noC noP
  have bounds (m : ℕ) : ∃B : ℕ,∀n,samples P m n → (simple n).card≤B := by
    by_contra! un
    obtain ⟨n,one,_⟩:=un 0
    have m3 : 3 ≤ m := by
      rw [←one.2.2]
      exact atLeastThreeOddSquares one.2.1 one.1.1 (repeated n) (repeated_spec one.2.1.2.ne')
    rcases exceptional_alternatives P m (fun B => by
      obtain ⟨n,good,large⟩:=un B
      exact ⟨n,good,large.le⟩) with leaves|charges|paths
    · obtain ⟨A,inf,prime,seen⟩:=leaves
      exact noM ⟨m,A,m3,inf,prime,seen⟩
    · obtain ⟨z,A,zp,inf,prime,seen⟩:=charges
      exact noC ⟨m,z,A,m3,zp,inf,prime,seen⟩
    · obtain ⟨u,w,us,ws,sep,seen⟩:=paths
      exact noP ⟨m,u,w,m3,us,ws,sep,seen⟩
  choose cap certified using bounds
  refine ⟨cap,?_⟩
  intro n Z hn no3 spec two non large dy size
  have eq : repeated n=Z := by
    ext p
    exact (repeated_spec hn.2.ne' p).trans (spec p).symm
  have conditions : P n := by
    change ¬3∣n ∧ 2≤(repeated n).card ∧ _ ∧ 2000≤(simple n).card ∧ _
    rw [eq];exact ⟨no3,two,non,large,dy,size⟩
  exact certified Z.card n ⟨conditions,hn,congrArg Finset.card eq⟩


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R4_H2_R3
