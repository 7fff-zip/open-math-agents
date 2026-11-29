import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1

/-!
# Persistent Mersenne primes and two infinite disjoint ordinary chains

This reduces the Mersenne-count obligation in #51294. The normalized source
allocation is due to @RGerhardt-Pressmind (#45660).
In any one support, a simple prime p has at most one supplier q with p | q+1.
Ascending from a smooth leaf therefore doubles p−1 at each step. In a dyadic
shell two points cannot share a bottom leaf. The smooth leaf plus one is a
product of powers of 2 and 257, giving at most (k+3)^2 possibilities.
Thus the reciprocal tail from shell k on is at most 2(k²+8k+18)/2^k,
uniformly over all sizes and charges.

Take an ultrafilter along examples with growing Mersenne counts. Its
persistent primes carry the full limiting positive rational abundance,
approached strictly from below by finite cutoffs. If only finitely many
Mersenne primes persist, the cutoffs have boundedly many ordinary starts.
The persistent graph itself is then covered by finitely many deterministic
upward orbits. Unless two genuine infinite disjoint chains occur, this
support differs from a single ordinary chain by finitely many points.
This contradicts the one-sided rational gap for finite prime-path products.

The finite-state predecessor bound and original finite-width decomposition
are from #51294. The one-sided extension peels the first unfixed prime and
decreases the dyadic valuation of the rational numerator. Finite-product
arguments go back to Subbarao and Warren. CurioSAI Lab, @parton69, Codex,
gpt-6.2-astra.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1_H1_R1
open Finset Filter Topology
open scoped Classical Pointwise

/-- Exclude an infinite set of Mersenne primes whose every finite subset
occurs together at one fixed exceptional-prime allocation. -/
def H1 : Prop := ¬∃(j : ℕ) (S : Set ℕ),S.Infinite ∧
    (∀p∈S,p.Prime ∧ ∃r : ℕ,p+1=2^r) ∧
    ∀F : Finset ℕ,(∀p∈F,p∈S) → ∃(a : ℕ) (X : Finset ℕ),
      (let t:=(257^j).log2
      a%16=8 ∧ t≤a ∧ (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (∃ (e j' : ℕ) (Y : Finset ℕ),0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
        (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
        (257^e+1)*(∏p∈Y,(p+1))=2^(t+1)*257^j'*(∏p∈Y,p)) ∧
      (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*257^j*(∏p∈X,p)) ∧ F⊆X

/-- Exclude two disjoint infinite paths whose finite prefixes occur together
in sources with arbitrarily many Mersenne primes. -/
def H2 : Prop := ¬∃(j : ℕ) (u w : ℕ→ℕ),
    (∀i,(u i).Prime ∧ Odd (u i) ∧ ∃s : ℕ,0<s ∧ u (i+1)+1=2^s*u i) ∧
    (∀i,(w i).Prime ∧ Odd (w i) ∧ ∃s : ℕ,0<s ∧ w (i+1)+1=2^s*w i) ∧
    Disjoint (Set.range u) (Set.range w) ∧
    ∀r B : ℕ,∃(a : ℕ) (X : Finset ℕ),
      (let t:=(257^j).log2
      a%16=8 ∧ t≤a ∧ (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (∃ (e j' : ℕ) (Y : Finset ℕ),0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
        (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
        (257^e+1)*(∏p∈Y,(p+1))=2^(t+1)*257^j'*(∏p∈Y,p)) ∧
      (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*257^j*(∏p∈X,p)) ∧
      B ≤ (X.filter (fun p => p+1=2^((p+1).factorization 2))).card ∧
      (∀i≤r,u i∈X) ∧ (∀i≤r,w i∈X)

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
      have fin:=OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1.state_bound (fun i h => ((isPrime w) i (h.trans bad)).1) p2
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
set_option maxRecDepth 16384 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1.H1 := by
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
  have real_mass_eq {a t N : ℕ} {X : Finset ℕ} (ht : t≤a) (xp : ∀p∈X,p.Prime)
      (balance : (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*N*(∏p∈X,p)) :
      abundance X = ((N:ℝ)/2^t)/(1+(2:ℝ)⁻¹^a) := by
    have cast:=congrArg (Nat.cast : ℕ→ℝ) balance
    push_cast at cast
    have dec : (2:ℝ)^t*2^(a-t)=2^a := by rw [←pow_add,show t+(a-t)=a by omega]
    have hn (p : ℕ) (hp : p∈X) : 1+(p:ℝ)⁻¹=((p:ℝ)+1)/p := by
      have p0 : (p:ℝ)≠0 := by exact_mod_cast (xp p hp).ne_zero
      field_simp
    have np : (∏p∈X,(p:ℝ))≠0 := prod_ne_zero_iff.mpr fun p m => by exact_mod_cast (xp p m).ne_zero
    unfold abundance
    rw [prod_congr rfl hn,prod_div_distrib,inv_pow]
    field_simp
    linear_combination (2:ℝ)^t*cast+((N:ℝ)*(∏p∈X,(p:ℝ)))*dec
  let children (X : Finset ℕ) (p : ℕ) := X.filter fun c => c∣p+1
  let mersenne (X : Finset ℕ) : Finset ℕ := X.filter fun p => p+1=2^((p+1).factorization 2)
  let SimpleSource (X : Finset ℕ) (z j : ℕ) : Prop :=
    (∀p∈X,p.Prime ∧ p≠2 ∧ p≠z) ∧
    (∀c,c.Prime → c≠2 → c≠z → ∀p∈X,c∣p+1 → c∈X) ∧
    (∀c∈X,∀p∈X,∀q∈X,c∣p+1 → c∣q+1 → p=q) ∧
    (∀c∈X,∀p∈X,¬c*c∣p+1) ∧
    (X.filter (fun p => z∣p+1)).card≤j
  have source_order {X : Finset ℕ} {z j U i : ℕ} (hz : z.Prime) (Upos : 0<U)
      (hp : ∀p∈X,p.Prime) (h : U*(∏p∈X,(p+1))=2^i*z^j*(∏p∈X,p)) (c : ℕ) :
      (∑p∈X,(p+1).factorization c) ≤ (if 2=c then i else 0)+(if z=c then j else 0)+(if c∈X then 1 else 0) := by
    have f:=congrArg (fun u : ℕ => u.factorization c) h
    have p0 : (∏p∈X,p)≠0 := prod_ne_zero_iff.mpr (fun p m => (hp p m).ne_zero)
    have p1 : (∏p∈X,(p+1))≠0 := prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _)
    have root : (∏p∈X,p).factorization c=if c∈X then 1 else 0 := by
      rw [Nat.factorization_prod_apply (fun p m => (hp p m).ne_zero)]
      calc
        _ = ∑p∈X,(if p=c then 1 else 0) := sum_congr rfl (fun p m => by simp [(hp p m).factorization,Finsupp.single_apply])
        _ = _ := by simp
    rw [Nat.factorization_mul Upos.ne' p1,Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero _ hz.ne_zero)) p0,
      Nat.factorization_mul (by positivity) (pow_ne_zero _ hz.ne_zero),Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
      root,Nat.prime_two.factorization_pow,hz.factorization_pow,
      Nat.factorization_prod_apply (g:=fun p : ℕ => p+1) (S:=X) (fun p _ => Nat.succ_ne_zero _)] at f
    simp only [Finsupp.single_apply] at f
    omega
  have simple_source {X : Finset ℕ} {z j U i : ℕ} (hz : z.Prime) (hz2 : z≠2) (Upos : 0<U)
      (prop : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠z)
      (h : U*(∏p∈X,(p+1))=2^i*z^j*(∏p∈X,p)) : SimpleSource X z j := by
    classical
    have ord:=source_order hz Upos (fun p m => (prop p m).1) h
    have one (c : ℕ) (c2 : c≠2) (cz : c≠z) :
        (∑p∈X,(p+1).factorization c) ≤ if c∈X then 1 else 0 := by
      simpa [Ne.symm c2,Ne.symm cz] using ord c
    have contribution (c p : ℕ) (cp : c.Prime) (dv : c∣p+1) : 1 ≤ (p+1).factorization c :=
      cp.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    refine ⟨prop,?_,?_,?_,?_⟩
    · intro c cp c2 cz p mp dv
      by_contra miss
      have oc:=one c c2 cz
      simp only [if_neg miss] at oc
      have le:=single_le_sum (f:=fun p : ℕ => (p+1).factorization c) (fun _ _ => Nat.zero_le _) mp
      have non:=contribution c p cp dv
      omega
    · intro c mc p mp q mq cp cq
      by_contra neq
      have sm:=one c (prop c mc).2.1 (prop c mc).2.2
      simp [mc] at sm
      have sub : ({p,q}:Finset ℕ)⊆X := by simp [insert_subset_iff,mp,mq]
      have s:=sum_le_sum_of_subset_of_nonneg (f:=fun v : ℕ => (v+1).factorization c) sub (fun _ _ _ => Nat.zero_le _)
      simp [neq] at s
      have a:=contribution c p (prop c mc).1 cp
      have b:=contribution c q (prop c mc).1 cq
      omega
    · intro c mc p mp div
      have sm:=one c (prop c mc).2.1 (prop c mc).2.2
      simp [mc] at sm
      have atLeastTwo : 2 ≤ (p+1).factorization c := ((prop c mc).1.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp
        (by simpa [pow_two] using div)
      have le:=single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) mp
      omega
    · have nz : z∉X := fun m => (prop z m).2.2 rfl
      have zcap:=ord z
      simp [Ne.symm hz2,nz] at zcap
      calc
        _ = ∑p∈X,(if z∣p+1 then 1 else 0) := by simp
        _  ≤  _ := sum_le_sum fun p m => by split_ifs with d; exact contribution z p hz d;exact Nat.zero_le _
        _  ≤  _ := zcap
  have distinct_supplier {X : Finset ℕ} {z j : ℕ} (C : SimpleSource X z j) :
      ∀p∈X,∀q∈X,∀u∈X,link p q → link p u → q=u := by
    rintro p hp q hq u hu ⟨s,_,qs⟩ ⟨t,_,us⟩
    exact C.2.2.1 p hp q hq u hu (qs ▸ dvd_mul_left _ _) (us ▸ dvd_mul_left _ _)
  have power_two {v : ℕ} (h0 : v≠0) (only : ∀p,p.Prime → p∣v → p=2) :
      ∃s : ℕ, v=2^s := by
    obtain ⟨s,m,nd,eq⟩:=Nat.exists_eq_pow_mul_and_not_dvd h0 2 (by decide)
    have m1 : m=1 := by
      by_contra notone
      obtain ⟨p,pr,d⟩:=Nat.exists_prime_and_dvd notone
      have x:=only p pr (d.trans (eq ▸ dvd_mul_left _ _))
      exact nd (x ▸ d)
    exact ⟨s,by simpa [m1] using eq⟩
  let leaves (X : Finset ℕ) := X.filter fun q => (children X q).card=0
  let branches (X : Finset ℕ) := X.filter fun q => 2 ≤ (children X q).card
  have branch_count {X : Finset ℕ} {z j : ℕ} (C : SimpleSource X z j) :
      (branches X).card ≤ (leaves X).card := by
    classical
    have disjoint : (X:Set ℕ).PairwiseDisjoint (children X) := by
      intro p mp q mq ne
      apply disjoint_left.mpr
      intro c cp cq
      obtain ⟨mc,dp⟩:=mem_filter.mp cp
      exact ne (C.2.2.1 c mc p mp q mq dp (mem_filter.mp cq).2)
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
  have mersenne_starts {X : Finset ℕ} {z j : ℕ} (C : SimpleSource X z j) :
      (starts X).card ≤ 2*(mersenne X).card+3*j := by
    classical
    let charged:=X.filter fun p => z∣p+1
    have charge_budget : charged.card ≤ j := C.2.2.2.2
    have uncharged (p : ℕ) (hp : p∈X) (no : p∉charged) : ¬z∣p+1 :=
      fun d => no (mem_filter.mpr ⟨hp,d⟩)
    have leaf_cover : leaves X⊆mersenne X ∪ charged := by
      intro p m
      obtain ⟨hp,zero⟩:=mem_filter.mp m
      by_cases ch : p∈charged
      · exact mem_union_right _ ch
      have dz:=uncharged p hp ch
      obtain ⟨s,ds⟩:=power_two (Nat.succ_ne_zero p) (by
        intro q hq dv
        by_contra q2
        have qz : q≠z := fun e => dz (e ▸ dv)
        have mq:=C.2.1 q hq q2 qz p hp dv
        have pos:=card_pos.mpr (show (children X p).Nonempty from ⟨q,mem_filter.mpr ⟨mq,dv⟩⟩)
        omega)
      apply mem_union_left _ (mem_filter.mpr ⟨hp,?_⟩)
      change p+1=2^s at ds
      rw [ds,Nat.prime_two.factorization_pow]
      simp
    have singular {p : ℕ} (hp : p∈X) (dz : ¬z∣p+1) (one : (children X p).card=1) :
        ∃ c∈X,link c p := by
      obtain ⟨c,cs⟩:=card_eq_one.mp one
      obtain ⟨hc,div⟩:=mem_filter.mp (show c∈children X p by simp [cs])
      obtain ⟨v,eq⟩:=div
      have v0 : v≠0 := by rintro rfl;simp at eq
      obtain ⟨s,vs⟩:=power_two v0 (by
        intro q hq d
        by_contra q2
        have dv : q∣p+1 := d.trans (eq ▸ dvd_mul_left _ _)
        have qz : q≠z := fun e => dz (e ▸ dv)
        have mq:=C.2.1 q hq q2 qz p hp dv
        have inc : q∈children X p := mem_filter.mpr ⟨mq,dv⟩
        have same : q=c := by simpa [cs] using inc
        subst q
        obtain ⟨u,ue⟩:=d
        exact C.2.2.2.1 c hc p hp ⟨u,by rw [eq,ue];ring⟩)
      have form : p+1=2^s*c := by rw [eq,vs,mul_comm]
      have pos : 0<s := by
        by_contra! sz
        have eq1 : p+1=c := by simpa [show s=0 by omega] using form
        obtain ⟨v,hv⟩:=(C.1 p hp).1.odd_of_ne_two (C.1 p hp).2.1
        obtain ⟨u,hu⟩:=(C.1 c hc).1.odd_of_ne_two (C.1 c hc).2.1
        omega
      exact ⟨c,hc,s,pos,form⟩
    have all : starts X⊆(leaves X∪branches X)∪charged := by
      intro p h
      obtain ⟨hp,none⟩:=mem_starts.mp h
      by_cases ch : p∈charged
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
    omega
  let GrahamGraph (X : Finset ℕ) (z : ℕ) : Prop :=
    (∀p∈X,p.Prime ∧ Odd p) ∧
    (∀q,q.Prime → q≠2 → q≠z → ∀p∈X,q∣p+1 → q∈X) ∧
    (∀q∈X,∀p∈X,∀r∈X,q∣p+1 → q∣r+1 → p=r)
  have sourceGraph {X : Finset ℕ} {z j : ℕ} (C : SimpleSource X z j) : GrahamGraph X z :=
    ⟨fun p m => ⟨(C.1 p m).1,(C.1 p m).1.odd_of_ne_two (C.1 p m).2.1⟩,C.2.1,C.2.2.1⟩
  let shell (X : Finset ℕ) (k : ℕ) := X.filter (fun p => 2^k≤p-1 ∧ p-1<2^(k+1))
  have advance {p q : ℕ} (po : Odd p) (qo : Odd q) (dv : q∣p+1) : 2*q≤p+1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (qo.coprime_two_left.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp po.add_one) dv)
  have leaf_form {X : Finset ℕ} {z : ℕ} (C : GrahamGraph X z) (p : ℕ) (pm : p∈X)
      (leaf : ∀q∈X,¬q∣p+1) : ∃s t : ℕ,p+1=2^s*z^t := by
    apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_mul_pow_of_odd_primes_eq (by omega)
    intro q qp q2 dv
    by_contra nz
    exact leaf q (C.2.1 q qp q2 nz p pm dv) dv
  have from_leaf {X : Finset ℕ} {z : ℕ} (C : GrahamGraph X z) :
      ∃ up : ℕ→ℕ, ∀p∈X,∃b∈X,(∃s t : ℕ,b+1=2^s*z^t) ∧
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
        dsimp only [up];rw [dif_pos ex];exact C.2.2 q hq _ ex.choose_spec.1 p hp ex.choose_spec.2 dv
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
  have graham_shell_card {X : Finset ℕ} {z : ℕ} (C : GrahamGraph X z) (zp : 2≤z) (k : ℕ) :
      (shell X k).card ≤ (k+3)^2 := by
    classical
    obtain ⟨up,reach⟩:=from_leaf C
    let base (p : ℕ) := if h : p∈X then (reach p h).choose else 0
    have source (p : ℕ) (pm : p∈X) : base p∈X ∧ (∃s t : ℕ,base p+1=2^s*z^t) ∧
        ∃d : ℕ,up^[d] (base p)=p ∧ (∀i≤d,up^[i] (base p)∈X) ∧
          (∀i<d,2*(up^[i] (base p)-1)≤up^[i+1] (base p)-1) := by
      simp only [base,dif_pos pm];exact (reach p pm).choose_spec
    let rootCandidates:=((range (k+3))×ˢ(range (k+3))).image (fun e : ℕ×ℕ => 2^e.1*z^e.2-1)
    have to_univ {p : ℕ} (pm : p∈shell X k) : base p∈rootCandidates := by
      obtain ⟨m,lo,hi⟩ := mem_filter.mp pm
      obtain ⟨bm,⟨s,t,form⟩,d,hit,_,growth⟩:=source p m
      have monotone:=values_mono growth (i:=0) (j:=d) (Nat.zero_le _) le_rfl
      rw [hit,Function.iterate_zero_apply] at monotone
      have b2:=(C.1 _ bm).1.two_le
      have bound : base p+1<2^(k+3) := by
        have plus : 2^(k+3)=4*2^(k+1) := by rw [show k+3=k+1+2 by omega,pow_add];ring
        have pos : 0<2^(k+1) := by positivity
        omega
      have lowerS : 2^s≤base p+1 := form ▸ Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0<z) _)
      have lowerT : 2^t≤base p+1 := (Nat.pow_le_pow_left zp _).trans (form ▸ Nat.le_mul_of_pos_left _ (by positivity))
      have se : s<k+3 := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (lowerS.trans_lt bound)
      have te : t<k+3 := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (lowerT.trans_lt bound)
      exact mem_image.mpr ⟨(s,t),mem_product.mpr ⟨mem_range.mpr se,mem_range.mpr te⟩,by simp [←form]⟩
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
    exact count.trans ((card_image_le).trans (by simp [pow_two]))
  let upperSlice (X : Finset ℕ) (k : ℕ) := X.filter (fun p => 2^k≤p-1)
  let reciprocalError (k : ℕ) : ℝ :=
    2*((k:ℝ)^2+8*k+18)/2^k
  have reciprocalError_pos (k : ℕ) : 0<reciprocalError k := by unfold reciprocalError;positivity
  have shell_weight {X : Finset ℕ} {z : ℕ} (C : GrahamGraph X z) (zp : 2≤z) (k : ℕ) :
      (∑p∈shell X k,(p:ℝ)⁻¹)≤((k:ℝ)+3)^2/2^k := by
    have cut (p : ℕ) (pm : p∈shell X k) : (p:ℝ)⁻¹≤1/(2:ℝ)^k := by
      have le : 2^k≤p := (mem_filter.mp pm).2.1.trans (Nat.sub_le _ _)
      rw [one_div];exact inv_anti₀ (by positivity) (by exact_mod_cast le)
    calc
      _ ≤ ∑_p∈shell X k,(1/(2:ℝ)^k) := sum_le_sum cut
      _ = ((shell X k).card:ℝ)/2^k := by simp [div_eq_mul_inv]
      _ ≤ _ := by gcongr;exact_mod_cast graham_shell_card C zp k
  have error_step (k : ℕ) :
      ((k:ℝ)+3)^2/2^k+reciprocalError (k+1)=reciprocalError k := by
    unfold reciprocalError;push_cast;rw [pow_succ];field_simp;ring
  have graham_reciprocal_tail {X : Finset ℕ} {z : ℕ} (C : GrahamGraph X z) (zp : 2≤z) (k : ℕ) :
      (∑p∈upperSlice X k,(p:ℝ)⁻¹)≤reciprocalError k := by
    have bound (n : ℕ) : ∀j : ℕ,upperSlice X (j+n)=∅ →
        (∑p∈upperSlice X j,(p:ℝ)⁻¹)≤reciprocalError j := by
      induction n with
      | zero =>
        intro j h
        change upperSlice X j=∅ at h
        rw [h,sum_empty];exact (reciprocalError_pos j).le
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
        exact (add_le_add (shell_weight C zp j) rest).trans_eq (error_step j)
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
  have reciprocalError_tendsto : Tendsto reciprocalError atTop (𝓝 0) := by
    have base : ‖(1/2:ℝ)‖<1 := by norm_num
    have a:= (summable_pow_mul_geometric_of_norm_lt_one 2 base).tendsto_atTop_zero
    have b:= (summable_pow_mul_geometric_of_norm_lt_one 1 base).tendsto_atTop_zero
    have c:=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
    have h := ((a.add (b.const_mul 8)).add (c.const_mul 18)).const_mul 2
    simp only [mul_zero,add_zero] at h
    apply h.congr
    intro k
    dsimp [reciprocalError]
    rw [one_div,inv_pow,pow_one]
    ring
  let lowerSlice (X : Finset ℕ) (k : ℕ) := X.filter (fun p => p-1<2^k)
  let logMass (X : Finset ℕ) : ℝ := ∑p∈X,Real.log (1+(p:ℝ)⁻¹)
  have logMass_eq (X : Finset ℕ) : logMass X=Real.log (abundance X) := by
    unfold logMass abundance
    rw [Real.log_prod (fun _ _ => by positivity)]
  have logMass_slice {X : Finset ℕ} {z : ℕ} (C : GrahamGraph X z) (zp : 2≤z) (k : ℕ) :
      logMass X≤logMass (lowerSlice X k)+reciprocalError k := by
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
      _ ≤ _ := add_le_add (le_refl _) ((sum_le_sum (fun i _ => logterm i)).trans (graham_reciprocal_tail C zp k))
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
  have abundance_pos (X : Finset ℕ) : 0<abundance X := by unfold abundance;positivity
  have abundance_mono {X Y : Finset ℕ} (sub : X⊆Y) : abundance X≤abundance Y :=
    prod_le_prod_of_subset_of_one_le sub (fun p _ => (by positivity)) (fun p _ _ => (by simp))
  have stable_abundance {ι : Type} (U : Ultrafilter ι) (X : ι→Finset ℕ) {z : ℕ}
      (zp : 2≤z) (graph : ∀i,GrahamGraph (X i) z)
      {R : ℝ} (rp : 0<R) (lim : Tendsto (fun i => abundance (X i)) U (𝓝 R))
      (below : ∀ᶠ i in U,abundance (X i)<R) :
      Tendsto (fun k => abundance (stableSlice U X k)) atTop (𝓝 R) ∧
        ∀k,abundance (stableSlice U X k)<R := by
    have low (k : ℕ) : abundance (stableSlice U X k)<R := by
      obtain ⟨i,match',lt⟩:=((stableSlice_agrees U X k).and below).exists
      exact (abundance_mono (match' ▸ (filter_subset _ (X i)))).trans_lt lt
    have ll : Tendsto (fun i => logMass (X i)) U (𝓝 (Real.log R)) := by
      simpa only [logMass_eq,Function.comp_def] using (Real.continuousAt_log rp.ne').tendsto.comp lim
    have high (k : ℕ) : Real.log R≤logMass (stableSlice U X k)+reciprocalError k := by
      apply le_of_tendsto ll
      filter_upwards [stableSlice_agrees U X k] with i agree
      exact agree ▸ (logMass_slice (graph i) zp k)
    have bottom (k : ℕ) : logMass (stableSlice U X k)≤Real.log R := by
      rw [logMass_eq];exact (Real.log_lt_log (abundance_pos _) (low k)).le
    have min_lim : Tendsto (fun k => Real.log R-reciprocalError k) atTop (𝓝 (Real.log R)) := by
      simpa [Pi.sub_def] using (tendsto_const_nhds (x:=Real.log R)).sub reciprocalError_tendsto
    have cut_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le min_lim tendsto_const_nhds
      (fun k => by linarith [high k] : ∀k,Real.log R-reciprocalError k≤logMass (stableSlice U X k)) bottom
    refine ⟨?_,low⟩
    have exp := Real.continuous_exp.continuousAt.tendsto.comp cut_lim
    simpa [Function.comp_def,logMass_eq,Real.exp_log (abundance_pos _),Real.exp_log rp] using exp
  have restrictBelow {X : Finset ℕ} {z j : ℕ} (C : SimpleSource X z j) (k : ℕ) :
      SimpleSource (lowerSlice X k) z j := by
    have xs : lowerSlice X k⊆X := filter_subset _ _
    refine ⟨fun p m => C.1 p (xs m),?_,fun c hc p hp q hq => C.2.2.1 c (xs hc) p (xs hp) q (xs hq),
      fun c hc p hp => C.2.2.2.1 c (xs hc) p (xs hp),?_⟩
    · intro q qp q2 qz p pm dv
      have qx:=C.2.1 q qp q2 qz p (xs pm) dv
      have o:=(C.1 p (xs pm)).1.odd_of_ne_two (C.1 p (xs pm)).2.1
      have le : 2*q≤p+1 := Nat.le_of_dvd (Nat.succ_pos _) ((qp.odd_of_ne_two q2).coprime_two_left.mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp o.add_one) dv)
      have lower:=qp.two_le
      have ph:=(mem_filter.mp pm).2
      exact mem_filter.mpr ⟨qx,by omega⟩
    · exact (card_le_card (filter_subset_filter _ xs)).trans C.2.2.2.2
  have stable_simple_source {ι : Type} {U : Ultrafilter ι} {X : ι→Finset ℕ} {z j : ℕ}
      (C : ∀i,SimpleSource (X i) z j) (k : ℕ) : SimpleSource (stableSlice U X k) z j := by
    obtain ⟨i,eq⟩:=(stableSlice_agrees U X k).exists
    exact eq ▸ restrictBelow (C i) k
  let Eligible (j a : ℕ) (X : Finset ℕ) : Prop :=
    let t := (257^j).log2
    a%16=8 ∧ t≤a ∧ (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧
    (∃ (e j' : ℕ) (Y : Finset ℕ), 0<e ∧ Even e ∧ j+j'=e ∧ Disjoint X Y ∧
      (5∈X ∨ 5∈Y) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (257^e+1)*(∏p∈Y,(p+1))=2^(t+1)*257^j'*(∏p∈Y,p)) ∧
    (2^a+1)*(∏p∈X,(p+1))=2^(a-t)*257^j*(∏p∈X,p)
  have source_card {a j : ℕ} {X : Finset ℕ} (h : Eligible j a X) : X.card≤a := by
    let t:=(257^j).log2
    have xp:=h.2.2.1
    have dx:=h.2.2.2.2
    have oddp : ∀p∈X,Odd p := fun p m => (xp p m).1.odd_of_ne_two (xp p m).2.1
    have fixed : 2^X.card∣∏p∈X,(p+1) := by
      rw [←prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun p m => even_iff_two_dvd.mp (oddp p m).add_one)
    have rhs : 2^X.card∣2^(a-t)*(257^j*(∏p∈X,p)) := by
      rw [←mul_assoc,←dx]
      exact dvd_mul_of_dvd_right fixed _
    have od : Odd (∏p∈X,p) := X.prod_induction id Odd (fun _ _ hx hy => hx.mul hy) (by decide) oddp
    have others : Odd (257^j*(∏p∈X,p)) := ((by decide : Odd (257:ℕ)).pow).mul od
    have dv := (others.coprime_two_left.pow_left X.card).dvd_of_dvd_mul_right rhs
    exact ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp dv).trans (Nat.sub_le _ _)
  intro noLeaves noPaths j
  by_contra! un
  have samples (B : ℕ) : ∃v : ℕ×Finset ℕ, Eligible j v.1 v.2 ∧ B≤v.1 ∧ B ≤ (mersenne v.2).card := by
    obtain ⟨a,X,h,large⟩:=un B
    have boundX : (mersenne X).card≤a := (card_le_card (filter_subset _ _)).trans (source_card h)
    exact ⟨(a,X),h,large.le.trans boundX,large.le⟩
  choose v good grow huge using samples
  let U:=Ultrafilter.of (atTop : Filter ℕ)
  let Xn:=fun i => (v i).2
  let Q:ℚ:=257^j/2^((257^j).log2)
  have qp : 0<Q := by dsimp [Q];positivity
  have source (i : ℕ) : SimpleSource (Xn i) 257 j :=
    simple_source (by norm_num) (by decide) (Nat.succ_pos _) (good i).2.2.1 (good i).2.2.2.2
  have mass (i : ℕ) : abundance (Xn i)=(Q:ℝ)/(1+((2:ℝ)⁻¹)^((v i).1)) := by
    simpa [Q] using real_mass_eq (good i).2.1 (fun p m => ((good i).2.2.1 p m).1) (good i).2.2.2.2
  have high (B : ℕ) : ∀ᶠ i in U,B ≤ (mersenne (Xn i)).card :=
    ((eventually_ge_atTop B).filter_mono (Ultrafilter.of_le _)).mono (fun i h => h.trans (huge i))
  let S:Set ℕ:={p | p∈persistent U Xn ∧ p+1=2^((p+1).factorization 2)}
  by_cases finite : S.Finite
  · have ga : Tendsto (fun i => (v i).1) U atTop := by
      apply tendsto_atTop.mpr;intro B
      exact ((eventually_ge_atTop B).filter_mono (Ultrafilter.of_le _)).mono (fun i h => h.trans (grow i))
    have decay : Tendsto (fun i => ((2:ℝ)⁻¹)^((v i).1)) U (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp ga
    have den : Tendsto (fun i => 1+((2:ℝ)⁻¹)^((v i).1)) U (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add decay
    have lim : Tendsto (fun i => abundance (Xn i)) U (𝓝 (Q:ℝ)) := by
      have t:= (tendsto_const_nhds (x:=(Q:ℝ))).div den (by norm_num)
      have t' : Tendsto (fun i => (Q:ℝ)/(1+((2:ℝ)⁻¹)^((v i).1))) U (𝓝 (Q:ℝ)) := by simpa [Pi.div_def] using t
      exact t'.congr (fun i => (mass i).symm)
    have rp : (0:ℝ)<Q := by exact_mod_cast qp
    have lt (i : ℕ) : abundance (Xn i)<(Q:ℝ) := by
      rw [mass i]
      exact div_lt_self rp (lt_add_of_pos_right _ (by positivity))
    let T:=stableSlice U Xn
    obtain ⟨stable_lim,strict⟩:=stable_abundance U Xn (by decide : 2≤257) (fun i => sourceGraph (source i)) rp lim (Eventually.of_forall lt)
    let K:=2*finite.toFinset.card+3*j
    have C (k : ℕ) : SimpleSource (T k) 257 j := stable_simple_source source k
    have bound (k : ℕ) : (starts (T k)).card≤K := by
      have sub : mersenne (T k)⊆finite.toFinset := by
        intro p m
        obtain ⟨ps,ms⟩:=mem_filter.mp m
        exact finite.mem_toFinset.mpr ⟨(mem_filter.mp ps).2,ms⟩
      have b:=card_le_card sub
      exact (mersenne_starts (C k)).trans (by dsimp [K];omega)
    have cut (k p : ℕ) : p∈T k ↔ p≤2^k ∧ p∈persistent U Xn := by
      simp only [T,stableSlice,mem_filter,mem_range,Nat.lt_succ_iff]
    have primes (p : ℕ) (h : p∈persistent U Xn) : p.Prime ∧ Odd p := by
      obtain ⟨i,m⟩:=(h : ∀ᶠ i in U,p∈Xn i).exists
      exact (sourceGraph (source i)).1 p m
    have uniq (p : ℕ) (hp : p∈persistent U Xn) (q : ℕ) (hq : q∈persistent U Xn)
        (r : ℕ) (hr : r∈persistent U Xn) : link p q → link p r → q=r := by
      obtain ⟨i,px,qx,rx⟩:=((hp : ∀ᶠ i in U,p∈Xn i).and (hq.and hr)).exists
      exact distinct_supplier (source i) p px q qx r rx
    obtain ⟨u,w,us,ws,sep⟩:=coherent_two_rays (persistent U Xn) T cut primes uniq K bound Q qp stable_lim strict
    apply noPaths
    refine ⟨j,u,w,fun i => ⟨(primes _ (us i).1).1,(primes _ (us i).1).2,(us i).2⟩,
      fun i => ⟨(primes _ (ws i).1).1,(primes _ (ws i).1).2,(ws i).2⟩,sep,fun r B => ?_⟩
    have ui := (Finset.eventually_all (range (r+1))).mpr (fun i _ => (us i).1)
    have wi := (Finset.eventually_all (range (r+1))).mpr (fun i _ => (ws i).1)
    obtain ⟨k,b,gu,gw⟩:=((high B).and (ui.and wi)).exists
    exact ⟨(v k).1,Xn k,good k,b,fun i h => gu i (mem_range.mpr (by omega)),
      fun i h => gw i (mem_range.mpr (by omega))⟩
  · apply noLeaves
    refine ⟨j,S,finite,?_,?_⟩
    · rintro p ⟨hp,eq⟩
      obtain ⟨i,m⟩:=(hp : ∀ᶠ i in U,p∈Xn i).exists
      exact ⟨((source i).1 p m).1,_,eq⟩
    · intro F contained
      obtain ⟨i,all⟩:=(simultaneous (U:=U) (X:=Xn) F (fun p hp => (contained p hp).1)).exists
      exact ⟨(v i).1,Xn i,good i,all⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R1_H1_R1
