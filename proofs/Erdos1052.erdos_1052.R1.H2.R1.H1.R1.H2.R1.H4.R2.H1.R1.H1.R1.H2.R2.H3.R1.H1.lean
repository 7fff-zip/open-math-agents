import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1

-- Proof Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H2.R2.H3.R1.H1
-- Credit: @RGerhardt-Pressmind

/-!
# Uniform bounds from a bounded number of consecutive divisibility failures

Every support is split at consecutive pairs for which the larger prime plus
one is not a dyadic multiple of the smaller prime. On each resulting run,
the inverse product above a prime has deficit bounded by a constant divided
by that prime. This bounds the odd integral remainder of every partial
run. The finite-state argument bounds its length, so the complete run can
be absorbed before continuing. Counting odd prime factors bounds the number
of runs in terms of the given gap count and the fixed odd numerator.

The finite-state lemma at the beginning comes from
`research/Erdos1052/Weight257DivisibilityGaps.lean`, commit
`d08301056b28d3ea843be911bb1688d425091861`.
-/

namespace OMA.Weight257PureRuns.State
theorem two_part_unique {k l u v : ℕ} (ou : Odd u) (ov : Odd v)
    (eq : 2^k*u=2^l*v) : k=l ∧ u=v := by
  obtain ⟨x,hx⟩ := ou
  obtain ⟨y,hy⟩ := ov
  have un : u≠0 := by omega
  have vn : v≠0 := by omega
  have fe := congrArg (fun t:ℕ => t.factorization 2) eq
  change (2^k*u).factorization 2=(2^l*v).factorization 2 at fe
  rw [Nat.factorization_mul (by positivity) un, Nat.factorization_mul (by positivity) vn,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ u by omega),
    Nat.factorization_eq_zero_of_not_dvd (show ¬2 ∣ v by omega)] at fe
  have z : k=l := by omega
  subst l
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) eq⟩

/-- The states along the path are the odd remainder and the current prime
modulo the first prime. All states are distinct. -/
theorem path_length {D n : ℕ} {p b k : ℕ→ℕ}
    (first : (p 0).Prime) (oddFirst : 2 < p 0)
    (bounded : ∀ i ≤ n, Odd (b i) ∧ b i ≤ D)
    (past : ∀ i < n,2^(k i)*b i=D+b (i+1))
    (step : ∀ i < n,2^(k i)*p i=p (i+1)+1)
    (fresh : ∀ i, 0 < i → i ≤ n → ¬p 0 ∣ p i) :
    n+1 ≤ (D+1)*(p 0) := by
  let : Fact (p 0).Prime := ⟨first⟩
  have nonzero : (2 : ZMod (p 0))≠0 := by
    intro h
    have dvd := (ZMod.natCast_eq_zero_iff 2 (p 0)).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by decide : 0 < 2) dvd
    omega
  have backward (i j : ℕ) (ni : i < n) (nj : j < n)
      (re : b (i+1)=b (j+1))
      (cong : (p (i+1) : ZMod (p 0))=p (j+1)) :
      b i=b j ∧ (p i : ZMod (p 0))=p j := by
    have f : 2^(k i)*b i=2^(k j)*b j := by rw [past i ni,past j nj,re]
    obtain ⟨ex,old⟩ := two_part_unique (bounded i ni.le).1 (bounded j nj.le).1 f
    have h1 : (2 : ZMod (p 0))^(k i)*p i=p (i+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod (p 0))) (step i ni)
      simpa using lift
    have h2 : (2 : ZMod (p 0))^(k j)*p j=p (j+1)+1 := by
      have lift := congrArg (fun m : ℕ => (m : ZMod (p 0))) (step j nj)
      simpa using lift
    refine ⟨old,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (k j) nonzero)
    rw [←ex,h1,cong,ex,←h2]
  have separate : ∀ i j,i ≤ j → j ≤ n → b i=b j →
      (p i : ZMod (p 0))=p j → i=j := by
    intro i
    induction i with
    | zero =>
      intro j _ hj _ hc
      by_contra ne
      have h0 : (p j : ZMod (p 0))=0 := by rw [←hc]; exact ZMod.natCast_self (p 0)
      exact fresh j (by omega) hj ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    | succ i ih =>
      intro j le hj hb hc
      obtain ⟨t,rfl⟩ : ∃t,j=t+1 := ⟨j-1,by omega⟩
      obtain ⟨be,pe⟩ := backward i t (by omega) (by omega) hb hc
      exact congrArg Nat.succ (ih t (by omega) (by omega) be pe)
  let state (i : Fin (n+1)) : Fin (D+1) × ZMod (p 0) :=
    (⟨b i,Nat.lt_succ_of_le (bounded i (by omega)).2⟩,p i)
  have one_to_one : Function.Injective state := by
    intro i j equal
    have hb := congrArg (fun u : Fin (D+1) × ZMod (p 0) => u.1.val) equal
    have hp := congrArg Prod.snd equal
    change b i=b j at hb
    change (p i : ZMod (p 0))=p j at hp
    apply Fin.ext
    rcases le_total i.val j.val with le|le
    · exact separate i j le (by omega) hb hp
    · exact (separate j i le (by omega) hb.symm hp.symm).symm
  have count := Fintype.card_le_of_injective state one_to_one
  simpa using count

end OMA.Weight257PureRuns.State

/- A dyadic successor block with positive odd endpoint errors bounded by
a common constant, even when there are further blocks in the support. -/
namespace OMA.Weight257PureRuns
open Finset

theorem bounded_path_length {K B n : ℕ} {p b k : ℕ→ℕ}
    (prime : ∀i ≤ n,(p i).Prime ∧ 2 < p i) (mono : StrictMono p)
    (odd : ∀i ≤ n,Odd (b i)) (cap : ∀i ≤ n,b i ≤ B)
    (pos : ∀i < n,0 < k i)
    (err : ∀i < n,2^(k i)*b i=K+b (i+1))
    (step : ∀i < n,2^(k i)*p i=p (i+1)+1) :
    n ≤ (K+1)*p 0+B := by
  classical
  have short (m : ℕ) (mn : m ≤ n) (all : ∀i ≤ m,b i ≤ K) : m+1 ≤ (K+1)*p 0 :=
    State.path_length (prime 0 (by omega)).1 (prime 0 (by omega)).2
      (fun i hi => ⟨odd i (by omega),all i hi⟩) (fun i hi => err i (by omega))
      (fun i hi => step i (by omega))
      (fun i hi him dv => (mono hi).ne
        ((Nat.prime_dvd_prime_iff_eq (prime 0 (by omega)).1 (prime i (by omega)).1).mp dv))
  by_cases all : ∀i ≤ n,b i ≤ K
  · have := short n le_rfl all
    omega
  push Not at all
  let s := Nat.find all
  obtain ⟨sn,ex⟩ : s ≤ n ∧ K < b s := Nat.find_spec all
  have start : s ≤ (K+1)*p 0 := by
    by_cases z : s=0
    · omega
    have old := short (s-1) (by omega) (fun i hi => by
      have no := Nat.find_min all (show i < s by omega)
      omega)
    omega
  have rise (i : ℕ) (hi : s+i ≤ n) : b s+i ≤ b (s+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have old := ih (by omega)
      have si : s+i < n := by omega
      have pw : 2 ≤ (2:ℕ)^(k (s+i)) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (pos _ si)
      have mul := Nat.mul_le_mul_right (b (s+i)) pw
      have recurrence := err _ si
      rw [←Nat.add_assoc s i 1]
      omega
  have endcap := cap n le_rfl
  have total := rise (n-s) (by omega)
  rw [Nat.add_sub_of_le sn] at total
  omega

structure Run where
  n : ℕ
  p : ℕ → ℕ
  k : ℕ → ℕ
  mono : StrictMono p
  prime : ∀i ≤ n,(p i).Prime ∧ 2 < p i
  step : ∀i < n,2^(k i)*p i=p (i+1)+1

namespace Run

theorem kpos (r : Run) {i : ℕ} (hi : i < r.n) : 0 < r.k i := by
  have grow := r.mono (Nat.lt_add_one i)
  have e := r.step i hi
  by_contra! z
  simp [show r.k i=0 by omega] at e
  omega

theorem two_le (r : Run) (i : ℕ) : 2 ≤ r.p i :=
  (Nat.le_of_lt (r.prime 0 (Nat.zero_le _)).2).trans (r.mono.monotone (Nat.zero_le i))

theorem doubled (r : Run) {i : ℕ} (hi : i < r.n) : 2*r.p i ≤ r.p (i+1)+1 := by
  rw [←r.step i hi]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (r.kpos hi))

def invPart (r : Run) (i : ℕ) : ℕ → ℚ
  | 0 => 1
  | t+1 => (r.p i : ℚ)/(r.p i+1) * invPart r (i+1) t

def inv (r : Run) : ℚ := r.invPart 0 (r.n+1)

theorem inv_interval (r : Run) (i t : ℕ) :
    0 < r.invPart i t ∧ r.invPart i t ≤ 1 := by
  induction t generalizing i with
  | zero => simp [invPart]
  | succ t ih =>
    have ppos : (0:ℚ) < r.p i := by exact_mod_cast (show 0 < r.p i by have := r.two_le i; omega)
    have qpos : (0:ℚ) < r.p i+1 := by positivity
    have z := ih (i+1)
    exact ⟨mul_pos (div_pos ppos qpos) z.1, (mul_le_mul_of_nonneg_left z.2
      (div_nonneg ppos.le qpos.le)).trans (by simpa using (div_le_one qpos).mpr (by linarith : (r.p i : ℚ) ≤ r.p i+1))⟩

theorem inv_floor (r : Run) (i t : ℕ) (endp : i+t ≤ r.n+1) :
    ((r.p i:ℚ)-1)/(r.p i+1) ≤ r.invPart i t := by
  have non (j : ℕ) : (0:ℚ) < r.p j := by
    have := r.two_le j
    exact_mod_cast (show 0 < r.p j by omega)
  induction t generalizing i with
  | zero =>
    change _ ≤ 1
    apply (div_le_one (by positivity)).mpr
    linarith
  | succ t ih =>
    cases t with
    | zero =>
      simp only [invPart,mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    | succ t =>
      have h := ih (i+1) (by omega)
      change _ ≤ (r.p i:ℚ)/(r.p i+1)*r.invPart (i+1) (t+1)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
      have edge : (2:ℚ)*r.p i ≤ r.p (i+1)+1 := by exact_mod_cast r.doubled (show i < r.n by omega)
      have p1 : (0:ℚ) < r.p i+1 := by positivity
      have p2 : (0:ℚ) < r.p (i+1)+1 := by positivity
      rw [←mul_div_assoc]
      apply (le_div_iff₀ p2).mpr
      rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ p1.le
      nlinarith only [edge]

end Run
end OMA.Weight257PureRuns

namespace OMA.Weight257PureRuns
open Finset

namespace Run

theorem inv_split (r : Run) (s i t : ℕ) :
    r.invPart s (i+t)=r.invPart s i * r.invPart (s+i) t := by
  induction i generalizing s with
  | zero => simp [invPart]
  | succ i ih =>
    rw [Nat.succ_add,invPart,invPart,ih]
    have z : s+1+i=s+(i+1) := by omega
    rw [z,mul_assoc]

def bits (r : Run) (i : ℕ) : ℕ := ∑t∈Finset.range i,r.k t

theorem inv_prefix (r : Run) (i : ℕ) (hi : i ≤ r.n) :
    r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i))=r.p i := by
  induction i with
  | zero =>
    simp [invPart,bits,show (r.p 0:ℚ)+1≠0 by positivity]
  | succ i ih =>
    have old := ih (by omega)
    have e : (2:ℚ)^(r.k i)*r.p i=r.p (i+1)+1 := by exact_mod_cast r.step i (show i < r.n by omega)
    have b : r.bits (i+1)=r.bits i+r.k i := Finset.sum_range_succ _ _
    rw [r.inv_split 0 (i+1) 1,Nat.zero_add]
    rw [show r.invPart (i+1) 1=(r.p (i+1):ℚ)/(r.p (i+1)+1) by simp [invPart],b,pow_add]
    calc
      _ = (r.p (i+1)/(r.p (i+1)+1):ℚ)*
        ((2:ℚ)^(r.k i)*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))) := by ring
      _ = _ := by rw [old,e,div_mul_cancel₀ _ (by positivity)]

theorem defect (r : Run) (i t m : ℕ) (hm : m ≤ r.p i) (endp : i+t ≤ r.n+1) :
    1-r.invPart i t ≤ 2/((m:ℚ)+1) := by
  have fl := r.inv_floor i t endp
  have den : (0:ℚ) < (r.p i:ℚ)+1 := by positivity
  have dn : (0:ℚ) < (m:ℚ)+1 := by positivity
  have d : (m:ℚ) ≤ r.p i := by exact_mod_cast hm
  have e : 1-((r.p i:ℚ)-1)/(r.p i+1)=2/((r.p i:ℚ)+1) := by field_simp; ring
  calc
    _ ≤ 1-((r.p i:ℚ)-1)/(r.p i+1) := sub_le_sub_left fl _
    _ = _ := e
    _ ≤ _ := (div_le_div_iff₀ den dn).mpr (by linarith)

end Run

def invRuns : List Run → ℚ
  | [] => 1
  | r::rs => r.inv * invRuns rs

theorem invRuns_interval (rs : List Run) : 0 < invRuns rs ∧ invRuns rs ≤ 1 := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have v := r.inv_interval 0 (r.n+1)
    exact ⟨mul_pos v.1 ih.1, (mul_le_mul_of_nonneg_left ih.2 v.1.le).trans (by simpa using v.2)⟩

/-- Uniform reciprocal deficit beyond an arbitrary cutoff for several
dyadic runs. The lengths of the individual runs may be arbitrarily large. -/
theorem runs_defect (rs : List Run) (m : ℕ) (floor : ∀r∈rs,m ≤ r.p 0) :
    1-invRuns rs ≤ (2:ℚ)*rs.length/(m+1) := by
  induction rs with
  | nil => simp [invRuns]
  | cons r rs ih =>
    have one := r.defect 0 (r.n+1) m (floor r (by simp)) (by omega)
    have rem := ih (fun t ht => floor t (by simp [ht]))
    have v := r.inv_interval 0 (r.n+1)
    have z := invRuns_interval rs
    change 1-r.inv ≤ _ at one
    change _ ∧ r.inv ≤ 1 at v
    have pair : 1-r.inv*invRuns rs ≤ (1-r.inv)+(1-invRuns rs) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr v.2) (sub_nonneg.mpr z.2)]
    calc
      _ ≤ (1-r.inv)+(1-invRuns rs) := pair
      _ ≤ _ := add_le_add one rem
      _ = _ := by simp only [List.length_cons,Nat.cast_add,Nat.cast_one]; ring

/-- The first prime of a row at a large exponent is bounded in terms
of the fixed numerator and the number of successor runs. -/
theorem first_prime {K D a : ℕ} (r : Run) (rs : List Run)
    (Dp : 0 < D) (big : 2*D < 2^a) (floor : ∀s∈rs,r.p 0 ≤ s.p 0)
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p 0+1 ≤ 4*K*(rs.length+1) := by
  let t : ℚ := (2:ℚ)^a
  have tp : 0 < t := by dsimp [t]; positivity
  have dp : (0:ℚ) < D := by exact_mod_cast Dp
  have lg : 2*(D:ℚ) < t := by dsimp [t]; exact_mod_cast big
  have pos : (0:ℚ) < K := by
    by_contra! z
    have inv := (invRuns_interval (r::rs)).1
    change t*K*invRuns (r::rs)=(t+1)*D at balance
    nlinarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos tp.le z) inv.le,balance,
      mul_nonneg tp.le dp.le,dp]
  have v := (invRuns_interval (r::rs)).2
  change t*K*invRuns (r::rs)=(t+1)*D at balance
  have dk : D < K := by
    by_contra! z
    have zd : (K:ℚ) ≤ D := by exact_mod_cast z
    nlinarith only [balance, mul_le_mul_of_nonneg_left v (mul_nonneg tp.le pos.le),
      mul_le_mul_of_nonneg_left zd tp.le,dp]
  have gap : (D:ℚ)+1 ≤ K := by exact_mod_cast dk
  have loss := runs_defect (r::rs) (r.p 0) (by simpa using floor)
  simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at loss
  have pp : (0:ℚ) < r.p 0+1 := by positivity
  have bound := (le_div_iff₀ pp).mp loss
  have err : t ≤ 2*(t*K*(1-invRuns (r::rs))) := by
    nlinarith only [balance,lg,mul_le_mul_of_nonneg_left gap tp.le]
  have bound' := mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*(t*K) by positivity)
  have h : t*(r.p 0+1) ≤ t*(4*(K:ℚ)*(rs.length+1)) := by
    nlinarith only [bound',mul_le_mul_of_nonneg_right err pp.le]
  exact_mod_cast (le_of_mul_le_mul_left h tp)

end OMA.Weight257PureRuns

namespace OMA.Weight257PureRuns
open Finset

namespace Run

def tailInv (r : Run) (rs : List Run) (i : ℕ) : ℚ :=
  r.invPart (i+1) (r.n-i)*invRuns rs

def coeff (r : Run) (D i : ℕ) : ℕ := D*(r.p 0+1)*2^(r.bits i)

theorem prefix_balance {a K D : ℕ} (r : Run) (rs : List Run) (i : ℕ) (hi : i ≤ r.n)
    (bal : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    (2:ℚ)^a*(K*r.p i:ℕ)*r.tailInv rs i=((2:ℚ)^a+1)*r.coeff D i := by
  have f : i+1+(r.n-i)=r.n+1 := by omega
  have s := r.inv_split 0 (i+1) (r.n-i)
  rw [f,Nat.zero_add] at s
  have e : invRuns (r::rs)=r.invPart 0 (i+1)*r.tailInv rs i := by
    change r.invPart 0 (r.n+1)*invRuns rs=_
    rw [s,mul_assoc]; rfl
  have pref := r.inv_prefix i hi
  push_cast
  calc
    _ = (2:ℚ)^a*K*(r.invPart 0 (i+1)*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)))*r.tailInv rs i := by rw [pref]; ring
    _ = ((2:ℚ)^a*K*invRuns (r::rs))*((r.p 0+1 : ℕ)*(2:ℚ)^(r.bits i)) := by rw [e]; ring
    _ = _ := by rw [bal]; simp only [coeff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; ring

theorem tail_bound (r : Run) (rs : List Run) (i : ℕ) (hi : i ≤ r.n)
    (ordered : ∀q∈rs,r.p r.n ≤ q.p 0) :
    r.tailInv rs i ≤ 1 ∧ 1-r.tailInv rs i ≤ (2:ℚ)*(rs.length+1)/(r.p i+1) := by
  have h := r.inv_interval (i+1) (r.n-i)
  have v := invRuns_interval rs
  have low := r.defect (i+1) (r.n-i) (r.p i) (r.mono.monotone (by omega)) (by omega)
  have other := runs_defect rs (r.p i) (fun q hq => (r.mono.monotone hi).trans (ordered q hq))
  unfold tailInv
  refine ⟨(mul_le_mul_of_nonneg_left v.2 h.1.le).trans (by simpa using h.2),?_⟩
  have pair := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr v.2)
  calc
    _ ≤ (1-r.invPart (i+1) (r.n-i))+(1-invRuns rs) := by nlinarith only [pair]
    _ ≤ _ := add_le_add low other
    _ = _ := by ring

end Run

private theorem error_bound {p T C K H : ℕ} {I : ℚ} (tp : 0 < T) (cp : 0 < C) (kp : 0 < K)
    (size : p ≤ T+1) (small : I ≤ 1) (defect : 1-I ≤ (H:ℚ)/(p+1))
    (bal : (T:ℚ)*(K*p:ℕ)*I=(T+1)*C) :
    C < K*p ∧ K*p-C ≤ K*(1+H) := by
  have Tpos : (0:ℚ) < T := by exact_mod_cast tp
  have Cpos : (0:ℚ) < C := by exact_mod_cast cp
  have Kpos : (0:ℚ) < K := by exact_mod_cast kp
  have Pnon : (0:ℚ) ≤ p := Nat.cast_nonneg _
  have Ppos : (0:ℚ) < p+1 := by positivity
  push_cast at bal
  have less : C < K*p := by
    have h := mul_le_mul_of_nonneg_left small (show 0 ≤ (T:ℚ)*(K*p) by positivity)
    have v : (C:ℚ) < K*p := by
      by_contra! no
      nlinarith only [h,bal,mul_le_mul_of_nonneg_left no Tpos.le,Cpos]
    exact_mod_cast v
  have pbound : (p:ℚ) ≤ T+1 := by exact_mod_cast size
  have loss := (le_div_iff₀ Ppos).mp defect
  have sh : (p:ℚ)*(1-I) ≤ H := by nlinarith only [loss,small]
  have budget : (T+1:ℚ)*((K:ℚ)*p-C) ≤ (T+1)*(K*(1+H)) := by
    nlinarith only [bal,mul_le_mul_of_nonneg_left pbound Kpos.le,
      mul_le_mul_of_nonneg_left sh (mul_nonneg Tpos.le Kpos.le),mul_nonneg Kpos.le (Nat.cast_nonneg H : (0:ℚ) ≤ H)]
  have final := le_of_mul_le_mul_left budget (by positivity)
  have ccast : ((K*p-C:ℕ):ℚ)=(K:ℚ)*p-C := by rw [Nat.cast_sub less.le,Nat.cast_mul]
  refine ⟨less,?_⟩
  exact_mod_cast (show ((K*p-C:ℕ):ℚ) ≤ K*(1+H) by rw [ccast]; exact final)

def maxRunPrime (z t : ℕ) : ℕ :=
  let B := z*(1+2*t)
  let m := 4*z*t
  (z+B)^((z+1)*m+B)*m

/-- One whole initial pure block is bounded, irrespective of the lengths
of every later block and of the exponents on its own dyadic edges. -/
theorem initial_run {a K D z : ℕ} (r : Run) (rs : List Run)
    (Ko : Odd K) (Dp : 0 < D) (Kz : K ≤ z) (big : 2*D < 2^a)
    (ordered : ∀s∈rs,r.p r.n ≤ s.p 0) (size : ∀i ≤ r.n,r.p i ≤ 2^a+1)
    (balance : (2:ℚ)^a*K*invRuns (r::rs)=((2:ℚ)^a+1)*D) :
    r.p r.n ≤ maxRunPrime z (rs.length+1) ∧
    r.coeff D r.n < K*r.p r.n := by
  let B := z*(1+2*(rs.length+1))
  let m := 4*z*(rs.length+1)
  let b (i : ℕ) := K*r.p i-r.coeff D i
  have Kpos : 0 < K := by obtain ⟨a,e⟩ := Ko; omega
  have zpos : 0 < z := Kpos.trans_le Kz
  have get (i : ℕ) (hi : i ≤ r.n) :
      r.coeff D i < K*r.p i ∧ b i ≤ B := by
    have h := r.tail_bound rs i hi ordered
    have e := r.prefix_balance rs i hi balance
    have cpos : 0 < r.coeff D i := by unfold Run.coeff; positivity
    have raw := error_bound (T:=2^a) (H:=2*(rs.length+1)) (by positivity) cpos Kpos
      (size i hi) h.1 (by simpa using h.2) (by simpa using e)
    exact ⟨raw.1,raw.2.trans (Nat.mul_le_mul_right _ Kz)⟩
  have res (i : ℕ) (hi : i ≤ r.n) : r.coeff D i+b i=K*r.p i := by
    have := (get i hi).1
    dsimp [b]; omega
  have odd (i : ℕ) (hi : i ≤ r.n) : Odd (b i) := by
    have op := (r.prime i hi).1.odd_iff.mpr (r.prime i hi).2
    have o0 := (r.prime 0 (by omega)).1.odd_iff.mpr (r.prime 0 (by omega)).2
    have ev : Even (r.coeff D i) := ((o0.add_one.mul_left D).mul_right (2^(r.bits i)))
    have oh := Ko.mul op
    rw [←res i hi] at oh
    obtain ⟨x,hx⟩ := ev
    obtain ⟨y,hy⟩ := oh
    exact ⟨b i/2,by omega⟩
  have next (i : ℕ) (hi : i < r.n) : 2^(r.k i)*b i=K+b (i+1) := by
    have cw : 2^(r.k i)*r.coeff D i=r.coeff D (i+1) := by
      unfold Run.coeff Run.bits
      rw [Finset.sum_range_succ,pow_add]
      ring
    have v := congrArg (fun q : ℕ => 2^(r.k i)*q) (res i hi.le)
    change 2^(r.k i)*(r.coeff D i+b i)=2^(r.k i)*(K*r.p i) at v
    rw [Nat.mul_add,cw,Nat.mul_left_comm, r.step i hi,Nat.mul_add,Nat.mul_one] at v
    have after := res (i+1) (by omega)
    omega
  have first := first_prime r rs Dp big (fun s hs =>
    (r.mono.monotone (Nat.zero_le r.n)).trans (ordered s hs)) balance
  have start : r.p 0 ≤ m := by
    have plus := Nat.mul_le_mul_right (rs.length+1) (Nat.mul_le_mul_left 4 Kz)
    dsimp [m]; omega
  have len := bounded_path_length r.prime r.mono odd (fun i hi => (get i hi).2)
    (fun _ hi => r.kpos hi) next r.step
  have len' : r.n ≤ (z+1)*m+B :=
    len.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega : K+1 ≤ z+1) start) _)
  have growth (i : ℕ) (hi : i < r.n) : r.p (i+1) ≤ (z+B)*r.p i := by
    have op : 0 < b i := by obtain ⟨t,tv⟩ := odd i hi.le; omega
    have exp := Nat.le_mul_of_pos_right (2^(r.k i)) op
    rw [next i hi] at exp
    have cap := (get (i+1) (by omega)).2
    have size := Nat.mul_le_mul_right (r.p i) (show 2^(r.k i) ≤ z+B by omega)
    rw [r.step i hi] at size
    omega
  have all (i : ℕ) (hi : i ≤ r.n) : r.p i ≤ (z+B)^i*m := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      calc
        _ ≤ (z+B)*r.p i := growth i (by omega)
        _ ≤ (z+B)*((z+B)^i*m) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by rw [pow_succ]; ring
  refine ⟨(all _ le_rfl).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by omega : 0 < z+B) len')),(get _ le_rfl).1⟩

end OMA.Weight257PureRuns

namespace OMA.Weight257PureRuns
open Finset

def Ordered : List Run → Prop
  | [] => True
  | r::rs => (∀q∈rs,r.p r.n < q.p 0) ∧ Ordered rs

def horizon : ℕ → ℕ → ℕ
  | 0,z => 2*z
  | t+1,z => max (2*z) (horizon t (z*maxRunPrime z (t+1)))

theorem bound_runs (rs : List Run) {a K D z : ℕ}
    (odd : Odd K) (Dp : 0 < D) (Dz : D ≤ z) (Kz : K ≤ z) (ord : Ordered rs)
    (size : ∀r∈rs,∀i ≤ r.n,r.p i ≤ 2^a+1)
    (eq : (2:ℚ)^a*K*invRuns rs=((2:ℚ)^a+1)*D) : 2^a ≤ horizon rs.length z := by
  induction rs generalizing K D z with
  | nil =>
    simp only [invRuns,mul_one] at eq
    have raw : 2^a*K=(2^a+1)*D := by exact_mod_cast eq
    have dp : 0 < 2^a := by positivity
    have dk : D < K := by
      by_contra! le
      have up := Nat.mul_le_mul_left (2^a) le
      nlinarith only [raw,up,Dp]
    have gap := Nat.mul_le_mul_left (2^a) (Nat.succ_le_of_lt dk)
    change 2^a ≤ 2*z
    nlinarith only [gap,raw,Dz,Nat.zero_le z]
  | cons r rs ih =>
    by_cases short : 2^a ≤ 2*z
    · exact short.trans (le_max_left ..)
    have prime := r.prime r.n le_rfl
    have endOdd := prime.1.odd_iff.mpr prime.2
    have init := initial_run r rs odd Dp Kz (by omega) (fun q hq => (ord.1 q hq).le)
      (size r (by simp)) eq
    have target := r.prefix_balance rs r.n le_rfl eq
    simp only [Run.tailInv,Nat.sub_self,Run.invPart,one_mul] at target
    have kb := Nat.mul_le_mul Kz init.1
    have next := ih (odd.mul endOdd) (show 0 < r.coeff D r.n by unfold Run.coeff; positivity)
      (init.2.le.trans kb) kb ord.2 (fun q hq => size q (by simp [hq])) target
    exact next.trans (le_max_right ..)

namespace Run

def support (r : Run) : Finset ℕ := (Finset.range (r.n+1)).image r.p

theorem mem_support (r : Run) {q : ℕ} : q∈r.support ↔ ∃i ≤ r.n,r.p i=q := by
  simp [support]

theorem support_prime (r : Run) {p : ℕ} (hp : p∈r.support) : p.Prime ∧ 2 < p := by
  obtain ⟨i,hi,rfl⟩ := r.mem_support.mp hp
  exact r.prime _ hi

def entryInv (p : ℕ) : ℚ := (p:ℚ)/(p+1)

theorem invPart_product (r : Run) (s t : ℕ) :
    r.invPart s t=∏i∈Finset.range t,entryInv (r.p (s+i)) := by
  induction t generalizing s with
  | zero => simp [invPart]
  | succ t ih =>
    rw [Finset.prod_range_succ',invPart,ih]
    simp only [Nat.add_zero,entryInv]
    rw [mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have eq : s+1+i=s+(i+1) := by omega
    rw [eq]

theorem inv_support (r : Run) : r.inv=∏p∈r.support,entryInv p := by
  rw [support,Finset.prod_image r.mono.injective.injOn]
  simpa only [Run.inv,Nat.zero_add] using r.invPart_product 0 (r.n+1)

end Run

def support : List Run → Finset ℕ
  | [] => ∅
  | r::rs => r.support∪support rs

theorem mem_runs {rs : List Run} {p : ℕ} : p∈support rs ↔ ∃r∈rs,p∈r.support := by
  induction rs with
  | nil => simp [support]
  | cons r rs ih => simp [support,ih]

theorem inv_support (rs : List Run) (ord : Ordered rs) :
    invRuns rs=∏p∈support rs,Run.entryInv p := by
  induction rs with
  | nil => simp [invRuns,support]
  | cons r rs ih =>
    have dis : Disjoint r.support (support rs) := by
      apply Finset.disjoint_left.mpr
      intro p head tail
      obtain ⟨i,hi,rfl⟩ := r.mem_support.mp head
      obtain ⟨q,hq,hp⟩ := mem_runs.mp tail
      obtain ⟨j,_,e⟩ := q.mem_support.mp hp
      have x := r.mono.monotone hi
      have y := q.mono.monotone (Nat.zero_le j)
      have z := ord.1 q hq
      omega
    rw [support,Finset.prod_union dis,invRuns,r.inv_support,ih ord.2]

theorem support_below {a d u K : ℕ} {S : Finset ℕ} (pr : ∀r∈S,r.Prime ∧ 2 < r)
    (eq : (2^a+1)*2^u*(∏r∈S,(r+1))=2^(a-d)*K*(∏r∈S,r)) :
    ∀p∈S,p ≤ 2^a+1 := by
  intro p hp
  let q := S.max' ⟨p,hp⟩
  have hq : q∈S := S.max'_mem _
  have top (x : ℕ) (hx : x∈S) : x ≤ q := S.le_max' x hx
  have prime := pr q hq
  have dv : q ∣ (2^a+1)*2^u*(∏r∈S,(r+1)) := by
    rw [eq]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) _
  have seed : q ∣ 2^a+1 := by
    rcases prime.1.dvd_mul.mp dv with src|prod
    · rcases prime.1.dvd_mul.mp src with good|bad
      · exact good
      · have h := Nat.le_of_dvd (by decide : 0 < 2) (prime.1.dvd_of_dvd_pow bad)
        omega
    · obtain ⟨r,hr,edge⟩ := prime.1.prime.exists_mem_finset_dvd prod
      have qr := top r hr
      have lower := Nat.le_of_dvd (Nat.succ_pos r) edge
      by_cases same : r=q
      · subst r
        have bad := (Nat.dvd_add_right (dvd_refl q)).mp edge
        exact False.elim (by have := Nat.le_of_dvd (by decide : 0 < 1) bad; omega)
      · obtain ⟨i,ei⟩ := (pr r hr).1.odd_iff.mpr (pr r hr).2
        obtain ⟨j,ej⟩ := prime.1.odd_iff.mpr prime.2
        omega
  exact (top p hp).trans (Nat.le_of_dvd (Nat.succ_pos _) seed)

private theorem raw_inverse {a d u K : ℕ} {S : Finset ℕ} (da : d ≤ a)
    (eq : (2^a+1)*2^u*(∏r∈S,(r+1))=2^(a-d)*K*(∏r∈S,r)) :
    (2:ℚ)^a*K*(∏r∈S,Run.entryInv r)=((2:ℚ)^a+1)*2^(d+u) := by
  have full : (2^a+1)*2^(d+u)*(∏p∈S,(p+1))=2^a*K*(∏p∈S,p) := calc
    _ = 2^d*((2^a+1)*2^u*(∏p∈S,(p+1))) := by rw [pow_add]; ring
    _ = 2^d*(2^(a-d)*K*(∏p∈S,p)) := by rw [eq]
    _ = _ := by rw [←Nat.mul_assoc,←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le da]
  have cast := congrArg (fun x:ℕ => (x:ℚ)) full
  push_cast at cast
  have nz : 0 < (∏r∈S,((r:ℚ)+1)) := Finset.prod_pos (fun _ _ => by positivity)
  simp only [Run.entryInv,Finset.prod_div_distrib]
  rw [←mul_div_assoc,div_eq_iff nz.ne']
  exact cast.symm

/-- A direct bound in the residual dyadic equation for every ordered
cover by pure successor runs, with no restriction on their individual lengths. -/
theorem residual_bound {a d u K : ℕ} {U : Finset ℕ} (rs : List Run)
    (ord : Ordered rs) (cover : support rs=U) (da : d ≤ a) (Ko : Odd K)
    (eq : (2^a+1)*2^u*(∏r∈U,(r+1))=2^(a-d)*K*(∏r∈U,r)) :
    a ≤ (horizon rs.length (max K (2^(d+u)))).log2 := by
  have subset (r : Run) (hr : r∈rs) : r.support⊆U :=
    fun p hp => cover ▸ mem_runs.mpr ⟨r,hr,hp⟩
  have pr (p : ℕ) (hp : p∈U) : p.Prime ∧ 2 < p := by
    obtain ⟨r,_,hr⟩ := mem_runs.mp (cover ▸ hp)
    exact r.support_prime hr
  have cap := support_below pr eq
  have inv := raw_inverse da eq
  rw [←cover,←inv_support rs ord] at inv
  have bound := bound_runs rs Ko (by positivity : 0 < 2^(d+u)) (le_max_right K _) (le_max_left K _)
    ord (fun r hr i hi => cap _ (subset r hr (r.mem_support.mpr ⟨i,hi,rfl⟩))) (by simpa using inv)
  exact (Nat.le_log2 (by have t := pow_pos (by decide : 0 < (2:ℕ)) a; omega)).mpr bound

end OMA.Weight257PureRuns

namespace OMA.Weight257PureRuns
open Finset
open scoped Classical

def Pure (p q : ℕ) : Prop := ∃k : ℕ,2^k*p=q+1

noncomputable def pureBreaks : List ℕ → ℕ
  | x::y::ys => (if Pure x y then 0 else 1)+pureBreaks (y::ys)
  | _ => 0

def gaps : List ℕ → ℕ
  | x::y::ys => (if x ∣ y+1 then 0 else 1)+gaps (y::ys)
  | _ => 0

namespace Run

def single (x : ℕ) (h : x.Prime ∧ 2 < x) : Run where
  n := 0
  p i := x+i
  k _ := 0
  mono := fun _ _ lt => Nat.add_lt_add_left lt x
  prime := fun i hi => by simpa [Nat.eq_zero_of_le_zero hi] using h
  step := fun i hi => by omega

theorem single_support (x : ℕ) (h : x.Prime ∧ 2 < x) : (single x h).support={x} := by
  simp [single,support]

def prepend (r : Run) (x k : ℕ) (xp : x.Prime ∧ 2 < x) (lt : x < r.p 0)
    (eq : 2^k*x=r.p 0+1) : Run where
  n := r.n+1
  p := fun | 0 => x | i+1 => r.p i
  k := fun | 0 => k | i+1 => r.k i
  mono := strictMono_nat_of_lt_succ (fun | 0 => lt | i+1 => r.mono (Nat.lt_succ_self i))
  prime := fun | 0,_ => xp | i+1,h => r.prime i (by omega)
  step := fun | 0,_ => eq | i+1,h => r.step i (by omega)

theorem prepend_support (r : Run) (x k : ℕ) (xp : x.Prime ∧ 2 < x) (lt : x < r.p 0)
    (eq : 2^k*x=r.p 0+1) : (r.prepend x k xp lt eq).support=insert x r.support := by
  ext q
  rw [mem_support,Finset.mem_insert,mem_support]
  constructor
  · rintro ⟨i,hi,he⟩
    cases i with
    | zero => exact Or.inl he.symm
    | succ i => exact Or.inr ⟨i,Nat.le_of_succ_le_succ hi,he⟩
  · rintro (rfl|h)
    · exact ⟨0,Nat.zero_le _,rfl⟩
    · obtain ⟨i,hi,he⟩ := h
      exact ⟨i+1,Nat.succ_le_succ hi,he⟩

end Run

private theorem head_cover (x : ℕ) (xs : List ℕ)
    (sorted : (x::xs).Pairwise (· < ·)) (prime : ∀p∈x::xs,p.Prime ∧ 2 < p) :
    ∃r : Run,∃rs : List Run,r.p 0=x ∧ Ordered (r::rs) ∧
      support (r::rs)=(x::xs).toFinset ∧ (r::rs).length ≤ 1+pureBreaks (x::xs) := by
  classical
  induction xs generalizing x with
  | nil =>
    let r := Run.single x (prime x (by simp))
    refine ⟨r,[],rfl,⟨by simp,trivial⟩,?_,by simp [pureBreaks]⟩
    simp [support,r,Run.single_support]
  | cons y ys ih =>
    have ch := List.pairwise_cons.mp sorted
    have old := ih y ch.2 (fun p hp => prime p (List.mem_cons_of_mem x hp))
    obtain ⟨r,rs,e,ord,covered,count⟩ := old
    have xy := ch.1 y (by simp)
    have xlt : x < r.p 0 := e ▸ xy
    have xp := prime x (by simp)
    by_cases edge : Pure x y
    · obtain ⟨k,hk⟩ := edge
      have eq : 2^k*x=r.p 0+1 := by rw [e]; exact hk
      let v := r.prepend x k xp xlt eq
      refine ⟨v,rs,rfl,⟨ord.1,ord.2⟩,?_,?_⟩
      · change v.support∪support rs=_
        rw [show v.support=insert x r.support from r.prepend_support .., Finset.insert_union]
        change insert x (support (r::rs))=_
        simp only [covered,List.toFinset_cons]
      · simpa only [List.length_cons,pureBreaks,if_pos (show Pure x y from ⟨k,hk⟩),Nat.zero_add] using count
    · let v := Run.single x xp
      refine ⟨v,r::rs,rfl,⟨?_,ord⟩,?_,?_⟩
      · intro q hq
        change x < q.p 0
        rcases List.mem_cons.mp hq with rfl|inRest
        · exact xlt
        · exact (xlt.trans_le (r.mono.monotone (Nat.zero_le r.n))).trans (ord.1 q inRest)
      · change v.support∪support (r::rs)=_
        simp only [show v.support={x} from Run.single_support ..,covered,List.toFinset_cons,Finset.singleton_union]
      · simp only [pureBreaks,if_neg edge,List.length_cons] at count ⊢
        omega

/-- Maximal successive dyadic runs give a cover with at most one more
block than there are non-dyadic consecutive pairs. -/
theorem sorted_cover (U : Finset ℕ) (prime : ∀p∈U,p.Prime ∧ 2 < p) :
    ∃rs : List Run,Ordered rs ∧ support rs=U ∧ rs.length ≤ 1+pureBreaks (U.sort (· ≤ ·)) := by
  classical
  let l := U.sort (· ≤ ·)
  have mems : l.toFinset=U := Finset.sort_toFinset _ _
  have sorted : l.Pairwise (· < ·) := U.sortedLT_sort.pairwise
  have pr (p : ℕ) (hp : p∈l) := prime p (mems ▸ List.mem_toFinset.mpr hp)
  change ∃rs : List Run, Ordered rs ∧ support rs=U ∧ rs.length ≤ 1+pureBreaks l
  cases he : l with
  | nil =>
    have set : U=∅ := by rw [←mems,he]; rfl
    exact ⟨[],trivial,set.symm,by simp [pureBreaks]⟩
  | cons x xs =>
    obtain ⟨r,rs,_,ord,cov,card⟩ := head_cover x xs (he ▸ sorted) (he ▸ pr)
    exact ⟨r::rs,ord,cov.trans (he ▸ mems),card⟩

/-- Total multiplicity of odd prime factors. -/
def oddCost (n : ℕ) := (n.primeFactorsList.filter (·!=2)).length

theorem cost_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    oddCost (a*b)=oddCost a+oddCost b := by
  have e := ((Nat.perm_primeFactorsList_mul ha.ne' hb.ne').filter (·!=2)).length_eq
  simpa [oddCost] using e

theorem cost_prime {p : ℕ} (hp : p.Prime) (p2 : 2 < p) : oddCost p=1 := by
  simp [oddCost,Nat.primeFactorsList_prime hp,show p≠2 by omega]

theorem cost_two_pow (k : ℕ) : oddCost (2^k)=0 := by
  induction k with
  | zero => simp [oddCost]
  | succ k ih =>
    rw [pow_succ,cost_mul (by positivity) (by decide : 0 < 2),ih]
    simp [oddCost,Nat.primeFactorsList_prime Nat.prime_two]

theorem cost_prod (U : Finset ℕ) (f : ℕ→ℕ) (pos : ∀p∈U,0 < f p) :
    oddCost (∏p∈U,f p)=∑p∈U,oddCost (f p) := by
  induction U using Finset.induction_on with
  | empty => simp [oddCost]
  | insert p U hp ih =>
    have pu (q : ℕ) (hq : q∈U) := pos q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp,Finset.sum_insert hp,cost_mul (pos p (Finset.mem_insert_self ..))
      (Finset.prod_pos pu),ih pu]

theorem power_two_of_cost_zero {m : ℕ} (pos : 0 < m) (z : oddCost m=0) :
    ∃k : ℕ,m=2^k := by
  apply Exists.intro m.primeFactorsList.length
  apply Nat.eq_prime_pow_of_unique_prime_dvd pos.ne'
  intro p hp hd
  by_contra off
  have mm := (Nat.mem_primeFactorsList pos.ne').mpr ⟨hp,hd⟩
  have h : p∈m.primeFactorsList.filter (·!=2) := List.mem_filter.mpr ⟨mm,by simpa using off⟩
  have non := List.length_pos_of_mem h
  change (m.primeFactorsList.filter (·!=2)).length=0 at z
  omega

private theorem local_cost {x y : ℕ} (xp : x.Prime ∧ 2 < x) (edge : x ∣ y+1) :
    1+(if Pure x y then 0 else 1) ≤ oddCost (y+1) := by
  classical
  obtain ⟨m,eq⟩ := edge
  have mp : 0 < m := by by_contra! zero; simp [show m=0 by omega] at eq
  have cost : oddCost (y+1)=1+oddCost m := by rw [eq,cost_mul xp.1.pos mp,cost_prime xp.1 xp.2]
  by_cases good : Pure x y
  · simp [good,cost]
  · have pos : 0 < oddCost m := by
      by_contra! z
      obtain ⟨k,hk⟩ := power_two_of_cost_zero mp (by omega)
      apply good
      exact ⟨k,by rw [eq,hk,Nat.mul_comm]⟩
    simp only [good,if_false,cost]
    omega

private theorem list_cost (x : ℕ) (xs : List ℕ) (pr : ∀p∈x::xs,p.Prime ∧ 2 < p) :
    xs.length+pureBreaks (x::xs) ≤ (xs.map (fun y => oddCost (y+1))).sum+2*gaps (x::xs) := by
  induction xs generalizing x with
  | nil => simp [pureBreaks,gaps]
  | cons y ys ih =>
    have tail := ih y (fun p hp => pr p (List.mem_cons_of_mem x hp))
    have head := pr x (by simp)
    simp only [List.length_cons,List.map_cons,List.sum_cons,pureBreaks,gaps]
    by_cases edge : x ∣ y+1
    · have now := local_cost head edge
      simp only [if_pos edge,Nat.zero_add]
      omega
    · simp only [if_neg edge]
      split <;> omega

/-- Among a sorted support with g ordinary divisibility failures, at most
2g+Ωₒ(K)+1 successive pairs fail to be pure dyadic edges. -/
theorem pure_breaks_le {a d u K : ℕ} {U : Finset ℕ} (Kp : 0 < K)
    (pr : ∀p∈U,p.Prime ∧ 2 < p)
    (eq : (2^a+1)*2^u*(∏r∈U,(r+1))=2^(a-d)*K*(∏r∈U,r)) :
    pureBreaks (U.sort (· ≤ ·)) ≤ 2*gaps (U.sort (· ≤ ·))+oddCost K+1 := by
  classical
  have pos : 0 < ∏r∈U,r := Finset.prod_pos (fun p hp => (pr p hp).1.pos)
  have addPos : 0 < ∏r∈U,(r+1) := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have all := congrArg oddCost eq
  simp only [cost_mul (Nat.mul_pos (Nat.succ_pos (2^a)) (show 0 < 2^u by positivity)) addPos,
    cost_mul (Nat.succ_pos (2^a)) (show 0 < 2^u by positivity),
    cost_mul (Nat.mul_pos (show 0 < 2^(a-d) by positivity) Kp) pos,
    cost_mul (show 0 < 2^(a-d) by positivity) Kp,cost_two_pow,Nat.add_zero,Nat.zero_add] at all
  rw [cost_prod U (fun p => p+1) (fun _ _ => Nat.succ_pos _),
      cost_prod U (fun p => p) (fun p hp => (pr p hp).1.pos)] at all
  have one : (∑r∈U,oddCost r)=U.card := by
    calc
      _ = ∑_r∈U,1 := Finset.sum_congr rfl (fun r hr => cost_prime (pr r hr).1 (pr r hr).2)
      _ = _ := by simp
  rw [one] at all
  let l := U.sort (· ≤ ·)
  have ord : l.Nodup := U.sort_nodup _
  have mems : l.toFinset=U := U.sort_toFinset _
  have c : (l.map (fun r => oddCost (r+1))).sum=∑r∈U,oddCost (r+1) := by
    rw [←mems,List.sum_toFinset _ ord]
  have n : l.length=U.card := Finset.length_sort ..
  have pp (p : ℕ) (hp : p∈l) := pr p (mems ▸ List.mem_toFinset.mpr hp)
  change pureBreaks l ≤ 2*gaps l+oddCost K+1
  cases h : l with
  | nil => simp [pureBreaks,gaps]
  | cons x xs =>
    have cnt := list_cost x xs (h ▸ pp)
    rw [h,List.map_cons,List.sum_cons] at c
    rw [h,List.length_cons] at n
    omega

def gapHorizon (K scale g : ℕ) : ℕ :=
  (Finset.range (2*g+oddCost K+3)).sup (fun n => (horizon n (max K scale)).log2)

/-- A uniform bound using only the number of failures x ∤ y+1 between
adjacent support primes. The positions and sizes of all gaps may vary. -/
theorem residual_gap_bound {a d u K g : ℕ} {U : Finset ℕ} (da : d ≤ a) (Ko : Odd K)
    (pr : ∀p∈U,p.Prime ∧ 2 < p) (few : gaps (U.sort (· ≤ ·)) ≤ g)
    (eq : (2^a+1)*2^u*(∏r∈U,(r+1))=2^(a-d)*K*(∏r∈U,r)) :
    a ≤ gapHorizon K (2^(d+u)) g := by
  obtain ⟨rs,ord,cov,n⟩ := sorted_cover U pr
  have pos : 0 < K := by obtain ⟨s,hs⟩ := Ko; omega
  have cnt := pure_breaks_le pos pr eq
  have bound := residual_bound rs ord cov da Ko eq
  exact bound.trans (Finset.le_sup (f:=fun t => (horizon t (max K (2^(d+u)))).log2)
    (Finset.mem_range.mpr (by omega)))

end OMA.Weight257PureRuns

namespace OMA.Weight257PureRuns
open Finset

theorem gaps_zip (l : List ℕ) :
    gaps l=((l.zip l.tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length := by
  match l with
  | [] => rfl
  | [x] => rfl
  | x::y::ys =>
    calc
      _ = (if x ∣ y+1 then 0 else 1)+gaps (y::ys) := rfl
      _ = _ := by
        rw [gaps_zip (y::ys)]
        by_cases h : x ∣ y+1 <;> simp [h,Nat.add_comm]

end OMA.Weight257PureRuns

open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1.H1 := by
  intro d u K g Ko
  refine ⟨OMA.Weight257PureRuns.gapHorizon K (2^(d+u)) g,?_⟩
  intro a U da pr few source
  exact OMA.Weight257PureRuns.residual_gap_bound da Ko pr
    (by rwa [OMA.Weight257PureRuns.gaps_zip]) source
