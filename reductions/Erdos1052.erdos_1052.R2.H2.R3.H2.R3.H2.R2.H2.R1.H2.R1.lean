import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1

/-! Binary restrictions on the primes in a unitary-perfect configuration.

A path to a prime outside the fixed core starts at a divisor of the binary seed.
Along that path an identity Dp=2^b+h, with 0<h≤D, propagates to the next prime
after multiplying D by the odd cofactor discarded at the edge. Suppose the
subsequent pure chain consumes T binary places, with at least five at each
step. In the first T bits of p−1 every zero is followed by four ones.
The phases of the binary expansion of 1/D available to these windows are
distinct. Counting six-bit blocks proves T²≤196D for every such denominator.
Consequently T²(f_L−1)≤196·2^(a−T), so the remaining dyadic budget must grow.
For an internal prime whose odd successor exceeds three, its residue modulo three is one.
A zero digit can therefore only follow a prefix congruent to 15 modulo 48. Counting
these words yields the asymptotically stronger estimate T³≤966³D. Any repeated
positive-width binary substring of length w in the first T places gives 2^w<D.
The same applies to any repeated word of jump exponents with total width w.
A prime root p with dp=2^a+1 has either full cofactor order 2a, or d=1 and a is a
power of two, or d=2^t+1 and a=t·r for an odd prime r. Full order forces d>c
for the long chains in H1. H2 covers the two explicit prime-root forms.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R1

open Finset Classical

/-- The seed cofactor exceeds the fixed core and has the full order 2a. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ k : ℕ, ∀ L ≥ k, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p))=(2*b)*(∏ p ∈ S,p) →
    ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
    (∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i)=f (i+1)) →
    31^L*f L ≤ f 0 → (∀ i < L, f (i+1)<f i) →
    4*L+S.card+c.primeFactors.card ≤ a+1 →
  let v := fun i => (1+f i).factorization 2
  let T := ∑ i ∈ Finset.range L, v i
  (T^2*(f L-1) ≤ 196*2^(a-T) ∧ T^3*(f L-1) ≤ 966^3*2^(a-T)) →
    (∀ d b h P : ℕ, Odd d → 0<h → h≤d → d*f 0=2^b+h → 0<P → 2^P ≡ 1 [MOD d] →
      T ≤ 1+(b-3)%P ∧ T^2 ≤ 196*d ∧ T^3 ≤ 966^3*d ∧
      (∀ i<L, 2^(v i) ≤ 2*d) ∧
      (∀ x y w : ℕ, 0<w → x<y → y+w≤T → (f 0-1)/2^x%2^w=(f 0-1)/2^y%2^w → 2^w<d) ∧
      ∀ j k : ℕ, 0<j → 0<k → j+k≤L → (∀i<k, v i=v (j+i)) → 2^(∑ i ∈ Finset.range k, v i)<d) →
  let R := fun (a q d M : ℕ) =>
    ∃ n : ℕ, ∃ g s m : ℕ → ℕ, Odd d ∧ (∀ i, Odd (m i)) ∧
        d*g 0=2^a+1 ∧ d*∏ i ∈ Finset.range n, m i = M ∧
        (∀ i ≤ n, (g i).Prime ∧ Odd (g i)) ∧
        (∀ i < n, 0 < s i ∧ 2^(s i)*(m i*g (i+1))=g i+1) ∧ g n=q
  (∃ d M : ℕ, R a (f 0) d M ∧ c<d ∧ orderOf (2:ZMod d)=2*a ∧ T ≤ M.totient ∧ T^2 ≤ 196*M ∧ T^3 ≤ 966^3*M) → False

/-- The seed prime is a Fermat prime or a prime alternating quotient with prime index. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ k : ℕ, ∀ L ≥ k, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p))=(2*b)*(∏ p ∈ S,p) →
    ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
    (∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i)=f (i+1)) →
    31^L*f L ≤ f 0 → (∀ i < L, f (i+1)<f i) →
    4*L+S.card+c.primeFactors.card ≤ a+1 →
  let v := fun i => (1+f i).factorization 2
  let T := ∑ i ∈ Finset.range L, v i
  (T^2*(f L-1) ≤ 196*2^(a-T) ∧ T^3*(f L-1) ≤ 966^3*2^(a-T)) →
    (∀ d b h P : ℕ, Odd d → 0<h → h≤d → d*f 0=2^b+h → 0<P → 2^P ≡ 1 [MOD d] →
      T ≤ 1+(b-3)%P ∧ T^2 ≤ 196*d ∧ T^3 ≤ 966^3*d ∧
      (∀ i<L, 2^(v i) ≤ 2*d) ∧
      (∀ x y w : ℕ, 0<w → x<y → y+w≤T → (f 0-1)/2^x%2^w=(f 0-1)/2^y%2^w → 2^w<d) ∧
      ∀ j k : ℕ, 0<j → 0<k → j+k≤L → (∀i<k, v i=v (j+i)) → 2^(∑ i ∈ Finset.range k, v i)<d) →
  let R := fun (a q d M : ℕ) =>
    ∃ n : ℕ, ∃ g s m : ℕ → ℕ, Odd d ∧ (∀ i, Odd (m i)) ∧
        d*g 0=2^a+1 ∧ d*∏ i ∈ Finset.range n, m i = M ∧
        (∀ i ≤ n, (g i).Prime ∧ Odd (g i)) ∧
        (∀ i < n, 0 < s i ∧ 2^(s i)*(m i*g (i+1))=g i+1) ∧ g n=q
  (∃ d M : ℕ, R a (f 0) d M ∧ T ≤ M.totient ∧ T^2 ≤ 196*M ∧ T^3 ≤ 966^3*M ∧
    ((d=1 ∧ ∃ k : ℕ, a=2^k) ∨ ∃ t r : ℕ, 0<t ∧ Odd r ∧ r.Prime ∧ d=2^t+1 ∧ a=t*r)) → False

theorem affine_edge {a d h q p e m : ℕ} (d0 : 0 < d) (h0 : 0 < h) (hd : h ≤ d)
    (seed : d*q=2^a+h) (e0 : 0 < e) (m0 : 0 < m) (p3 : 3 ≤ p)
    (edge : 2^e*(m*p)=q+1) :
    e < a ∧ ∃ h' : ℕ, 0 < h' ∧ h' ≤ d ∧ (d*m)*p=2^(a-e)+h' := by
  have exp2 : 2 ≤ 2^e := by simpa using Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ e by omega)
  have qlarge : 3 < q := by
    have hq := Nat.mul_le_mul exp2 (Nat.le_mul_of_pos_left p m0)
    omega
  have de : 2^e ∣ d*(q+1) := ⟨d*(m*p),by rw [←edge]; ring⟩
  have ident : d*(q+1) = 2^a+(h+d) := by rw [mul_add,mul_one,seed]; omega
  rw [ident] at de
  have ea : e < a := by
    by_contra! ne
    have divides : 2^a ∣ h+d := (Nat.dvd_add_right (dvd_refl _)).mp ((pow_dvd_pow 2 ne).trans de)
    have le := Nat.le_of_dvd (by omega : 0<h+d) divides
    have mult := Nat.mul_le_mul_left d (show 4 ≤ q by omega)
    omega
  refine ⟨ea,?_⟩
  have div := (Nat.dvd_add_right (pow_dvd_pow 2 ea.le)).mp de
  obtain ⟨v,hv⟩ := div
  have vp : 0 < v := by by_contra! ne; simp [show v=0 by omega] at hv; omega
  have vd : v ≤ d := by have := Nat.mul_le_mul_right v exp2; omega
  refine ⟨v,vp,vd,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^e by positivity)
  have expid : 2^a=2^e*2^(a-e) := by rw [←pow_add]; congr 1; omega
  calc
    _ = d*(q+1) := by rw [←edge]; ring
    _ = 2^a+(h+d) := ident
    _ = _ := by rw [expid,hv]; ring


theorem at_zero_index (R : ℕ → Prop) (g s : ℕ → ℕ) {L : ℕ} (gp : ∀ i ≤ L, 0 < g i)
    (steps : ∀ i < L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32 ∣ 1+g i) (allowed : ∀i<L, R (g i)) :
    ∀ u < ∑ i ∈ Finset.range L, s i, ((g 0-1)/2^u)%2=0 → R (((g 0-1)/2^u)+1) := by
  let rounded (q t : ℕ) := (q-1)/2^t+1

  have rounded_split {q r s : ℕ} (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
      (step : 2^s*r = q+1) (t : ℕ) :
      rounded q (s+t) = rounded r t := by
    have hpow : 2 ≤ 2^s := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hs : 2^1 ≤ 2^s)
    have eqn : q-1 = (2^s)*(r-1)+(2^s-2) := by
      have hh : r-1+1=r := by omega
      have hm := congrArg (fun n : ℕ => 2^s*n) hh
      simp only [Nat.mul_add,Nat.mul_one] at hm
      omega
    simp only [rounded,pow_add,←Nat.div_div_eq_div_mul,eqn,
      Nat.mul_add_div (show 0 < 2^s by omega),Nat.div_eq_of_lt (by omega : 2^s-2 < 2^s),add_zero]

  have intermediary_even {q r s : ℕ} (hq : 0 < q) (hr : 0 < r)
      (step : 2^s*r = q+1) {t : ℕ} (ht : 0 < t) (h : t<s) : Even (rounded q t) := by
    let v := 2^(s-t)*r
    have hve : Even v := by
      have eqn : s-t = (s-t-1)+1 := by omega
      dsimp [v]; rw [eqn,pow_succ]
      exact Even.mul_right (even_two.mul_left _) _
    have hv : 0 < v := mul_pos (by positivity) hr
    have hvr : 2^t*v = q+1 := by
      dsimp [v]; rw [←mul_assoc,←pow_add,show t+(s-t)=s by omega,step]
    have := rounded_split hq hv ht hvr 0
    have hv0 : rounded v 0 = v := by simp [rounded,Nat.sub_add_cancel (show 1 ≤ v by omega)]
    rw [hv0,add_zero] at this
    rwa [this]

  have rounded_property (good : ℕ → Prop) (L t : ℕ) (g s : ℕ → ℕ) (depth : t < ∑ i ∈ Finset.range L, s i)
      (pos : ∀ i ≤ L, 0 < g i)
      (jumps : ∀ i < L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32 ∣ 1+g i)
      (valid : ∀i<L, good (g i))
      (odd : Odd (rounded (g 0) t)) : good (rounded (g 0) t) := by
    induction L generalizing t g s with
    | zero => simp at depth
    | succ L ih =>
      rw [Finset.sum_range_succ'] at depth
      obtain ⟨s0,step,high⟩ := jumps 0 (by omega)
      have g0 := pos 0 (by omega)
      have g1 := pos 1 (by omega)
      by_cases zero : t=0
      · subst t; simpa [rounded,Nat.sub_add_cancel (show 1 ≤ g 0 by omega)] using valid 0 (by omega)
      by_cases short : t<s 0
      · exact ((Nat.not_even_iff_odd.mpr odd) (intermediary_even g0 g1 step (by omega) short)).elim
      have reflect := rounded_split g0 g1 (by omega) step (t-s 0)
      rw [Nat.add_sub_of_le (by omega : s 0 ≤ t)] at reflect
      rw [reflect] at odd ⊢
      exact ih (t-s 0) (fun i => g (i+1)) (fun i => s (i+1)) (by omega)
        (fun i hi => pos (i+1) (by omega)) (fun i hi => jumps (i+1) (by omega)) (fun i hi => valid (i+1) (by omega)) odd
  intro u hu even
  have o : Odd (rounded (g 0) u) := by dsimp [rounded]; rw [Nat.odd_iff]; omega
  exact rounded_property R L u g s hu gp steps allowed o

theorem clean_bits (g s : ℕ → ℕ) {L : ℕ} (gp : ∀ i ≤ L, 0 < g i)
    (steps : ∀ i < L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32 ∣ 1+g i) :
    ∀ u < ∑ i ∈ Finset.range L, s i, ((g 0-1)/2^u)%2=0 → ((g 0-1)/2^u)%32=30 := by
  intro u hu even
  have v := at_zero_index (fun q => 32∣1+q) g s gp steps (fun i hi => (steps i hi).2.2) u hu even
  omega

/-- The total number of binary places consumed by the chain fits in a single period. -/
theorem phase_bound {d h b L P : ℕ} (dodd : Odd d) (h0 : 0<h) (hd : h ≤ d)
    (P0 : 0<P) (per : 2^P ≡ 1 [MOD d]) (g s : ℕ → ℕ)
    (rep : d*g 0=2^b+h) (gp : ∀ i ≤ L, 0 < g i)
    (steps : ∀ i < L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32 ∣ 1+g i) :
    (∑ i ∈ Finset.range L, s i) ≤ 1+(b-3)%P  := by
  classical
  let rounded (q t : ℕ) := (q-1)/2^t+1

  have forbidden_phase {d b h p t k : ℕ} (d8 : 8 ≤ d) (t1 : 0<t)
      (h0 : 0<h) (hd : h ≤ d) (rep : d*p = 2^b+h)
      (eqn : 2^b = 2^t * (4*(1+d*k))) :
      rounded p t = 4*k+1 := by
    have d0 : 0<d := by omega
    have power : 2 ≤ 2^t := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ t by omega))
    have form : d*p = d*((4*k)*2^t) + 4*(2^t)+h := by rw [rep,eqn]; ring
    have lo : (4*k)*2^t < p := Nat.lt_of_mul_lt_mul_left (a:=d) (by nlinarith only [form,power,h0])
    have hgap : 4*(2^t)+h ≤ d*2^t := by
      have m := Nat.mul_le_mul_right (2^t-1) d8
      have t2 : 2^t-1+1=2^t := by omega
      have r := congrArg (fun z : ℕ => d*z) t2
      simp only [Nat.mul_add,Nat.mul_one] at r
      omega
    have hi : p ≤ (4*k+1)*2^t := by
      apply Nat.le_of_mul_le_mul_left _ d0
      calc
        _ ≤ d*((4*k)*2^t)+d*2^t := by omega
        _ = _ := by ring
    have div : (p-1)/2^t = 4*k := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [rounded,div]

  by_contra! small
  have L0 : 0<L := by
    cases L with
    | zero => simp at small
    | succ m => omega
  have first := (steps 0 L0).2.2
  have fbig : 31 ≤ g 0 := by have := Nat.le_of_dvd (by omega : 0 < 1+g 0) first; omega
  have qle : g 0 ≤ 2^b+1 := Nat.le_of_mul_le_mul_left (by
    rw [rep,mul_add,mul_one]; have := Nat.le_mul_of_pos_left (2^b) dodd.pos; omega) dodd.pos
  have b5 : 5 ≤ b := by by_contra! sm; interval_cases b <;> norm_num at qle <;> omega
  have d8 : 8 ≤ d := by
    by_contra! low
    have all : 32 ∣ d*(1+g 0) := dvd_mul_of_dvd_right first _
    have ee : d*(1+g 0) = 2^b+(h+d) := by rw [mul_add,mul_one,rep]; omega
    rw [ee] at all
    have pow32 : 32 ∣ 2^b := pow_dvd_pow 2 b5
    have hdiv := (Nat.dvd_add_right pow32).mp all
    have := Nat.le_of_dvd (by omega : 0<h+d) hdiv
    omega
  let t := 1+(b-3)%P
  have t1 : 0<t := by dsimp [t]; omega
  have ts : t ≤ P := by have := Nat.mod_lt (b-3) P0; dsimp [t]; omega
  have beta : b=t+2+P*((b-3)/P) := by
    have := Nat.mod_add_div (b-3) P; dsimp [t]; omega
  have cycle : 2^(P*((b-3)/P)) ≡ 1 [MOD d] := by simpa [pow_mul] using per.pow ((b-3)/P)
  have powpos : 0 < 2^(P*((b-3)/P)) := by positivity
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show 1 ≤ 2^(P*((b-3)/P)) by omega)).mp cycle.symm
  have value : 2^(P*((b-3)/P))=1+d*k := by omega
  have poweq : 2^b=2^t*(4*(1+d*k)) := by
    conv_lhs => rw [beta,pow_add,pow_add,value]
    ring
  have hit := forbidden_phase d8 t1 h0 hd rep poweq
  dsimp [rounded] at hit
  have eight := clean_bits g s gp steps t (by omega) (by omega)
  omega

theorem window_value {d b N w e t : ℕ} (d0 : 0<d)
    (head : N=2^b/d) (depth : b=e+w+t) :
    (N/2^t)%2^w = (2^w*(2^e%d))/d := by
  rw [head,depth,Nat.div_div_eq_div_mul,pow_add,Nat.mul_div_mul_right _ _ (by positivity),pow_add]
  let A := 2^w
  let x := 2^e
  have mult : x*A = (A*(x%d)) + (A*(x/d))*d := by
    calc
      x*A = (x%d+d*(x/d))*A := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have low : A*(x%d)/d < A := (Nat.div_lt_iff_lt_mul d0).mpr
    (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ d0) (by dsimp [A]; positivity))
  change x*A/d%A = A*(x%d)/d
  rw [mult,Nat.add_mul_div_right _ _ d0,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]

theorem code_inj {d A : ℕ} (d0 : 0<d) (big : d≤A) :
    Function.Injective (fun r : ℕ => A*r/d) := by
  have mono : StrictMono (fun r : ℕ => A*r/d) := strictMono_nat_of_lt_succ (fun r => by
    have le : A*r+d ≤ A*(r+1) := by rw [mul_add,mul_one]; omega
    have cmp : (A*r+d)/d ≤ A*(r+1)/d := Nat.div_le_div_right le
    rw [Nat.add_div_right _ d0] at cmp
    exact cmp)
  exact mono.injective

theorem residue_inj {d P B W : ℕ} (eq : P=orderOf (2:ZMod d))
    (fin : IsOfFinOrder (2:ZMod d)) (WP : W≤P) :
    Set.InjOn (fun j : ℕ => 2^(B+j)%d) (Finset.range W) := by
  intro x hx y hy hh
  have mod : 2^(B+x) ≡ 2^(B+y) [MOD d] := hh
  have eq' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
  push_cast at eq'
  have k := Nat.ModEq.add_left_cancel' B (fin.pow_eq_pow_iff_modEq.mp eq')
  rw [←eq] at k
  have xx := Finset.mem_range.mp hx
  have yy := Finset.mem_range.mp hy
  change x%P=y%P at k
  rwa [Nat.mod_eq_of_lt (by omega : x<P),Nat.mod_eq_of_lt (by omega : y<P)] at k

/-- Equal positive-width windows strictly before the period threshold require a denominator larger than the binary window. -/
theorem repeated_window {d b N T : ℕ} (od : Odd d) (head : N=2^b/d)
    (time : T≤b) (span : T≤orderOf (2:ZMod d)) (x y w : ℕ) (w0 : 0<w)
    (lt : x<y) (stop : y+w≤T) (equal : N/2^x%2^w=N/2^y%2^w) : 2^w<d := by
  by_contra! small
  let B := b-T
  let j := T-w-x
  let k := T-w-y
  have pp : 0<orderOf (2:ZMod d) := by omega
  have finite := orderOf_pos_iff.mp pp
  have vx := window_value (e:=B+j) (w:=w) (t:=x) od.pos head (by dsimp [B,j]; omega)
  have vy := window_value (e:=B+k) (w:=w) (t:=y) od.pos head (by dsimp [B,k]; omega)
  have same := code_inj od.pos small (vx.symm.trans (equal.trans vy))
  have inject := residue_inj (B:=B) rfl finite span
  have jk := inject (Finset.mem_range.mpr (by dsimp [j]; omega : j<T))
    (Finset.mem_range.mpr (by dsimp [k]; omega : k<T)) same
  dsimp [j,k] at jk; omega

set_option maxHeartbeats 4000000 in
/-- A binary word with no two zero positions within four places has at most eight choices per six-digit block. -/
theorem capacity {d b N T : ℕ} (do' : Odd d) (head : N=2^b/d)
    (time : T≤b) (distinct : T≤orderOf (2:ZMod d))
    (good : ∀ u<T, (N/2^u)%2=0 → (N/2^u)%32=30) :
    T^2 ≤ 196*d := by
  classical
  let digits : Finset ℕ := {63,62,61,59,55,47,31,30}

  have digit_bound (q : ℕ)
      (h : ∀ i<6, (q/2^i)%2=0 → (q/2^i)%32=30) : q%64∈digits := by
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    have h4 := h 4 (by decide)
    norm_num at h0 h1 h2 h3 h4
    simp only [digits,mem_insert, mem_singleton]
    omega

  let words : ℕ → Finset ℕ := Nat.rec {0}
    (fun _ prior => (prior ×ˢ digits).image (fun p => p.1*64+p.2))

  have words_card (k : ℕ) : (words k).card ≤ 8^k := by
    induction k with
    | zero => simp [words]
    | succ n ih =>
      calc
        _ ≤ ((words n) ×ˢ digits).card := card_image_le
        _ = (words n).card*8 := by rw [card_product]; rfl
        _ ≤ _ := by rw [pow_succ]; gcongr

  have valid_word (N T k t : ℕ) (bound : t+6*k≤T)
      (good : ∀ u<T, (N/2^u)%2=0 → (N/2^u)%32=30) :
      (N/2^t)%64^k ∈ words k := by
    induction k generalizing t with
    | zero => simp [words,Nat.mod_one]
    | succ k ih =>
      let q := N/2^t
      have digit := digit_bound q (by
        intro i hi; dsimp [q]; rw [Nat.div_div_eq_div_mul,←pow_add]; exact good (t+i) (by omega))
      have high := ih (t+6) (by omega)
      have divide : N/2^(t+6)=q/64 := by dsimp [q]; rw [Nat.div_div_eq_div_mul,pow_add]; rfl
      rw [divide] at high
      apply mem_image.mpr
      refine ⟨((q/64)%64^k,q%64), mem_product.mpr ⟨high,digit⟩,?_⟩
      change q/64%64^k*64+q%64=q%64^(k+1)
      rw [pow_succ, Nat.mul_comm (64^k) 64]
      rw [Nat.mod_mul]; ac_rfl

  have d0 := do'.pos
  have scale : ∃ k : ℕ, d≤64^k :=
    ⟨d, (Nat.le_of_lt d.lt_two_pow_self).trans (Nat.pow_le_pow_left (by decide : 2≤64) _)⟩
  let k := Nat.find scale
  have big : d≤64^k := Nat.find_spec scale
  let W := T-6*k
  have per0 : 0<orderOf (2:ZMod d) := by
    by_cases z : T=0
    · have phi := Nat.totient_pos.mpr d0
      have one : (2:ZMod d)^d.totient=1 := by
        by_cases h : d=1
        · subst d; exact Subsingleton.elim _ _
        · have gt : 1<d := by omega
          have mod : 2^d.totient ≡ 1 [MOD d] := by
            change 2^d.totient%d=1%d
            rw [Nat.pow_totient_mod_eq_one gt (Nat.coprime_two_left.mpr do'),Nat.mod_eq_of_lt gt]
          simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
      exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one one) phi
    · omega
  have finite : IsOfFinOrder (2:ZMod d) := orderOf_pos_iff.mp per0
  let B := b-T
  let code := fun j : ℕ => 2^(6*k)*(2^(B+j)%d)/d
  have inject : Set.InjOn code (Finset.range W) := by
    intro i hi j hj same
    apply residue_inj (B:=B) rfl finite (show W≤orderOf (2:ZMod d) by dsimp [W]; omega) hi hj
    apply code_inj d0 (show d≤2^(6*k) by simpa [pow_mul] using big)
    exact same
  have land : (Finset.range W).image code ⊆ words k := by
    intro v hv
    obtain ⟨j,mem,rfl⟩ := Finset.mem_image.mp hv
    have jsmall := Finset.mem_range.mp mem
    let t := T-6*k-j
    have depth : b=(B+j)+(6*k)+t := by dsimp [B,W,t] at *; omega
    have val := window_value (e:=B+j) (w:=6*k) (t:=t) d0 head depth
    have word := valid_word N T k t (by dsimp [W,t] at *; omega) good
    change 2^(6*k)*(2^(B+j)%d)/d∈words k
    rw [←val]
    simpa [pow_mul] using word
  have bound : T≤6*k+8^k := by
    have count := (Finset.card_le_card land).trans (words_card k)
    rw [Finset.card_image_of_injOn inject,Finset.card_range] at count
    dsimp [W] at count; omega
  by_cases zero : k=0
  · rw [zero] at bound; norm_num at bound; interval_cases T <;> omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero zero
  have small : 64^j<d := Nat.lt_of_not_ge (Nat.find_min scale (show j<k by omega))
  have jk : j+1≤8^j := (show j+1≤2^j from j.lt_two_pow_self).trans (Nat.pow_le_pow_left (by decide) _)
  rw [hj,pow_succ] at bound
  have size : T≤14*8^j := by omega
  calc
    T^2 ≤ (14*8^j)^2 := Nat.pow_le_pow_left size 2
    _ = 196*64^j := by rw [mul_pow,pow_right_comm]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left 196 small.le

theorem entropy_tax {d b h L : ℕ} (od : Odd d) (h0 : 0<h) (hd : h≤d)
    (g s : ℕ→ℕ) (rep : d*g 0=2^b+h) (gp : ∀i≤L, 0<g i)
    (steps : ∀ i<L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32∣1+g i) :
    (∑ i ∈ Finset.range L, s i)^2 ≤ 196*d ∧
    ∀ x y w : ℕ, 0<w → x<y → y+w≤(∑ i ∈ Finset.range L, s i) →
      (g 0-1)/2^x%2^w=(g 0-1)/2^y%2^w → 2^w<d := by
  let T := ∑ i ∈ Finset.range L, s i
  let P := orderOf (2:ZMod d)
  have pe : (2:ZMod d)^P=1 := pow_orderOf_eq_one _
  have per : 2^P ≡ 1 [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact pe)
  have d0 := od.pos
  have pos : 0<P := by
    have hp := Nat.totient_pos.mpr d0
    have phi : (2:ZMod d)^d.totient=1 := by
      by_cases z : d=1
      · subst d; exact Subsingleton.elim _ _
      · have gt : 1<d := by omega
        have mo : 2^d.totient ≡ 1 [MOD d] := by
          change 2^d.totient%d=1%d
          rw [Nat.pow_totient_mod_eq_one gt (Nat.coprime_two_left.mpr od),Nat.mod_eq_of_lt gt]
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mo
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one phi) hp
  have phase := phase_bound od h0 hd pos per g s rep gp steps
  have dp : T≤P := by have := Nat.mod_lt (b-3) pos; dsimp [T]; omega
  by_cases zero : L=0
  · subst L
    constructor
    · simp
    · intro x y w wp _ limit
      simp at limit
      omega
  have first := (steps 0 (by omega)).2.2
  have fbig : 31 ≤ g 0 := by have := Nat.le_of_dvd (by omega : 0 < 1+g 0) first; omega
  have qle : g 0 ≤ 2^b+1 := Nat.le_of_mul_le_mul_left (by
    rw [rep,mul_add,mul_one]; have := Nat.le_mul_of_pos_left (2^b) od.pos; omega) od.pos
  have b0 : 0<b := by
    cases b with
    | zero => norm_num at qle; omega
    | succ b => omega
  have tb : T≤b := by have := Nat.mod_le (b-3) P; dsimp [T]; omega
  have head : g 0-1=2^b/d := by
    have g1 : 1≤g 0 := by omega
    have form : d*(g 0-1)+d=2^b+h := by rw [←rep,←Nat.mul_add_one, Nat.sub_add_cancel g1]
    apply (Nat.div_eq_of_lt_le _ _).symm
    · rw [mul_comm]; omega
    · rw [Nat.add_mul,one_mul,mul_comm (g 0-1) d]; omega
  refine ⟨capacity od head tb dp (clean_bits g s gp steps),?_⟩
  exact repeated_window od head tb dp

set_option maxHeartbeats 4000000 in
/-- A binary zero can follow only prefix 15 modulo 48. The finite recurrence triples the available bit width for each doubling of the word bound. -/
theorem cubic_capacity {d b N T : ℕ} (do' : Odd d) (head : N=2^b/d)
    (time : T≤b) (distinct : T≤orderOf (2:ZMod d))
    (good : ∀ u<T, (N/2^u)%2=0 → (N/2^(u+1))%48=15) :
    T^3 ≤ 483^3*d := by
  classical
  let count : ℕ → ℕ → ℕ := Nat.rec (fun _ => 1) (fun _ previous r =>
    previous ((2*r+1)%48) + if r=15 then previous ((2*r)%48) else 0)
  have count_succ (n r : ℕ) : count (n+1) r = count n ((2*r+1)%48) +
    if r=15 then count n ((2*r)%48) else 0 := rfl
  let pool : ℕ → ℕ → Finset ℕ := Nat.rec (fun _ => {0}) (fun n previous r =>
    ((previous ((2*r+1)%48)).image fun x => 2^n+x) ∪
      if r=15 then previous ((2*r)%48) else ∅)
  have pool_succ (n r : ℕ) : pool (n+1) r =
    ((pool n ((2*r+1)%48)).image fun x => 2^n+x) ∪
      if r=15 then pool n ((2*r)%48) else ∅ := rfl
  have bound_pool (n r : ℕ) : (pool n r).card ≤ count n r := by
    induction n generalizing r with
    | zero => simp [count,pool]
    | succ n ih =>
      rw [pool_succ,count_succ]
      apply (card_union_le _ _).trans
      apply Nat.add_le_add (card_image_le.trans (ih _))
      split <;> simp [ih]

  have count_step (n r : ℕ) (hr : r<48) : count (n+9) r ≤ 2*count (n+6) r := by
    induction n generalizing r with
    | zero =>
      have base : ∀ i : Fin 48, count 9 i.val ≤ 2*count 6 i.val := by dsimp only [count]; decide
      exact base ⟨r,hr⟩
    | succ n ih =>
      rw [Nat.succ_add,Nat.succ_add]
      rw [count_succ (n+9) r, count_succ (n+6) r]
      have A := ih ((2*r+1)%48) (Nat.mod_lt _ (by decide))
      have B := ih (2*r%48) (Nat.mod_lt _ (by decide))
      split <;> omega

  have count_inc (n r : ℕ) : count n r ≤ count (n+1) r := by
    induction n generalizing r with
    | zero => simp [count]
    | succ n ih =>
      rw [count_succ (n+1) r, count_succ n r]
      have A := ih ((2*r+1)%48)
      have B := ih ((2*r)%48)
      split <;> omega

  have count_bound (k r : ℕ) (hr : r<48) : count (3*k) r ≤ 5*2^k := by
    have pre : ∀ k, count (3*k+6) r ≤ 5*2^k := by
      intro k
      induction k with
      | zero =>
        have base : ∀ i : Fin 48, count 6 i.val ≤ 5 := by dsimp only [count]; decide
        simpa using base ⟨r,hr⟩
      | succ k ih =>
        have h := count_step (3*k) r hr
        rw [show 3*(k+1)+6=3*k+9 by omega,pow_succ]
        omega
    have mono : Monotone (fun n => count n r) := monotone_nat_of_le_succ (fun n => count_inc n r)
    exact (mono (by omega : 3*k≤3*k+6)).trans (pre k)

  have recognized (N T t w : ℕ) (bound : t+w≤T)
      (good : ∀ u<T, (N/2^u)%2=0 → (N/2^(u+1))%48=15) :
      (N/2^t)%2^w ∈ pool w ((N/2^(t+w))%48) := by
    induction w with
    | zero => simp [pool,Nat.mod_one]
    | succ w ih =>
      let q := N/2^t
      let z := q/2^w
      let r := z/2%48
      have actual : N/2^(t+w)=z := by dsimp [z,q]; rw [Nat.div_div_eq_div_mul,pow_add]
      have upper : N/2^(t+(w+1))=z/2 := by
        rw [show t+(w+1)=t+w+1 by omega,pow_succ,←Nat.div_div_eq_div_mul,actual]
      have tail := ih (by omega)
      rw [actual] at tail
      simp only [upper,pool_succ]
      change q%2^(w+1)∈((pool w ((2*r+1)%48)).image fun x => 2^w+x) ∪
        (if r=15 then pool w ((2*r)%48) else ∅)
      have parts : q%2^(w+1) = q%2^w+2^w*(z%2) := by rw [pow_succ,Nat.mod_mul]
      have flag : z=z%2+2*(z/2) := (Nat.mod_add_div z 2).symm
      by_cases bit : z%2=0
      · have yes := good (t+w) (by omega) (by rwa [actual])
        rw [show t+w+1=t+(w+1) by omega,upper] at yes
        apply mem_union_right
        rw [if_pos (show r=15 from yes),parts,bit,mul_zero,add_zero]
        have zr : z%48=2*r%48 := by
          have eq : z=2*(z/2) := by omega
          exact (congrArg (·%48) eq).trans ((Nat.mod_modEq (z/2) 48).symm.mul_left 2)
        rwa [←zr]
      · have one : z%2=1 := by omega
        apply mem_union_left
        apply mem_image.mpr
        have zr : z%48=(2*r+1)%48 := by
          have top := ((Nat.mod_modEq (z/2) 48).symm.mul_left 2).add_right 1
          calc z%48 = (2*(z/2)+1)%48 := congrArg (·%48) (by omega)
               _ = _ := top
        exact ⟨q%2^w,by rwa [←zr],by rw [parts,one,mul_one,add_comm]⟩

  have d0 := do'.pos
  have scale : ∃ k : ℕ, d≤8^k :=
    ⟨d, (Nat.le_of_lt d.lt_two_pow_self).trans (Nat.pow_le_pow_left (by decide : 2≤8) _)⟩
  let k := Nat.find scale
  have big : d≤8^k := Nat.find_spec scale
  let W := T-3*k
  have per0 : 0<orderOf (2:ZMod d) := by
    by_cases z : T=0
    · have phi := Nat.totient_pos.mpr d0
      have one : (2:ZMod d)^d.totient=1 := by
        by_cases h : d=1
        · subst d; exact Subsingleton.elim _ _
        · have gt : 1<d := by omega
          have mod : 2^d.totient ≡ 1 [MOD d] := by
            change 2^d.totient%d=1%d
            rw [Nat.pow_totient_mod_eq_one gt (Nat.coprime_two_left.mpr do'),Nat.mod_eq_of_lt gt]
          simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mod
      exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one one) phi
    · omega
  have finite : IsOfFinOrder (2:ZMod d) := orderOf_pos_iff.mp per0
  let B := b-T
  let code := fun j : ℕ => 2^(3*k)*(2^(B+j)%d)/d
  have inject : Set.InjOn code (Finset.range W) := by
    intro i hi j hj same
    apply residue_inj (B:=B) rfl finite (show W≤orderOf (2:ZMod d) by dsimp [W]; omega) hi hj
    apply code_inj d0 (show d≤2^(3*k) by simpa [pow_mul] using big)
    exact same
  have land : (Finset.range W).image code ⊆ (Finset.range 48).biUnion (pool (3*k)) := by
    intro v hv
    obtain ⟨j,mem,rfl⟩ := Finset.mem_image.mp hv
    have jsmall := Finset.mem_range.mp mem
    let t := T-3*k-j
    have depth : b=(B+j)+(3*k)+t := by dsimp [B,W,t] at *; omega
    have val := window_value (e:=B+j) (w:=3*k) (t:=t) d0 head depth
    have word := recognized N T t (3*k) (by dsimp [W,t] at *; omega) good
    apply Finset.mem_biUnion.mpr
    refine ⟨(N/2^(t+3*k))%48, Finset.mem_range.mpr (Nat.mod_lt _ (by decide : 0<48)), ?_⟩
    change 2^(3*k)*(2^(B+j)%d)/d∈_
    rwa [←val]
  have bound : T≤3*k+240*2^k := by
    have sum := Finset.card_biUnion_le_card_mul (Finset.range 48) (pool (3*k)) (5*2^k)
      (fun r mem => (bound_pool _ _).trans (count_bound k r (Finset.mem_range.mp mem)))
    have count := (Finset.card_le_card land).trans sum
    simp only [Finset.card_range] at count
    rw [Finset.card_image_of_injOn inject,Finset.card_range] at count
    dsimp [W] at count; omega
  by_cases zero : k=0
  · rw [zero] at bound; norm_num at bound; exact (Nat.pow_le_pow_left bound 3).trans (by norm_num; omega)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero zero
  have small : 8^j<d := Nat.lt_of_not_ge (Nat.find_min scale (show j<k by omega))
  have jk : j+1≤2^j := j.lt_two_pow_self
  rw [hj,pow_succ] at bound
  have size : T≤483*2^j := by omega
  calc
    T^3 ≤ (483*2^j)^3 := Nat.pow_le_pow_left size 3
    _ = 483^3*8^j := by rw [mul_pow,pow_right_comm]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left _ small.le

theorem vertex_mod_three {L : ℕ} (g s : ℕ → ℕ) (pr : ∀i≤L, (g i).Prime)
    (steps : ∀ i<L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32∣1+g i) :
    ∀ i, i+1<L → g i%3=1 := by
  have high (i : ℕ) (hi : i<L) : 31≤g i := by
    have := Nat.le_of_dvd (by omega : 0<1+g i) (steps i hi).2.2
    omega
  have mod3 (i : ℕ) (hi : i+1<L) : g i%3=1 := by
    have big := high i (by omega)
    have big' := high (i+1) hi
    have p := pr i (by omega)
    have q := pr (i+1) (by omega)
    have t : Nat.Prime 3 := by decide
    have ne : ¬3∣g i := fun h => (by omega : 3≠g i) ((Nat.prime_dvd_prime_iff_eq t p).mp h)
    have ne' : ¬3∣g (i+1) := fun h => (by omega : 3≠g (i+1)) ((Nat.prime_dvd_prime_iff_eq t q).mp h)
    have nxt : ¬3∣g i+1 := by
      rw [←(steps i (by omega)).2.1]
      exact fun h => (t.dvd_mul.mp h).elim (fun h => (by decide : ¬3∣2) (t.dvd_of_dvd_pow h)) ne'
    omega
  exact mod3

theorem peak_cost {d b h L : ℕ} (od : Odd d) (h0 : 0<h) (hd : h≤d)
    (g s : ℕ→ℕ) (rep : d*g 0=2^b+h) (gp : ∀i≤L, 3≤g i)
    (steps : ∀ i<L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32∣1+g i) :
    ∀ i<L, 2^(s i) ≤ 2*d := by
  have route : ∀ i≤L, ∃ b h, 0<h ∧ h≤d ∧ d*g i=2^b+h := by
    intro i
    induction i with
    | zero => intro _; exact ⟨b,h,h0,hd,rep⟩
    | succ i ih =>
      intro hi
      obtain ⟨B,H,ok,small,form⟩ := ih (by omega)
      obtain ⟨minimum,edge,_⟩ := steps i hi
      obtain ⟨_,z,zp,zd,rz⟩ := affine_edge od.pos ok small form (by omega : 0<s i)
        (by decide : 0<1) (gp _ hi) (by simpa using edge)
      exact ⟨B-s i,z,zp,zd,by simpa using rz⟩
  intro i hi
  obtain ⟨B,H,hp,small,form⟩ := route i (by omega)
  obtain ⟨minimum,edge,_⟩ := steps i hi
  obtain ⟨lt,_,_,_,_⟩ := affine_edge od.pos hp small form (by omega : 0<s i)
    (by decide : 0<1) (gp _ hi) (by simpa using edge)
  have sum : d*(g i+1)=2^B+(H+d) := by rw [mul_add,mul_one,form]; omega
  have dvd : 2^(s i) ∣ 2^B+(H+d) := by rw [←sum,←edge]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have := Nat.le_of_dvd (by omega : 0<H+d) ((Nat.dvd_add_right (pow_dvd_pow 2 lt.le)).mp dvd)
  omega

theorem affine_cube {d b h L : ℕ} (od : Odd d) (h0 : 0<h) (hd : h≤d)
    (g s : ℕ→ℕ) (rep : d*g 0=2^b+h) (gp : ∀i≤L, 0<g i)
    (steps : ∀ i<L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32∣1+g i)
    (allowed : ∀i<L, g i%3=1) :
    (∑ i ∈ Finset.range L, s i)^3 ≤ 483^3*d := by
  let T := ∑ i ∈ Finset.range L, s i
  let P := orderOf (2:ZMod d)
  have pe : (2:ZMod d)^P=1 := pow_orderOf_eq_one _
  have per : 2^P ≡ 1 [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact pe)
  have d0 := od.pos
  have pos : 0<P := by
    have hp := Nat.totient_pos.mpr d0
    have phi : (2:ZMod d)^d.totient=1 := by
      by_cases z : d=1
      · subst d; exact Subsingleton.elim _ _
      · have gt : 1<d := by omega
        have mo : 2^d.totient ≡ 1 [MOD d] := by
          change 2^d.totient%d=1%d
          rw [Nat.pow_totient_mod_eq_one gt (Nat.coprime_two_left.mpr od),Nat.mod_eq_of_lt gt]
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mo
    exact Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one phi) hp
  have phase := phase_bound od h0 hd pos per g s rep gp steps
  have dp : T≤P := by have := Nat.mod_lt (b-3) pos; dsimp [T]; omega
  by_cases zero : L=0
  · subst L; simp
  have first := (steps 0 (by omega)).2.2
  have fbig : 31 ≤ g 0 := by have := Nat.le_of_dvd (by omega : 0 < 1+g 0) first; omega
  have qle : g 0 ≤ 2^b+1 := Nat.le_of_mul_le_mul_left (by
    rw [rep,mul_add,mul_one]; have := Nat.le_mul_of_pos_left (2^b) od.pos; omega) od.pos
  have b0 : 0<b := by
    cases b with
    | zero => norm_num at qle; omega
    | succ b => omega
  have tb : T≤b := by have := Nat.mod_le (b-3) P; dsimp [T]; omega
  have head : g 0-1=2^b/d := by
    have g1 : 1≤g 0 := by omega
    have form : d*(g 0-1)+d=2^b+h := by rw [←rep,←Nat.mul_add_one, Nat.sub_add_cancel g1]
    apply (Nat.div_eq_of_lt_le _ _).symm
    · rw [mul_comm]; omega
    · rw [Nat.add_mul,one_mul,mul_comm (g 0-1) d]; omega
  apply cubic_capacity od head tb dp
  intro u hu even
  have mod := at_zero_index (fun z => z%3=1) g s gp steps allowed u hu even
  have low := clean_bits g s gp steps u hu even
  rw [pow_succ,←Nat.div_div_eq_div_mul]
  omega


theorem polynomial_bound (s : ℕ) : s^3 ≤ 4*2^s := by
  by_cases h : s≤4
  · interval_cases s <;> decide
  obtain ⟨k,rfl⟩ : ∃ k, s=4+k := ⟨s-4,by omega⟩
  clear h
  induction k with
  | zero => decide
  | succ k ih =>
    have inc : (4+(k+1))^3 ≤ 2*(4+k)^3 := by nlinarith only [Nat.zero_le k,Nat.zero_le (k^2),Nat.zero_le (k^3)]
    have hh := Nat.mul_le_mul_left 2 ih
    rw [show 4+(k+1)=4+k+1 by omega] at inc
    rw [show 4+(k+1)=4+k+1 by omega,pow_succ 2]
    omega

theorem full_cube {d b h L : ℕ} (od : Odd d) (h0 : 0<h) (hd : h≤d)
    (g s : ℕ→ℕ) (rep : d*g 0=2^b+h) (pr : ∀i≤L, (g i).Prime ∧ 3≤g i)
    (steps : ∀ i<L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32∣1+g i) :
    (∑ i ∈ Finset.range L, s i)^3 ≤ 966^3*d := by
  cases L with
  | zero => simp
  | succ k =>
    have p := affine_cube (L:=k) od h0 hd g s rep (fun i hi => (pr i (by omega)).1.pos)
      (fun i hi => steps i (by omega)) (fun i hi => vertex_mod_three g s (fun i hi => (pr i hi).1) steps i (by omega))
    have peak := peak_cost od h0 hd g s rep (fun i hi => (pr i hi).2) steps k (by omega)
    let U := ∑ i ∈ Finset.range k, s i
    have ec : (s k)^3 ≤ 483^3*d := by
      have a := polynomial_bound (s k)
      norm_num at *
      omega
    rw [Finset.sum_range_succ]
    change (U+s k)^3≤966^3*d
    rcases le_total U (s k) with lt|lt
    · have comp := Nat.pow_le_pow_left (by omega : U+s k≤2*s k) 3
      rw [mul_pow] at comp
      norm_num at comp ⊢; omega
    · have comp := Nat.pow_le_pow_left (by omega : U+s k≤2*U) 3
      rw [mul_pow] at comp
      change U^3 ≤ 483^3*d at p
      norm_num at comp p ⊢; omega

/-- A proper nonprimitive seed cofactor is one more than a power of two. -/
theorem classify {a d p : ℕ} (ha : 0<a) (hd : 2<d) (pp : p.Prime)
    (seed : d*p=2^a+1) :
    orderOf (2:ZMod d)=2*a ∨
      ∃ t r : ℕ, 0<t ∧ Odd r ∧ r.Prime ∧ d=2^t+1 ∧ a=t*r  := by
  have divisor_interval {a d p F : ℕ} (dp : 0<d) (pp : p.Prime)
      (seed : d*p=2^a+1) (left : d∣F) (right : F∣2^a+1) :
      F=d ∨ F=2^a+1 := by
    obtain ⟨x,eq⟩ := left
    rw [←seed,eq] at right
    have xp := (Nat.dvd_of_mul_dvd_mul_left dp right)
    rcases pp.eq_one_or_self_of_dvd x xp with h|h
    · simp [eq,h]
    · exact Or.inr (by rw [eq,h,seed])

  let P := orderOf (2:ZMod d)
  have test (n : ℕ) : d ∣ 2^n+1 ↔ (2:ZMod d)^n = -1 := by
    rw [←ZMod.natCast_eq_zero_iff]; push_cast; constructor <;> intro h <;> linear_combination h
  have neg := (test a).mp (seed ▸ dvd_mul_right d p)
  have div : P∣2*a := orderOf_dvd_of_pow_eq_one (by rw [Nat.mul_comm,pow_mul,neg]; ring)
  have miss : ¬P∣a := by
    intro dv
    have eq := orderOf_dvd_iff_pow_eq_one.mp dv
    have bad : ((2:ℕ):ZMod d)=0 := by push_cast; linear_combination neg-eq
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp bad
    have := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have pos : 0<P := Nat.pos_of_dvd_of_pos div (by omega)
  have evenP : Even P := by
    by_contra h
    have cop := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp h)
    exact miss (cop.dvd_of_dvd_mul_left div)
  obtain ⟨t,Pt⟩ := evenP
  have t0 : 0<t := by omega
  have PE : P=2*t := by omega
  rw [PE] at div
  obtain ⟨r,ar⟩ := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) div
  have ro : Odd r := by
    by_contra h
    obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp h
    exact miss ⟨k,by rw [PE,ar,hk]; ring⟩
  have sq : ((2:ZMod d)^t)^2=1 := by rw [←pow_mul,mul_comm,←PE]; exact pow_orderOf_eq_one _
  have small : (2:ZMod d)^t = -1 := by
    obtain ⟨k,hk⟩ := ro
    rwa [ar,hk,pow_mul,pow_succ,pow_mul,sq,one_pow,one_mul] at neg
  have divOdd (t r : ℕ) (o : Odd r) : 2^t+1 ∣ 2^(t*r)+1 := by
    simpa [pow_mul] using o.nat_add_dvd_pow_add_pow (2^t) 1
  by_cases h : r=1
  · exact Or.inl (by simpa [ar,h] using PE)
  have t_lt : t<a := by have := ro.pos; nlinarith only [ar,t0,show 2≤r by omega]
  have dval := divisor_interval (by omega) pp seed ((test t).mpr small) (ar ▸ divOdd t r ro)
  have d_eq : d=2^t+1 := (dval.resolve_right (by have := Nat.pow_lt_pow_right (by decide : 1<2) t_lt; omega)).symm
  refine Or.inr ⟨t,r,t0,ro,Nat.prime_def.mpr ⟨by have := ro.pos; omega, ?_⟩,d_eq,ar⟩
  intro v vr
  obtain ⟨w,eq⟩ := vr
  have ovow : Odd v ∧ Odd w := Nat.odd_mul.mp (eq ▸ ro)
  have mid := divisor_interval (by omega) pp seed (d_eq ▸ divOdd t v ovow.1)
    (show 2^(t*v)+1∣2^a+1 by rw [ar,eq,←Nat.mul_assoc]; exact divOdd _ _ ovow.2)
  rcases mid with hh|hh
  · rw [d_eq] at hh
    have eq' := Nat.pow_right_injective (by decide : 2≤2) (Nat.add_right_cancel hh)
    exact Or.inl (by nlinarith only [eq',t0,ovow.1.pos])
  · have eq' := Nat.pow_right_injective (by decide : 2≤2) (Nat.add_right_cancel hh)
    exact Or.inr (Nat.eq_of_mul_eq_mul_left t0 (eq'.trans ar))

theorem traced_routes : ∀ {a c : ℕ}, 0 < a → Odd c → ∀ S : Finset ℕ,
  (∀ p ∈ S, p.Prime ∧ Odd p) →
  (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
    (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S,p) →
  ∀ q ∈ S, c+1 < q →
  let R := fun (a q d M : ℕ) =>
    ∃ n : ℕ, ∃ g s m : ℕ → ℕ, Odd d ∧ (∀ i, Odd (m i)) ∧
        d*g 0=2^a+1 ∧ d*∏ i ∈ Finset.range n, m i = M ∧
        (∀ i ≤ n, (g i).Prime ∧ Odd (g i)) ∧
        (∀ i < n, 0 < s i ∧ 2^(s i)*(m i*g (i+1))=g i+1) ∧ g n=q
  ∃ d M, R a q d M := by
  classical
  let route (a q d M : ℕ) : Prop :=
    ∃ n : ℕ, ∃ g s m : ℕ → ℕ, Odd d ∧ (∀ i, Odd (m i)) ∧
      d*g 0=2^a+1 ∧ d*∏ i ∈ Finset.range n, m i = M ∧
      (∀ i ≤ n, (g i).Prime ∧ Odd (g i)) ∧
      (∀ i < n, 0 < s i ∧ 2^(s i)*(m i*g (i+1))=g i+1) ∧ g n=q

  have route_start {a q d : ℕ} (h : d*q=2^a+1) (od : Odd d) (pq : q.Prime) (oq : Odd q) :
      route a q d d := by
    exact ⟨0,fun _ => q,fun _ => 1,fun _ => 1,od,fun _ => odd_one,h,by simp,fun _ _ => ⟨pq,oq⟩,fun _ hi => by omega,rfl⟩

  have route_extend {a q p d M e h : ℕ} (rt : route a q d M) (e0 : 0 < e)
      (div : 2^e*(h*p)=q+1) (oh : Odd h) (pp : p.Prime) (op : Odd p) :
      route a p d (M*h) := by
    obtain ⟨n,g,s,m,od,om,seed,cost,pr,steps,endpt⟩ := rt
    let G (i : ℕ) := if i=n+1 then p else g i
    let H (i : ℕ) := if i=n then h else m i
    let E (i : ℕ) := if i=n then e else s i
    refine ⟨n+1,G,E,H,od,fun i => by dsimp [H]; split_ifs <;> first | exact oh | exact om _,by simpa [G] using seed,?_,?_,?_,by simp [G]⟩
    · rw [Finset.prod_range_succ]
      have old : (∏ i ∈ Finset.range n, H i) = ∏ i ∈ Finset.range n, m i := Finset.prod_congr rfl (fun i hi => by simp [H,(Finset.mem_range.mp hi).ne])
      simp [old,H,←mul_assoc,cost]
    · intro i hi
      by_cases last : i=n+1
      · simpa [G,last] using And.intro pp op
      · simpa [G,last] using pr i (by omega)
    · intro i hi
      by_cases last : i=n
      · subst i; simpa [G,H,E,endpt] using And.intro e0 div
      · have dif : i+1 ≠ n+1 := by omega
        have dif' : i ≠ n+1 := by omega
        simpa [G,H,E,last,dif,dif'] using steps i (by omega)

  have prime_edge {p q : ℕ} (pp : p.Prime) (op : Odd p) (oq : Odd q)
      (dv : p ∣ 1+q) : ∃ e h : ℕ, 0 < e ∧ Odd h ∧ 2^e*(h*p)=q+1 := by
    let e := (1+q).factorization 2
    let x := ordCompl[2] (1+q)
    have de : 2^e*x=1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
    have ep : 0 < e := Nat.prime_two.factorization_pos_of_dvd (by omega) (by obtain ⟨v,hv⟩ := oq; exact ⟨v+1,by omega⟩)
    have px : p ∣ x := by
      rw [←de] at dv
      apply (pp.dvd_mul.mp dv).resolve_left
      intro bad
      have p2 := pp.dvd_of_dvd_pow bad
      have le := Nat.le_of_dvd (by decide : 0<2) p2
      have := pp.two_le; obtain ⟨v,hv⟩ := op; omega
    have xd : ¬ 2 ∣ x := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q ≠ 0)
    have xo : Odd x := ⟨x/2,by omega⟩
    obtain ⟨h,hh⟩ := px
    refine ⟨e,h,ep,?_,by simpa [←hh,mul_comm h p,Nat.add_comm 1] using de⟩
    rw [hh] at xo
    exact (Nat.odd_mul.mp xo).2

  have route_of_balance {a c : ℕ} (ha : 0 < a) (hc : Odd c) (S : Finset ℕ)
      (hp : ∀ p ∈ S, p.Prime ∧ Odd p)
      (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
        (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S,p))
      {q : ℕ} (hq : q ∈ S) (large : c+1 < q) : ∃ d M : ℕ, route a q d M := by
    classical
    let U := ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)
    have cap (q : ℕ) (hq : q ∈ S) : q ≤ S.sup id := Finset.le_sup (f:=id) hq
    have step {q : ℕ} (hq : q ∈ S) (big : c+1<q) : q ∣ 2^a+1 ∨ ∃ p ∈ S, q<p ∧ q ∣ 1+p := by
      have pq := (hp q hq).1
      have dv : q ∣ U*(∏ p ∈ S, (1+p)) := by
        dsimp [U]; rw [bal]; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) _
      rcases pq.dvd_mul.mp dv with left|right
      · left
        obtain ⟨p,pp,dqp⟩ := (pq.prime.dvd_finsetProd_iff _).mp left
        have prp := Nat.prime_of_mem_primeFactors pp
        have nz2 : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
        have hfac : (2^a*c).factorization p = (2^a).factorization p + c.factorization p := by rw [Nat.factorization_mul nz2 hc.pos.ne',Finsupp.add_apply]
        by_cases eq : p=2
        · subst p
          have cv := Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat
          simpa [hfac,cv,Nat.factorization_pow,Nat.prime_two.factorization_self,Nat.add_comm] using dqp
        · have fv : (2^a).factorization p=0 := Nat.factorization_eq_zero_of_not_dvd (fun h =>
            eq ((Nat.prime_dvd_prime_iff_eq prp Nat.prime_two).mp (prp.dvd_of_dvd_pow h)))
          rw [hfac,fv,zero_add] at dqp
          have vle := Nat.le_of_dvd hc.pos (Nat.ordProj_dvd c p)
          have sz := Nat.le_of_dvd (by omega : 0 < 1+p^c.factorization p) dqp
          omega
      · right
        obtain ⟨p,hpS,hdiv⟩ := (pq.prime.dvd_finsetProd_iff _).mp right
        refine ⟨p,hpS,?_,hdiv⟩
        obtain ⟨u,hu⟩ := (hp p hpS).2
        obtain ⟨v,hv⟩ := (hp q hq).2
        have le := Nat.le_of_dvd (by omega : 0<1+p) hdiv
        by_contra! h
        have eq : q=p := by omega
        rw [←eq] at hdiv
        have one : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl q)).mpr hdiv
        exact pq.not_dvd_one one
    have trace : ∀ j q : ℕ, S.sup id-q=j → q∈S → c+1<q → (∃ d M, route a q d M) := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
        intro q jd hq big
        rcases step hq big with hd|⟨p,pm,lt,div⟩
        · obtain ⟨d,hd⟩ := hd
          have odSeed : Odd (2^a+1) := (even_two.pow_of_ne_zero ha.ne').add_one
          rw [hd] at odSeed
          exact ⟨d,d,route_start (by rw [hd,Nat.mul_comm]) (Nat.odd_mul.mp odSeed).2 (hp q hq).1 (hp q hq).2⟩
        · obtain ⟨d,M,path⟩ := ih (S.sup id-p) (by have := cap p pm; omega) p rfl pm (by omega)
          obtain ⟨e,x,ep,ox,hx⟩ := prime_edge (hp q hq).1 (hp q hq).2 (hp p pm).2 div
          exact ⟨d,M*x,route_extend path ep hx ox (hp q hq).1 (hp q hq).2⟩
    exact trace _ q rfl hq large
  intro a c ha hc S hp bal q hq large
  exact route_of_balance ha hc S hp bal hq large

/-- Every route preserves an affine representation with its current odd cofactor. -/
theorem route_affine : ∀ a q d M : ℕ,
  let R := fun (a q d M : ℕ) =>
    ∃ n : ℕ, ∃ g s m : ℕ → ℕ, Odd d ∧ (∀ i, Odd (m i)) ∧
        d*g 0=2^a+1 ∧ d*∏ i ∈ Finset.range n, m i = M ∧
        (∀ i ≤ n, (g i).Prime ∧ Odd (g i)) ∧
        (∀ i < n, 0 < s i ∧ 2^(s i)*(m i*g (i+1))=g i+1) ∧ g n=q
  R a q d M → Odd M ∧ ∃ b h : ℕ, b≤a ∧ 0 < h ∧ h ≤ M ∧ M*q=2^b+h := by
  intro a q d M R path
  obtain ⟨n,g,s,m,od,om,seed,cost,pr,ed,last⟩ := path
  let den (i : ℕ) := d*(∏ j ∈ Finset.range i, m j)
  have recur (i : ℕ) : den (i+1)=den i*m i := by simp [den,Finset.prod_range_succ,mul_assoc]
  have ods : ∀ i, Odd (den i) := by
    intro i
    induction i with
    | zero => simpa [den] using od
    | succ i ih => rw [recur]; exact ih.mul (om i)
  have rep : ∀ i ≤ n, ∃ b h : ℕ, b≤a ∧ 0 < h ∧ h ≤ den i ∧ den i*g i=2^b+h := by
    intro i
    induction i with
    | zero =>
      intro _; refine ⟨a,1,le_rfl,by decide,by simpa [den] using (show 1 ≤ d by have := od.pos; omega),by simpa [den] using seed⟩
    | succ i ih =>
      intro bound
      obtain ⟨b,h,ba,hpos,hd,form⟩ := ih (by omega)
      obtain ⟨pg,og⟩ := pr (i+1) bound
      have lo : 3 ≤ g (i+1) := by obtain ⟨x,hx⟩ := og; have := pg.two_le; omega
      obtain ⟨e0,edge⟩ := ed i (by omega)
      obtain ⟨_,v,vp,vd,hve⟩ := affine_edge (ods i).pos hpos hd form e0 (om i).pos lo edge
      exact ⟨b-s i,v,by omega,vp,vd.trans (by rw [recur]; exact Nat.le_mul_of_pos_right _ (om i).pos),by rw [recur]; exact hve⟩
  have fixed : den n=M := cost
  simpa only [←fixed,←last] using And.intro (ods n) (rep n le_rfl)

/-- The valuation budget outside a long path pays for its odd cofactor and its terminal prime. -/
theorem unused_binary_budget {b a h D L C e : ℕ} (ba : b≤a) (d0 : 0<D) (hd : h≤D)
    (g s : ℕ→ℕ) (rep : D*g 0=2^b+h) (gp : ∀i≤L, 2≤g i)
    (steps : ∀ i<L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32∣1+g i)
    (tax : (∑ i ∈ Finset.range L, s i)^e ≤ C*D) :
    let T := ∑ i ∈ Finset.range L, s i
    T^e*(g L-1) ≤ C*2^(a-T) := by
  intro T
  have floor : ∀ k≤L, 2^(∑ i ∈ Finset.range k, s i)*(g k-1) ≤ g 0-1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hi
      obtain ⟨cost,edge,_⟩ := steps k hi
      have gnext := gp (k+1) hi
      have two := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ s k by omega)
      have sub : 2^(s k)*(g (k+1)-1) ≤ g k-1 := by
        rw [Nat.mul_sub,Nat.mul_one,edge]; simp at two; omega
      rw [Finset.sum_range_succ,pow_add,mul_assoc]
      exact (Nat.mul_le_mul_left _ sub).trans (ih (by omega))
  have f0 := gp 0 (by omega)
  have gap : (g 0-1)*D ≤ 2^a := by
    have add : (g 0-1)*D+D=2^b+h := by rw [←rep,←Nat.add_one_mul,Nat.sub_add_cancel (by omega),mul_comm]
    have powle := Nat.pow_le_pow_right (by decide : 0<2) ba
    omega
  have all' : 2^T*((g L-1)*D)≤2^a := by
    rw [←mul_assoc]; exact (Nat.mul_le_mul_right _ (floor L le_rfl)).trans gap
  have last := gp L le_rfl
  have positive : 0<(g L-1)*D := Nat.mul_pos (by omega) d0
  have ta : T≤a := by
    by_contra! bigger
    have up := Nat.pow_lt_pow_right (by decide : 1<2) bigger
    have low := Nat.le_mul_of_pos_right (2^T) positive
    omega
  have upper : (g L-1)*D ≤ 2^(a-T) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^T)
    rwa [←pow_add,Nat.add_sub_of_le ta]
  calc
    _ ≤ (C*D)*(g L-1) := Nat.mul_le_mul_right _ tax
    _ = C*((g L-1)*D) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ upper

/-- When the same dyadic jump word occurs again, its total bit width is logarithmic in the affine denominator. -/
theorem repeated_cost_block {d L : ℕ} (g s : ℕ→ℕ) (gp : ∀i≤L, 0<g i)
    (steps : ∀ i<L, 5 ≤ s i ∧ 2^(s i)*g (i+1)=g i+1 ∧ 32∣1+g i)
    (windows : ∀ x y w : ℕ, 0<w → x<y → y+w≤(∑ i ∈ Finset.range L, s i) →
      (g 0-1)/2^x%2^w=(g 0-1)/2^y%2^w → 2^w<d)
    {j k : ℕ} (jp : 0<j) (kp : 0<k) (len : j+k≤L) (same : ∀i<k, s i=s (j+i)) :
    2^(∑ i ∈ Finset.range k, s i)<d := by
  let pref (v : ℕ) := ∑ i ∈ Finset.range v, s i
  have run : ∀ i≤L, (g 0-1)/2^(pref i)=g i-1 := by
    intro i
    induction i with
    | zero => simp [pref]
    | succ i ih =>
      intro hi
      have h := steps i hi
      have pos := gp (i+1) hi
      have pow : 2≤2^(s i) := Nat.pow_le_pow_right (by decide : 0<2) (show 1 ≤ s i by omega)
      rw [show pref (i+1)=pref i+s i by simp [pref,Finset.sum_range_succ],pow_add,←Nat.div_div_eq_div_mul,ih (by omega)]
      apply Nat.div_eq_of_lt_le
      · have rew : (g (i+1)-1)*2^(s i)+2^(s i)=g i+1 := by
          rw [←Nat.add_one_mul,Nat.sub_add_cancel (by omega),mul_comm,h.2.1]
        omega
      · have rew : (g (i+1)-1+1)*2^(s i)=g i+1 := by rw [Nat.sub_add_cancel (by omega),mul_comm,h.2.1]
        omega
  have mod (k i j : ℕ) (hi : i+k≤L) (hj : j+k≤L) (eq : ∀u<k, s (i+u)=s (j+u)) :
      g i ≡ g j [MOD 2^(∑ u ∈ Finset.range k, s (i+u))] := by
    induction k generalizing i j with
    | zero => simpa using (Nat.modEq_one : g i ≡ g j [MOD 1])
    | succ k ih =>
      have eq0 : s i=s j := by simpa using eq 0 (by omega)
      have tail := ih (i+1) (j+1) (by omega) (by omega) (fun u h => by simpa [←Nat.add_assoc,Nat.add_right_comm i 1 u,Nat.add_right_comm j 1 u] using eq (u+1) (by omega))
      have scaled := tail.mul_left' (2^(s i))
      rw [(steps i (by omega)).2.1,eq0,(steps j (by omega)).2.1] at scaled
      rw [Finset.sum_range_succ',add_zero,add_comm,pow_add]
      simpa [←Nat.add_assoc,Nat.add_right_comm i 1,eq0] using Nat.ModEq.add_right_cancel' 1 scaled
  have pospre (v : ℕ) (vp : 0<v) (vL : v≤L) : 0<pref v := by
    have lower : s 0 ≤ pref v := Finset.single_le_sum (fun i _ => Nat.zero_le (s i)) (Finset.mem_range.mpr vp)
    have h := (steps 0 (by omega)).1; omega
  have separate : pref j+pref k ≤ pref L := by
    have bound := Finset.sum_le_sum_of_subset_of_nonneg (s:=Finset.range (j+k)) (t:=Finset.range L)
      (Finset.range_mono len) (fun i _ _ => Nat.zero_le (s i))
    rw [Finset.sum_range_add] at bound
    have sums : (∑ i ∈ Finset.range k, s (j+i))=pref k := Finset.sum_congr rfl
      (fun i hi => (same i (Finset.mem_range.mp hi)).symm)
    rwa [sums] at bound
  apply windows 0 (pref j) (pref k) (pospre k kp (by omega)) (pospre j jp (by omega)) separate
  rw [pow_zero,Nat.div_one,run j (by omega)]
  have mm := mod k 0 j (by omega) len (by simpa using same)
  simp only [zero_add] at mm
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel (gp 0 (by omega)),Nat.sub_add_cancel (gp j (by omega))]
  exact mm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1.H2 := by
  classical
  intro one two c hc core
  obtain ⟨k₁,h₁⟩ := one c hc core
  obtain ⟨k₂,h₂⟩ := two c hc core
  let L := k₁+k₂+c+2
  refine ⟨L,?_⟩
  intro a S b u ha hs4 support primes bal f chain jumps size dec budget
  have po (p : ℕ) (mem : p ∈ S) : p.Prime ∧ Odd p := by
    have lower := (Finset.mem_Icc.mp (support mem)).1
    exact ⟨(primes p mem).1,(primes p mem).1.odd_of_ne_two (by omega)⟩
  let s := fun i => (1+f i).factorization 2
  have gp (i : ℕ) (hi : i≤L) : 0 < f i := (po _ (chain i hi)).1.pos
  have pure : ∀ i < L, 5 ≤ s i ∧ 2^(s i)*f (i+1)=f i+1 ∧ 32∣1+f i := by
    intro i hi
    obtain ⟨div,edge⟩ := jumps i hi
    have val := (Nat.factorization_le_iff_dvd (by decide : (32:ℕ)≠0) (by omega : 1+f i≠0)).mpr div 2
    refine ⟨(show (32:ℕ).factorization 2=5 from Nat.factorization_pow_self (n:=5) Nat.prime_two) ▸ val,?_,div⟩
    dsimp [s]; rw [←edge,Nat.add_comm (f i) 1]
    exact Nat.ordProj_mul_ordCompl_eq_self _ _
  have primes3 (i : ℕ) (hi : i≤L) : (f i).Prime ∧ 3≤f i :=
    ⟨(po _ (chain i hi)).1,(Finset.mem_Icc.mp (support (chain i hi))).1⟩
  have phase (d b h P : ℕ) (od : Odd d) (hpos : 0<h) (hs : h≤d) (rep : d*f 0=2^b+h)
      (p0 : 0<P) (per : 2^P ≡ 1 [MOD d]) :
      (∑ i ∈ Finset.range L, s i) ≤ 1+(b-3)%P ∧ (∑ i ∈ Finset.range L, s i)^2 ≤ 196*d ∧ (∑ i ∈ Finset.range L, s i)^3 ≤ 966^3*d ∧
      (∀ i<L, 2^(s i) ≤ 2*d) ∧ (∀ x y w : ℕ, 0<w → x<y → y+w≤(∑ i ∈ Finset.range L, s i) →
        (f 0-1)/2^x%2^w=(f 0-1)/2^y%2^w → 2^w<d) ∧
      ∀ j k : ℕ, 0<j → 0<k → j+k≤L → (∀i<k, s i=s (j+i)) → 2^(∑ i ∈ Finset.range k, s i)<d := by
    have words := entropy_tax od hpos hs f s rep gp pure
    exact ⟨phase_bound od hpos hs p0 per f s rep gp pure,words.1,full_cube od hpos hs f s rep primes3 pure,
     peak_cost od hpos hs f s rep (fun i hi => (primes3 i hi).2) pure,words.2,fun _ _ jp kp len same => repeated_cost_block f s gp pure words.2 jp kp len same⟩
  have big : c+1 < f 0 := by
    have ppos := (po _ (chain L le_rfl)).1.pos
    have s₁ : 2^L ≤ 31^L := Nat.pow_le_pow_left (by decide) _
    have s₂ := Nat.le_mul_of_pos_right (31^L) ppos
    have := L.lt_two_pow_self
    dsimp [L] at *; omega
  obtain ⟨d,M,path⟩ := traced_routes (by omega : 0 < a) hc S po bal _ (chain 0 (Nat.zero_le _)) big
  obtain ⟨oddM,b',h',ba',pos',bound',form⟩ := route_affine a (f 0) d M path
  have tot (D : ℕ) (o : Odd D) : 2^D.totient ≡ 1 [MOD D] := by
    by_cases one : D=1
    · subst D; exact Nat.modEq_one
    · have gt : 1<D := by have := o.pos; omega
      change 2^D.totient%D=1%D
      rw [Nat.pow_totient_mod_eq_one gt (Nat.coprime_two_left.mpr o),Nat.mod_eq_of_lt gt]
  have mp := Nat.totient_pos.mpr oddM.pos
  have costs := phase M b' h' M.totient oddM pos' bound' form mp (tot M oddM)
  have tax := costs.1.trans
    (show 1+(b'-3)%M.totient≤M.totient by have := Nat.mod_lt (b'-3) mp; omega)
  have unused2 := unused_binary_budget ba' oddM.pos bound' f s form
    (fun i hi => (po _ (chain i hi)).1.two_le) pure costs.2.1
  have unused3 := unused_binary_budget ba' oddM.pos bound' f s form
    (fun i hi => (po _ (chain i hi)).1.two_le) pure costs.2.2.1
  have finish_special (special : (d=1 ∧ ∃ k : ℕ, a=2^k) ∨
      ∃ t r : ℕ, 0<t ∧ Odd r ∧ r.Prime ∧ d=2^t+1 ∧ a=t*r) : False := by
    apply h₂ L (by dsimp [L]; omega) a S ha hs4 support primes bal f chain jumps size dec budget ⟨unused2,unused3⟩ phase
    exact ⟨d,M,path,tax,costs.2.1,costs.2.2.1,special⟩
  obtain ⟨n,g,v,m,od,om,seed,cost,pr,edges,last⟩ := path
  have pp := (pr 0 (Nat.zero_le _)).1
  by_cases one : d=1
  · rw [one,one_mul] at seed
    exact finish_special (Or.inl ⟨one,Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega) (seed ▸ pp)⟩)
  have d2 : 2<d := by obtain ⟨x,hx⟩ := od; omega
  rcases classify (by omega) d2 pp seed with eq|done
  · have per := tot d od
    have z : (2:ZMod d)^d.totient=1 := by
      have q := (ZMod.natCast_eq_natCast_iff _ _ _).mpr per
      push_cast at q; exact q
    have bound := Nat.le_of_dvd (Nat.totient_pos.mpr od.pos) (orderOf_dvd_of_pow_eq_one z)
    rw [eq] at bound
    have small := Nat.totient_le d
    have large : c<d := by dsimp [L] at budget; omega
    apply h₁ L (by dsimp [L]; omega) a S ha hs4 support primes bal f chain jumps size dec budget ⟨unused2,unused3⟩ phase
    exact ⟨d,M,⟨n,g,v,m,od,om,seed,cost,pr,edges,last⟩,large,eq,tax,costs.2.1,costs.2.2.1⟩
  · exact finish_special (Or.inr done)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R1
