import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.Fermat

/-!
# Bounding the odd prime exponents in the high-valuation branch

Write the exponent of two as a = 2^t m with m odd. At fixed t, the powers
of every prime dividing m are bounded independently of that prime. Only the
valuation t and, for each fixed t, the sizes of the odd primes remain to be bounded.

A purely dyadic completion of a cyclotomic block at base −2^k must contain
the prime 2^(k+1)−1. This locates a single possible Mersenne endpoint for all
squarefree divisors of m. For consecutive powers of any odd prime, a recurring
composite exponent makes an arithmetic progression of blocks spend a factor
of three. The fixed source has already spent at least two such factors.

The two children use only finite prime balances, with explicit restrictions
on their primes, nine impossible Fermat levels, and five infinite families
where the Fermat source must be composite. The converse constructs
an original unitary perfect number from every one of these balances.

The formal balance descends from the author of PR 55624 and Adam Carter. The
cyclotomic estimates adapt our earlier branch in PR 59740. The proof also
uses Möbius inversion, Fermat's little theorem, Euler's criterion and
Pocklington certificates for the published Fermat divisors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H2_R1

namespace CyclotomicCosts
namespace CyclotomicLayers
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B two_pow_of_no_odd_prime)
private theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem component_one_factor {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S,p.Prime) (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) {m : ℕ} (hm : m ∈ S) :
    r*(m+1) ≤ 2^u*m := by
  have comp : (∏ p ∈ S.erase m,p) ≤ ∏ p ∈ S.erase m,(p+1) :=
    Finset.prod_le_prod' fun p _ => Nat.le_succ p
  have pos : 0 < ∏ p ∈ S.erase m,p := Finset.prod_pos fun p h => (pr p (mem_of_mem_erase h)).pos
  rw [←Finset.mul_prod_erase S (fun p : ℕ => p+1) hm,←Finset.mul_prod_erase S (fun p : ℕ => p) hm] at bal
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ (r*(m+1))*(∏ p ∈ S.erase m,(p+1)) := Nat.mul_le_mul_left _ comp
       _ = _ := by simpa only [mul_assoc] using bal

/-- A charge-free isolated component forces a specific odd Mersenne index. -/
theorem zero_terminal {r u : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime ∧ 3 < p) (strict : r < 2^u)
    (bal : r*(∏ p ∈ S,(p+1))=2^u*(∏ p ∈ S,p)) :
    ∃ k : ℕ, k.Prime ∧ Odd k ∧ 2^k-1 ∈ S ∧
      2^u ≤ (2^u-r)*2^k ∧ (2^u-r)*2^k ≤ 3*2^u := by
  classical
  have p2 (p) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 := ⟨(pr p hp).1,by have := (pr p hp).2; omega⟩
  have clean : ∀ p : ℕ, p.Prime → p ∣ 2^u → p ∈ ({2} : Finset ℕ) := by
    intro p pp dv
    exact mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow dv))
  have identity : (2^0+1)*r*(∏ p ∈ S,(p+1))=2^(0+1)*(2^u)*(∏ p ∈ S,p) := by
    calc _ = 2*(r*(∏ p ∈ S,(p+1))) := by ring
         _ = _ := by rw [bal]; ring
  obtain ⟨L,sub,leaves,bound⟩ := master_gen p2 clean (by positivity) identity
    (fun q => ((q:ℚ)+1)/(q-1:ℚ)) (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  have sq : (r:ℚ) < (2:ℚ)^u := by exact_mod_cast strict
  have scaled : (2:ℚ)^u ≤ r*(∏ q ∈ L,((q:ℚ)+1)/(q-1:ℚ)) := by
    norm_num only [pow_zero,div_one,one_add_one_eq_two,Nat.cast_pow,Nat.cast_ofNat] at bound
    field_simp at bound
    linarith
  have hn : L.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    simp [eq] at scaled
    linarith
  have shape (q) (hq : q ∈ L) : ∃ k : ℕ, k.Prime ∧ Odd k ∧ q+1=2^k := by
    obtain ⟨k,hk⟩ := two_pow_of_no_odd_prime (M:=q+1) (by
      intro c pc c2 dv
      exact c2 (mem_singleton.mp (leaves q hq c pc c2 dv)))
    have eq : 2^k-1=q := by omega
    have kp : k.Prime := Nat.Prime.of_mersenne (by simpa only [mersenne,eq] using (pr q (sub hq)).1)
    refine ⟨k,kp,kp.odd_of_ne_two ?_,hk⟩
    rintro rfl
    have := (pr q (sub hq)).2
    norm_num at hk
    omega
  let m := L.min' hn
  have hm : m ∈ L := L.min'_mem hn
  have m4 : 4 ≤ m := (pr _ (sub hm)).2
  obtain ⟨k,kp,ko,mk⟩ := shape m hm
  have spread (q) (hq : q ∈ L) (s) (hs : s ∈ L) (lt : q < s) : 4*q+3 ≤ s := by
    obtain ⟨j,_,oj,ej⟩ := shape q hq
    obtain ⟨k,_,ok,ek⟩ := shape s hs
    have jk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
    have skip : j+2 ≤ k := by obtain ⟨b,hb⟩ := oj; obtain ⟨c,hc⟩ := ok; omega
    have power := Nat.pow_le_pow_right (by decide : 0 < 2) skip
    rw [pow_add] at power
    norm_num at power
    omega
  have tail := quadruple_tail L m m4 (fun q hq => L.min'_le _ hq) spread
  have one := component_one_factor (fun p h => (pr p h).1) bal (sub hm)
  have total := scaled.trans (mul_le_mul_of_nonneg_left tail (Nat.cast_nonneg r))
  have m4q : 4 ≤ (m:ℚ) := by exact_mod_cast m4
  rw [←mul_div_assoc,le_div_iff₀ (by linarith)] at total
  have weak : 2^u*(m-2) ≤ r*(m+1) := by
    exact_mod_cast (by simpa only [Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_ofNat] using total :
      (2:ℚ)^u*((m-2:ℕ):ℚ) ≤ r*(m+1))
  have rep := Nat.sub_add_cancel strict.le
  have cutoff := Nat.sub_add_cancel (show 2 ≤ m by omega)
  have placed : 2^k-1 = m := by omega
  refine ⟨k,kp,ko,(by rw [placed]; exact sub hm),?_,?_⟩
  · rw [←mk]
    nlinarith only [one,rep,congrArg (fun z : ℕ => z*(m+1)) rep]
  · rw [←mk]
    nlinarith only [weak,rep,congrArg (fun z : ℕ => z*(m+1)) rep,congrArg (fun z : ℕ => 2^u*z) cutoff]

private theorem nat_abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏d∈S,f d).natAbs=∏d∈S,(f d).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S old ih => rw [Finset.prod_insert old,Finset.prod_insert old,Int.natAbs_mul,ih]

/-- Möbius inversion after division by the leading monomial. -/
theorem normalized_cyclotomic {B s : ℕ} (b8 : 8≤B) (os : Odd s) :
    (((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^s.totient =
      ∏ i ∈ s.divisors,(1+1/(B:ℚ)^i)^(μ (s/i)) := by
  let f := fun d : ℕ => (((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^d.totient
  let g := fun d : ℕ => 1+1/(B:ℚ)^d
  have bp : 0<(B:ℚ) := by exact_mod_cast (by omega : 0<B)
  have pos {d : ℕ} (hd : 0<d) : (cyclotomic d ℤ).eval (-(B:ℤ))≠0 := by
    by_cases big : 2<d
    · exact (cyclotomic_pos big (-(B:ℤ))).ne'
    interval_cases d <;> norm_num [cyclotomic_one,cyclotomic_two] <;> omega
  have nf (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (pos hd))) (pow_ne_zero _ bp.ne')
  have ng (d : ℕ) (_ : 0<d) : g d≠0 := by dsimp [g]; positivity
  have fac (d : ℕ) (hd : 0<d) (od : Odd d) : (∏i∈d.divisors,f i)=g d := by
    have val := congrArg (Polynomial.eval (-(B:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,od.neg_pow] at val
    have abs : (∏i∈d.divisors,((cyclotomic i ℤ).eval (-(B:ℤ))).natAbs)=B^d+1 := by
      rw [←nat_abs_prod,val,show -(B:ℤ)^d-1 = -((B:ℤ)^d+1) by ring,Int.natAbs_neg]
      exact_mod_cast (Int.natAbs_natCast (B^d+1))
    dsimp only [f,g]
    rw [Finset.prod_div_distrib,←Nat.cast_prod,abs,Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    push_cast
    field_simp
  have inv := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero (R:=ℚ) (s:={d : ℕ | Odd d})
    (fun _ _ hd ho => ho.of_dvd_nat hd) nf ng).mp fac s os.pos os
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b^(μ a))] at inv
  exact inv.symm

/-- The aggregate omitted factors are controlled by the first remaining power B³. -/
private theorem product_tail (B : ℕ) (b8 : 8≤B) (E : Finset ℕ) (large : ∀ d∈E,3≤d) :
    (∏d∈E,(1+1/(B:ℚ)^d)) ≤ (((B:ℚ)^3+1)/((B:ℚ)^3-2)) := by
  classical
  let V := E.image (fun d => B^d)
  have inj := Nat.pow_right_injective (by omega : 2≤B)
  have low {d : ℕ} (dh : d∈E) := Nat.pow_le_pow_right (by omega : 0<B) (large d dh)
  have min (q : ℕ) (h : q∈V) : B^3≤q := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp h
    exact low dh
  have bp3 : 4≤B^3 := by nlinarith only [b8,Nat.mul_le_mul b8 b8,Nat.mul_le_mul (Nat.mul_le_mul b8 b8) b8]
  have gap (q : ℕ) (hq : q∈V) (r : ℕ) (hr : r∈V) (qr : q<r) : 4*q+3≤r := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e,eh,rfl⟩ := Finset.mem_image.mp hr
    have de : d<e := (Nat.pow_lt_pow_iff_right (by omega : 1<B)).mp qr
    have h := Nat.pow_le_pow_right (by omega : 0<B) (show d+1≤e by omega)
    rw [pow_succ] at h
    have hq : 4≤B^d := bp3.trans (low dh)
    nlinarith only [Nat.mul_le_mul_right (B^d) b8,h,hq]
  have cut := quadruple_tail V (B^3) bp3 min gap
  rw [Finset.prod_image (fun _ _ _ _ eq => inj eq)] at cut
  push_cast at cut
  apply le_trans _ cut
  apply Finset.prod_le_prod (fun d _ => by positivity)
  intro d dh
  have en : 4≤(B:ℚ)^d := by exact_mod_cast bp3.trans (low dh)
  rw [le_div_iff₀ (by linarith)]
  field_simp
  nlinarith

private theorem tail_numerics {b : ℚ} (hb : 8≤b) :
    1-1/b < (b/(b+1))*((b^3-2)/(b^3+1)) ∧
    (b/(b+1))*((b^3+1)/(b^3-2)) < 1-3/(4*b) ∧
    1 < ((b+1)/b)*((b^3-2)/(b^3+1)) ∧
    ((b+1)/b)*((b^3+1)/(b^3-2)) < 5/4 := by
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℚ, 0≤v ∧ b=v+8 := ⟨b-8,by linarith,by ring⟩
  have bp : 0<v+8 := by positivity
  have hi : 0<(v+8)^3-2 := by
    ring_nf
    positivity
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> rw [←sub_pos] <;> ring_nf <;> positivity

/-- Every squarefree odd cyclotomic block at B≥8 lies just to one side of
its leading monomial, in two disjoint explicit intervals. -/
theorem squarefree_range {B s : ℕ} (b8 : 8≤B) (odd : Odd s) (sq : Squarefree s) :
    let X:=((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs
    let M:=B^s.totient
    (M<X ∧ 4*X<5*M) ∨ (B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) := by
  classical
  intro X M
  let b := (B:ℚ)
  let G := fun d : ℕ => 1+1/b^d
  let E := s.divisors.erase 1
  let H := (b^3+1)/(b^3-2)
  have bp : (8:ℚ)≤b := by dsimp [b]; exact_mod_cast b8
  have pos : 0<b := by linarith
  have hpos : 0<H := by
    apply div_pos (by positivity)
    nlinarith only [bp,show 0≤(b-8)^3 by positivity,show 0≤(b-8)^2 by positivity]
  have gge (d : ℕ) : 1≤G d := le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/b^d)
  have gpo (d : ℕ) : 0<G d := zero_lt_one.trans_le (gge d)
  have all (d : ℕ) (hd : d∈E) : 3≤d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
    obtain ⟨t,e⟩ := od
    omega
  have above : (∏d∈E,G d)≤H := product_tail B b8 E all
  have lower : H⁻¹≤(∏d∈E,G d)⁻¹ := (inv_le_inv₀ hpos (Finset.prod_pos (fun d _ => gpo d))).mpr above
  have squeeze (d : ℕ) : (G d)⁻¹ ≤ (G d)^(μ (s/d)) ∧ (G d)^(μ (s/d))≤G d := by
    have gg := gge d
    have below : (G d)⁻¹ ≤ 1 := (inv_le_one₀ (gpo d)).mpr gg
    by_cases nz : μ (s/d)=0
    · rw [nz,zpow_zero]; exact ⟨below,gg⟩
    rcases (moebius_ne_zero_iff_eq_or.mp nz) with e|e
    · rw [e,zpow_one]; exact ⟨below.trans gg,le_rfl⟩
    · rw [e,zpow_neg_one]; exact ⟨le_rfl,below.trans gg⟩
  let V := ∏d∈E,(G d)^(μ (s/d))
  have bounds : H⁻¹≤V ∧ V≤H := by
    constructor
    · apply lower.trans
      rw [←Finset.prod_inv_distrib]
      exact Finset.prod_le_prod (fun d _ => (inv_pos.mpr (gpo d)).le) (fun d _ => (squeeze d).1)
    · exact (Finset.prod_le_prod (fun d _ => (zpow_pos (gpo d) _).le) (fun d _ => (squeeze d).2)).trans above
  have expression : (X:ℚ)/(M:ℚ)=(1+1/b)^(μ s)*V := by
    have t := normalized_cyclotomic b8 odd
    rw [←Finset.mul_prod_erase s.divisors _ (Nat.one_mem_divisors.mpr odd.pos.ne')] at t
    change (X:ℚ)/b^s.totient = (1+1/b^1)^(μ (s/1))*V at t
    simpa only [M,Nat.cast_pow,pow_one,Nat.div_one] using t
  have bn := tail_numerics bp
  have invH : H⁻¹=(b^3-2)/(b^3+1) := inv_div _ _
  have pos1 : 0 < 1+1/b := by positivity
  have lo := mul_le_mul_of_nonneg_left bounds.1 (zpow_pos pos1 (μ s)).le
  have hi := mul_le_mul_of_nonneg_left bounds.2 (zpow_pos pos1 (μ s)).le
  rw [←expression,invH] at lo
  rw [←expression] at hi
  have mpos : (0:ℚ)<M := by dsimp [M]; positivity
  have z := moebius_ne_zero_iff_eq_or.mp (moebius_ne_zero_iff_squarefree.mpr sq)
  rcases z with z|z
  · rw [z,zpow_one,show 1+1/b=(b+1)/b by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.2.2.1.trans_le lo)
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt bn.2.2.2)
    exact Or.inl ⟨by exact_mod_cast (show (M:ℚ)<X by linarith),by exact_mod_cast (show (4:ℚ)*X<5*M by linarith)⟩
  · rw [z,zpow_neg_one,show (1+1/b)⁻¹=b/(b+1) by field_simp] at lo hi
    have l := (lt_div_iff₀ mpos).mp (bn.1.trans_le lo)
    have h := (div_lt_iff₀ mpos).mp (hi.trans_lt bn.2.1)
    field_simp at l h
    have nl : b*M<b*X+M := by linarith
    have nh : 4*b*X+3*M<4*b*M := by linarith
    dsimp only [b] at nl nh
    exact Or.inr ⟨by exact_mod_cast nl,by exact_mod_cast nh⟩

theorem terminal_window {X k m u : ℕ} {S : Finset ℕ} (k3 : 3≤k)
    (ranges : (2^m<X ∧ 4*X<5*2^m) ∨
      (2^k*2^m<2^k*X+2^m ∧ 4*2^k*X+3*2^m<4*2^k*2^m))
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (bal : X*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : 2^(k+1)-1 ∈ S := by
  let B:=2^k
  let M:=2^m
  change (M<X ∧ 4*X<5*M) ∨ (B*M<B*X+M ∧ 4*B*X+3*M<4*B*M) at ranges
  have b8 : 8≤B := Nat.pow_le_pow_right (by decide : 0<2) k3
  have mp : 0<M := Nat.two_pow_pos m
  have den := Finset.prod_pos (s:=S) (f:=fun q : ℕ => q) (fun q h => (pr q h).1.pos)
  have more : (∏ q ∈ S,q) ≤ ∏ q ∈ S,(q+1) := Finset.prod_le_prod' (fun q _ => Nat.le_succ q)
  have leu := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left X more).trans bal.le) den
  have constraint (h : X<2^u) :
      ∃ j : ℕ, Odd j ∧ 2^j-1 ∈ S ∧ 2^u≤(2^u-X)*2^j ∧ (2^u-X)*2^j≤3*2^u ∧ 5*2^u≤8*X := by
    obtain ⟨j,pj,oj,mem,lo,hi⟩ := zero_terminal pr h bal
    have j3 : 3≤j := by have two := pj.two_le; obtain ⟨i,ei⟩ := oj; omega
    have pow : 8≤2^j := Nat.pow_le_pow_right (by decide : 0<2) j3
    have mul := Nat.mul_le_mul_left (2^u-X) pow
    exact ⟨j,oj,mem,lo,hi,by omega⟩
  rcases ranges with ⟨l,h⟩|⟨l,h⟩
  · have mu : m<u := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (l.trans_le leu)
    have big := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u by omega)
    rw [pow_succ] at big
    change M*2≤2^u at big
    obtain ⟨_,_,_,_,_,viol⟩ := constraint (by omega)
    omega
  · have xm : X<M := by
      by_contra! rev
      have v := Nat.mul_le_mul_left (4*B) rev
      omega
    let D:=M-X
    have de : D+X=M := Nat.sub_add_cancel xm.le
    have v1 : B*D<M := by nlinarith only [l,congrArg (fun z : ℕ => B*z) de]
    have v2 : 3*M<4*B*D := by nlinarith only [h,congrArg (fun z : ℕ => 4*B*z) de]
    have small := Nat.mul_le_mul_right D b8
    have mu : m≤u := by
      by_contra! rev
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show u+1 ≤ m by omega)
      rw [pow_succ] at big
      change 2^u*2≤M at big
      nlinarith only [small,v1,de,leu,big]
    have mm : M≤2^u := Nat.pow_le_pow_right (by decide : 0<2) mu
    obtain ⟨j,oj,mem,lo,hi,gain⟩ := constraint (xm.trans_le mm)
    have um : u=m := by
      by_contra! ne
      have big := Nat.pow_le_pow_right (by decide : 0<2) (show m+1≤u by omega)
      rw [pow_succ] at big
      change M*2≤2^u at big
      omega
    subst u
    change M≤D*2^j at lo
    change D*2^j≤3*M at hi
    have kj : k<j := by
      by_contra! rev
      have x := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) rev)
      change D*2^j≤D*B at x
      nlinarith only [v1,x,lo]
    have ju : j<k+2 := by
      by_contra! rev
      have upper := Nat.mul_le_mul_left D (Nat.pow_le_pow_right (by decide : 0<2) rev)
      rw [pow_add] at upper
      change D*(B*4)≤D*2^j at upper
      nlinarith only [upper,hi,v2]
    rwa [show k+1=j by omega]

theorem squarefree_terminal {k d u : ℕ} {S : Finset ℕ} (k3 : 3≤k)
    (od : Odd d) (sq : Squarefree d) (pr : ∀q∈S,q.Prime ∧ 3<q)
    (balance : ((cyclotomic d ℤ).eval (-(2:ℤ)^k)).natAbs*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) :
    2^(k+1)-1 ∈ S := by
  have b8 : 8≤2^k := Nat.pow_le_pow_right (by decide : 0<2) k3
  apply terminal_window (k:=k) (m:=k*d.totient) k3 _ pr balance
  simpa only [pow_mul,Nat.cast_pow,Nat.cast_ofNat] using squarefree_range b8 od sq

end CyclotomicLayers
end CyclotomicCosts

namespace CyclotomicCosts
namespace SourcePartition
open Finset

theorem split_sources {X Y M : ℕ} (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (bal : X*Y*(∏ p ∈ T,(p+1)) = M*(∏ p ∈ T,p)) :
    ∃ A ⊆ T, ∃ C ⊆ T, Disjoint A C ∧ ∃ j k : ℕ, j*k=M ∧
      X*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ Y*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
  classical
  induction T using Finset.strongInductionOn generalizing X Y with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,Subset.rfl,∅,Subset.rfl,by simp,X,Y,by simpa using bal,by simp,by simp⟩
    let q := T.max' hn
    let D := T.erase q
    have hq : q ∈ T := T.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ T := Finset.erase_ssubset hq
    have unspent : ¬q ∣ ∏ p ∈ T,(p+1) := by
      intro hit
      obtain ⟨p,hp,dv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := T.le_max' p hp
      have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pq (by have := (pr q hq).2; omega)
        (pr p hp).1 (by have := (pr p hp).2; omega) dv
      have := pq.two_le
      omega
    have qright : q ∣ M*(∏ p ∈ T,p) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have parent : q ∣ X*Y := (pq.dvd_mul.mp (bal.symm ▸ qright)).resolve_right unspent
    have peel (c b : ℕ) (equation : (q*c)*b*(∏ p ∈ T,(p+1))=M*(∏ p ∈ T,p)) :
        ∃ A ⊆ T, ∃ C ⊆ T, Disjoint A C ∧ ∃ j k : ℕ, j*k=M ∧
          (q*c)*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ b*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
      have next : (c*(q+1))*b*(∏ p ∈ D,(p+1))=M*(∏ p ∈ D,p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc _ = (q*c)*b*(∏ p ∈ T,(p+1)) := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p+1) hq]; dsimp [D]; ring
             _ = _ := equation
             _ = _ := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p) hq]; dsimp [D]; ring
      obtain ⟨A,aD,C,cD,dj,j,k,cost,left,right⟩ := ih D small (fun p hp => pr p (small.le hp)) next
      have fresh : q ∉ A := by intro hit; exact (Finset.notMem_erase q T) (aD hit)
      refine ⟨insert q A,Finset.insert_subset_iff.mpr ⟨hq,aD.trans small.le⟩,C,cD.trans small.le,Finset.disjoint_insert_left.mpr ⟨fun h => (Finset.notMem_erase q T) (cD h),dj⟩,j,k,cost,?_,right⟩
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
      linear_combination q*left
    rcases pq.dvd_mul.mp parent with ⟨c,eq⟩ | ⟨c,eq⟩
    · subst X
      exact peel c Y bal
    · subst Y
      obtain ⟨C,cT,A,aT,dj,k,j,cost,right,left⟩ := peel c X (by simpa only [Nat.mul_comm X (q*c)] using bal)
      exact ⟨A,aT,C,cT,dj.symm,j,k,by simpa only [Nat.mul_comm] using cost,left,right⟩


end SourcePartition

/- Ternary cost of successive cyclotomic factors of the odd child of a Fermat prime. -/

namespace TernaryCost
open Finset

theorem split_powers {x y a b : ℕ} (xy : x*y=2^a*3^b) :
    ∃ i j k l : ℕ, x=2^i*3^j ∧ y=2^k*3^l ∧ j+l=b := by
  have dx : x∣2^a*3^b := xy ▸ dvd_mul_right _ _
  obtain ⟨m,n,hm,hn,hx⟩ := exists_dvd_and_dvd_of_dvd_mul dx
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hn
  have product : (2^i*3^j)*(2^(a-i)*3^(b-j))=2^a*3^b := by
    calc _ = (2^i*2^(a-i))*(3^j*3^(b-j)) := by ac_rfl
         _ = _ := by rw [←pow_add,←pow_add,show i+(a-i)=a by omega,show j+(b-j)=b by omega]
  refine ⟨i,j,a-i,b-j,hx,?_,by omega⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0<2^i*3^j by positivity)
  rw [←hx] at product ⊢
  exact xy.trans product.symm


end TernaryCost
end CyclotomicCosts

namespace CyclotomicCosts
open Finset Polynomial

/-- Count selected sources. A root that can be completed without a factor of
three must use a member of the specified finite set of terminal primes. Each
terminal belongs to at most one of the resulting disjoint supports. -/
theorem marked_list (xs : List ℕ) (L : Finset ℕ) {S : Finset ℕ} {a b : ℕ}
    (pr : ∀q∈S,q.Prime ∧ 3<q)
    (test : ∀ X∈xs, ∀ T⊆S, ∀ u : ℕ,
      X*(∏q∈T,(q+1))=2^u*(∏q∈T,q) → ∃ q∈T,q∈L)
    (eq : xs.prod*(∏q∈S,(q+1))=(2^a*3^b)*(∏q∈S,q)) :
    xs.length≤b+(S∩L).card := by
  classical
  induction xs generalizing S a b with
  | nil => simp
  | cons X ys ih =>
    rw [List.prod_cons] at eq
    obtain ⟨A,asub,C,csub,dj,x,y,xy,ha,hc⟩ := SourcePartition.split_sources S pr eq
    obtain ⟨u,v,w,z,hx,hy,cost⟩ := TernaryCost.split_powers xy
    rw [hx] at ha
    rw [hy] at hc
    have rem := ih (fun q h => pr q (csub h)) (fun Y h T hT => test Y (by simp [h]) T (hT.trans csub)) hc
    have sub : C∩L ⊆ S∩L := fun q h => Finset.mem_inter.mpr ⟨csub (Finset.mem_inter.mp h).1,(Finset.mem_inter.mp h).2⟩
    have weak := Finset.card_le_card sub
    simp only [List.length_cons]
    by_cases zero : v=0
    · rw [zero,pow_zero,mul_one] at ha
      obtain ⟨q,hq,ql⟩ := test X (by simp) A asub u ha
      have absent : q∉C := fun h => Finset.disjoint_left.mp dj hq h
      have strict : C∩L ⊂ S∩L := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun he => absent
        (Finset.mem_inter.mp (he ▸ Finset.mem_inter.mpr ⟨asub hq,ql⟩ : q∈C∩L)).1⟩
      have := Finset.card_lt_card strict
      omega
    · omega

/-- Counting also applies to any selected subproduct of a larger source. -/
theorem selected_sources (I : Finset ℕ) (f : ℕ → ℕ) (L : Finset ℕ)
    {D a b : ℕ} {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ 3<q)
    (part : (∏d∈I,f d)∣D)
    (test : ∀d∈I, ∀T⊆S, ∀u : ℕ, (f d)*(∏q∈T,(q+1))=2^u*(∏q∈T,q) → ∃q∈T,q∈L)
    (bal : D*(∏q∈S,(q+1))=2^a*3^b*(∏q∈S,q)) :
    I.card≤b+(S∩L).card := by
  obtain ⟨Z,rfl⟩ := part
  obtain ⟨A,asub,C,_,_,x,y,hxy,ha,_⟩ := SourcePartition.split_sources S pr bal
  obtain ⟨u,v,w,z,hx,hy,cost⟩ := TernaryCost.split_powers hxy
  rw [hx] at ha
  let xs := I.toList.map f
  have eq : xs.prod=∏d∈I,f d := I.prod_map_toList f
  have bound := marked_list xs L (fun q h => pr q (asub h)) (by
    intro X inL T sub j h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp inL
    exact test d (Finset.mem_toList.mp hd) T (sub.trans asub) j h) (by simpa only [eq] using ha)
  have len : xs.length=I.card := by simp [xs]
  have sub : A∩L ⊆ S∩L := fun q h => Finset.mem_inter.mpr ⟨asub (Finset.mem_inter.mp h).1,(Finset.mem_inter.mp h).2⟩
  have := Finset.card_le_card sub
  omega

theorem one_prime_layer {p k : ℕ} (prime : p.Prime) (op : Odd p) :
    ((cyclotomic p ℤ).eval (-(2:ℤ)^k)).natAbs*(2^k+1)=2^(k*p)+1 := by
  let : Fact p.Prime := ⟨prime⟩
  have eq := congrArg (Polynomial.eval (-(2:ℤ)^k)) (cyclotomic_prime_mul_X_sub_one ℤ p)
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,op.neg_pow,←pow_mul] at eq
  have un := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,show -(2:ℤ)^k-1 = -((2:ℤ)^k+1) by ring,
    show -(2:ℤ)^(k*p)-1 = -((2:ℤ)^(k*p)+1) by ring,Int.natAbs_neg,Int.natAbs_neg] at un
  exact_mod_cast un

theorem chain_product {p k : ℕ} (pp : p.Prime) (op : Odd p) (e : ℕ) :
    (∏ j∈range e,((cyclotomic p ℤ).eval (-(2:ℤ)^(k*p^j))).natAbs)*(2^k+1)=2^(k*p^e)+1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prod_range_succ,mul_right_comm,mul_comm _ ((cyclotomic p ℤ).eval _).natAbs,ih,pow_succ]
    simpa only [Nat.mul_assoc] using one_prime_layer (k:=k*p^e) pp op

theorem odd_source_dvd {k d m : ℕ} (om : Odd m) (dv : d∣m) : 2^(k*d)+1∣2^(k*m)+1 := by
  obtain ⟨v,rfl⟩ := dv
  have ov := (Nat.odd_mul.mp om).2
  rw [←mul_assoc,pow_mul (2:ℕ) (k*d) v]
  simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow (2^(k*d)) 1

theorem charged_powers {k p m e a b : ℕ} {S : Finset ℕ} (high : 3≤k)
    (pp : p.Prime) (om : Odd m) (dv : p^e∣m) (pr : ∀q∈S,q.Prime ∧ 3<q)
    {D : ℕ} (binary : 2^(k*m)+1∣D)
    (bal : D*(∏q∈S,(q+1))=2^a*3^b*(∏q∈S,q)) :
    ∀ I ⊆ range e, (∀ j∈I, ¬(k*p^j+1).Prime) → I.card≤b := by
  intro I sub composite
  by_cases e0 : e=0
  · subst e; simp at sub; simp [sub]
  have pdiv := dvd_trans (dvd_pow_self p e0) dv
  have op := om.of_dvd_nat pdiv
  let f (j : ℕ) := ((cyclotomic p ℤ).eval (-(2:ℤ)^(k*p^j))).natAbs
  have full : (∏j∈range e,f j)∣2^(k*p^e)+1 := ⟨2^k+1,(chain_product (k:=k) pp op e).symm⟩
  have div : (∏j∈I,f j)∣D := (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans
    (full.trans ((odd_source_dvd om dv).trans binary))
  have out := selected_sources I f ∅ pr div (by
    intro j hj T subT u h
    have high' : 3≤k*p^j := high.trans (Nat.le_mul_of_pos_right k (pow_pos pp.pos j))
    have mem := CyclotomicLayers.squarefree_terminal high' op pp.squarefree
      (fun q h => pr q (subT h)) h
    have pM := (pr _ (subT mem)).1
    exact (composite j hj (Nat.Prime.of_mersenne (by simpa only [mersenne] using pM))).elim) bal
  simpa using out
end CyclotomicCosts

namespace CyclotomicCosts
open Finset Polynomial UniqueFactorizationMonoid

theorem odd_blocks {s k : ℕ} (os : Odd s) :
    (∏d∈s.divisors,((cyclotomic d ℤ).eval (-(2:ℤ)^k)).natAbs)=2^(k*s)+1 := by
  have eq := congrArg (Polynomial.eval (-(2:ℤ)^k)) (prod_cyclotomic_eq_X_pow_sub_one os.pos ℤ)
  simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,os.neg_pow,←pow_mul] at eq
  have ab := congrArg Int.natAbs eq
  change Int.natAbsHom (∏d∈s.divisors,_) = _ at ab
  rw [map_prod,show -(2:ℤ)^(k*s)-1 = -((2:ℤ)^(k*s)+1) by ring,Int.natAbs_neg] at ab
  exact_mod_cast ab

/-- The squarefree divisors all have the same possible free Mersenne
terminal. At most one of their disjoint components can contain it. -/
theorem rank_count {k m a b D : ℕ} {S : Finset ℕ} (high : 3≤k)
    (om : Odd m) (pr : ∀q∈S,q.Prime ∧ 3<q) (binary : 2^(k*m)+1∣D)
    (bal : D*(∏q∈S,(q+1))=2^a*3^b*(∏q∈S,q)) :
    2^m.primeFactors.card≤b+1 := by
  classical
  let s : ℕ := radical m
  have sd : s∣m := radical_dvd_self
  have os := om.of_dvd_nat sd
  have sq : Squarefree s := squarefree_radical
  let f (d : ℕ) := ((cyclotomic d ℤ).eval (-(2:ℤ)^k)).natAbs
  let z := 2^(k+1)-1
  have div : (∏d∈s.divisors,f d)∣D := by
    rw [show (∏d∈s.divisors,f d)=2^(k*s)+1 from odd_blocks os]
    exact (odd_source_dvd om sd).trans binary
  have count := selected_sources s.divisors f {z} pr div (by
    intro d hd T sub u h
    have ds := Nat.dvd_of_mem_divisors hd
    have found := CyclotomicLayers.squarefree_terminal high (os.of_dvd_nat ds) (sq.squarefree_of_dvd ds)
      (fun q qmem => pr q (sub qmem)) h
    exact ⟨z,found,Finset.mem_singleton_self z⟩) bal
  have ones : (S∩{z}).card≤1 := by simpa using (Finset.card_le_card (Finset.inter_subset_right (s₁:=S) (s₂:={z})))
  have sc : s.divisors.card=2^m.primeFactors.card := by
    rw [Nat.card_divisors os.pos.ne']
    calc
      _ = ∏p∈s.primeFactors,(2:ℕ) := Finset.prod_congr rfl fun p hp => by
        rw [Nat.factorization_eq_one_of_squarefree sq (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
      _ = 2^m.primeFactors.card := by simp [s,Nat.primeFactors_radical]
  omega

end CyclotomicCosts

namespace CyclotomicCosts
open Finset
/-- If r lies between 2^v and three quarters of 2^(v+1), an ordinary
prime forest with dyadic terminal must contain seven. -/
theorem quarter_window {v r u : ℕ} {S : Finset ℕ} (lower : 2^v<r)
    (upper : 4*r<3*2^(v+1)) (pr : ∀q∈S,q.Prime ∧ 3<q) (seven : 7∉S)
    (bal : r*(∏q∈S,(q+1))=2^u*(∏q∈S,q)) : False := by
  have denom : 0<∏q∈S,q := Finset.prod_pos (fun q h => (pr q h).1.pos)
  have step : (∏q∈S,q)≤∏q∈S,(q+1) := Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have high : r≤2^u := Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left r step).trans bal.le) denom
  have size : v+1≤u := by
    by_contra! low
    have := Nat.pow_le_pow_right (by decide : 0<2) (show u≤v by omega)
    omega
  have relative := upper.trans_le (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide : 0<2) size))
  obtain ⟨k,pk,odd,leaf,_,rise⟩ := CyclotomicLayers.zero_terminal pr (by omega : r<2^u) bal
  have large : 4≤k := by
    by_contra! small
    have lb := pk.two_le
    have eq : k=3 := by obtain ⟨w,hw⟩ := odd; omega
    rw [eq,show (2:ℕ)^3-1=7 by decide] at leaf
    exact seven leaf
  have amplify := Nat.mul_le_mul_left (2^u-r)
    (show 16≤2^k from Nat.pow_le_pow_right (by decide : 0<2) large)
  omega


/-- The 41→7 branch of the fixed source consumes one ternary unit. The
rest of this fixed source cannot close with only a power of two. -/
theorem fixed_two {B u b : ℕ} {S : Finset ℕ} (pr : ∀q∈S,q.Prime ∧ 3<q)
    (dv41 : 41∣B) (factor : 82*(B/82)=B) (low : 2^1209<32*(B/82))
    (upper : 4*(32*(B/82))<3*2^(1209+1))
    (eq : B*(∏q∈S,(q+1))=2^u*3^b*(∏q∈S,q)) : 2≤b := by
  have occurs {q : ℕ} (pq : q.Prime) (big : 3<q) (hit : q∣B*(∏r∈S,(r+1))) : q∈S := by
    rw [eq] at hit
    have diff (p : ℕ) (pp : p.Prime) (e : ℕ) (ne : q≠p) : ¬q∣p^e :=
      fun h => ne ((Nat.prime_dvd_prime_iff_eq pq pp).mp (pq.dvd_of_dvd_pow h))
    have no : ¬q∣2^u*3^b := fun h => (pq.dvd_mul.mp h).elim
      (diff 2 Nat.prime_two u (by omega)) (diff 3 Nat.prime_three b (by omega))
    obtain ⟨r,hr,qr⟩ := pq.prime.exists_mem_finset_dvd ((pq.dvd_mul.mp hit).resolve_left no)
    exact (Nat.prime_dvd_prime_iff_eq pq (pr r hr).1).mp qr ▸ hr
  have f41 := occurs (q:=41) (by norm_num) (by decide) (dvd_mul_of_dvd_left dv41 _)
  have succ41 := Finset.dvd_prod_of_mem (fun r : ℕ => r+1) f41
  have seven := occurs (q:=7) (by norm_num) (by decide) (dvd_mul_of_dvd_right
    ((show 7∣41+1 by decide).trans succ41) _)
  have positive : 0<b := by
    by_contra! bad
    have hit := dvd_mul_of_dvd_right ((show 3∣41+1 by decide).trans succ41) B
    rw [eq,show b=0 by omega,pow_zero,mul_one] at hit
    have non : ¬3∣2^u := fun d => (by norm_num : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow d)
    obtain ⟨r,hr,dv⟩ := Nat.prime_three.prime.exists_mem_finset_dvd ((Nat.prime_three.dvd_mul.mp hit).resolve_left non)
    have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr r hr).1).mp dv
    have big := (pr r hr).2
    omega
  by_contra! small
  let T := (S.erase 41).erase 7
  have h7 : 7∈S.erase 41 := mem_erase.mpr ⟨by decide,seven⟩
  rw [show b=1 by omega,pow_one,←Finset.mul_prod_erase S (fun q : ℕ => q+1) f41,
    ←Finset.mul_prod_erase _ (fun q : ℕ => q+1) h7,←Finset.mul_prod_erase S (fun q : ℕ => q) f41,
    ←Finset.mul_prod_erase _ (fun q : ℕ => q) h7] at eq
  change B*(42*(8*(∏q∈T,(q+1))))=2^u*3*(41*(7*(∏q∈T,q))) at eq
  have pure : (32*(B/82))*(∏q∈T,(q+1))=2^u*(∏q∈T,q) := by
    apply Nat.eq_of_mul_eq_mul_left (n:=3*41*7) (by decide)
    calc _ = (82*(B/82))*(42*(8*(∏q∈T,(q+1)))) := by ring
         _ = B*(42*(8*(∏q∈T,(q+1)))) := by rw [factor]
         _ = 2^u*3*(41*(7*(∏q∈T,q))) := eq
         _ = _ := by ring
  exact quarter_window low upper (fun q h => pr q (mem_of_mem_erase (mem_of_mem_erase h))) (Finset.notMem_erase _ _) pure

theorem binary_balance {a : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (full : (2^a+1)*(1+3^764)*(∏p∈P,(p+1))=2^(a+1)*3^764*(∏p∈P,p)) :
    ∃ S ⊆ P, ∃ u b : ℕ, b≤762 ∧ (2^a+1)*(∏p∈S,(p+1))=2^u*3^b*(∏p∈S,p) := by
  obtain ⟨S,ss,T,ts,_,x,y,xy,left,right⟩ := SourcePartition.split_sources P pr full
  obtain ⟨u,b,v,c,hx,hy,cost⟩ := TernaryCost.split_powers xy
  rw [hx] at left
  rw [hy] at right
  have fixed := fixed_two (B:=1+3^764) (fun q h => pr q (ts h))
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1.forty_one_dvd
    (by decide +kernel) (by decide +kernel) (by decide +kernel) right
  exact ⟨S,ss,u,b,by omega,left⟩

theorem profile {t m : ℕ} {P : Finset ℕ} (ht : 14≤t) (om : Odd m) (pr : ∀p∈P,p.Prime ∧ 3<p)
    (full : (2^(2^t*m)+1)*(1+3^764)*(∏p∈P,(p+1))=2^(2^t*m+1)*3^764*(∏p∈P,p)) :
    m.primeFactors.card≤9 ∧ (∀ p∈m.primeFactors,∀ I⊆Finset.range (m.factorization p),
      (∀ j∈I,¬(2^t*p^j+1).Prime) → I.card≤762) := by
  obtain ⟨S,ss,u,b,bl,eq⟩ := binary_balance pr full
  have pS := fun q h => pr q (ss h)
  have big : 3≤2^t := (show 3≤2^2 by decide).trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  have rank := rank_count big om pS (dvd_refl _) eq
  constructor
  · by_contra! no
    have high := Nat.pow_le_pow_right (by decide : 0<2) no
    change 1024≤2^m.primeFactors.card at high
    omega
  · intro p hp I sub bad
    have pp := Nat.prime_of_mem_primeFactors hp
    exact (charged_powers big pp om (Nat.ordProj_dvd _ _) pS (dvd_refl _) eq I sub bad).trans bl

end CyclotomicCosts

namespace ExponentProgressions

/-- A prime divisor of one terminal exponent recurs in an arithmetic progression of
strictly larger terminal exponents. -/
theorem periodic_composite {A p r h : ℕ} (hA : 0<A) (pp : p.Prime) (rp : r.Prime)
    (ne : p≠r) (seed : r∣A*p^h+1) (v : ℕ) :
    ¬(A*p^(h+(r-1)*(v+1))+1).Prime := by
  have fer := Nat.ModEq.pow_card_sub_one_eq_one rp ((Nat.coprime_primes pp rp).mpr ne)
  have power : p^((r-1)*(v+1)) ≡ 1 [MOD r] := by
    simpa only [pow_mul,one_pow] using fer.pow (v+1)
  have modl : A*p^(h+(r-1)*(v+1))+1 ≡ A*p^h+1 [MOD r] := by
    simpa only [pow_add,Nat.mul_assoc,Nat.mul_one] using
      ((power.mul_left (A*p^h)).add_right 1)
  have dvd := (modl.dvd_iff (dvd_refl r)).mpr seed
  have rlo : 0<r-1 := by have := rp.two_le; omega
  have bump : h < h+(r-1)*(v+1) := by
    exact Nat.lt_add_of_pos_right (Nat.mul_pos rlo (by omega))
  have lt : r < A*p^(h+(r-1)*(v+1))+1 := lt_of_le_of_lt
    (Nat.le_of_dvd (by positivity) seed)
    (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pp.one_lt bump) hA) 1)
  intro prime
  have eq := (Nat.prime_dvd_prime_iff_eq rp prime).mp dvd
  omega

/-- Counting a progression in a prime-power tower gives an explicit cap. -/
theorem progression_cap {A p r h e b : ℕ} (hA : 0<A) (pp : p.Prime)
    (rp : r.Prime) (ne : p≠r) (seed : r∣A*p^h+1)
    (charge : ∀ I⊆Finset.range e, (∀ j∈I, ¬(A*p^j+1).Prime) → I.card≤b) :
    e ≤ h+(r-1)*(b+1) := by
  by_contra! contrary
  let f (i : ℕ) := h+(r-1)*(i+1)
  have rpos : 0<r-1 := by have := rp.two_le; omega
  have strict : StrictMono f := by
    intro i l hil
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (by omega : i+1<l+1) rpos) h
  have sub : (Finset.range (b+1)).image f ⊆ Finset.range e := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have ib : i≤b := by have := Finset.mem_range.mp hi; omega
    exact Finset.mem_range.mpr (lt_of_le_of_lt (strict.monotone ib) contrary)
  have cap := charge _ sub (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact periodic_composite hA pp rp ne seed i)
  rw [Finset.card_image_of_injective _ strict.injective,Finset.card_range] at cap
  omega

/-- Uniform in the prime p. If p itself divides the first sample A+1,
switch to a prime divisor of the sample Ap+1. -/
theorem multiplicity_cap {A p e b : ℕ} (hA : 0<A) (pp : p.Prime)
    (charge : ∀ I⊆Finset.range e, (∀ j∈I, ¬(A*p^j+1).Prime) → I.card≤b) :
    e ≤ 1+A*(A+1)*(b+1) := by
  obtain ⟨r,rp,dvd⟩ := Nat.exists_prime_and_dvd (show A+1≠1 by omega)
  have rb := Nat.le_of_dvd (by omega : 0<A+1) dvd
  by_cases ne : p≠r
  · have bound := progression_cap (h:=0) hA pp rp ne (by simpa using dvd) charge
    have step : r-1 ≤ A*(A+1) := by
      have mul := Nat.le_mul_of_pos_left (A+1) hA
      omega
    have z:=Nat.mul_le_mul_right (b+1) step
    omega
  · have eq : p=r := by omega
    have plim : p≤A+1 := by omega
    obtain ⟨s,sp,sdv⟩ := Nat.exists_prime_and_dvd (show A*p+1≠1 by
      have := Nat.mul_pos hA pp.pos
      omega)
    have ns : p≠s := by
      rintro rfl
      exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_left p A)).2 sdv)
    have sl := Nat.le_of_dvd (by positivity : 0<A*p+1) sdv
    have step : s-1 ≤ A*(A+1) := by
      have := Nat.mul_le_mul_left A plim
      omega
    have bound := progression_cap (h:=1) hA pp sp ns (by simpa using sdv) charge
    exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right (b+1) step) 1)

/-- The value of the odd part is bounded once its possible primes are bounded.
Primes occurring to the first power and the empty support are covered as well. -/
theorem oddpart_cap {A m P b : ℕ} (hA : 0<A) (hm : m≠0)
    (prime_cap : ∀ p∈m.primeFactors, p≤P)
    (charge : ∀ p∈m.primeFactors, ∀ I⊆Finset.range (m.factorization p),
      (∀ j∈I, ¬(A*p^j+1).Prime) → I.card≤b) :
    m ≤ (max 1 P)^((1+A*(A+1)*(b+1))*(P+1)) := by
  let M := max 1 P
  let E := 1+A*(A+1)*(b+1)
  have pos : 0<M := by dsimp [M]; omega
  have size : m.primeFactors.card ≤ P+1 := by
    rw [← Finset.card_range (P+1)]
    exact Finset.card_le_card (fun p hp => Finset.mem_range.mpr (by have := prime_cap p hp; omega))
  calc
    m = ∏ p∈m.primeFactors,p^m.factorization p := Nat.prod_primeFactors_pow_factorization hm
    _ ≤ ∏ _∈m.primeFactors,M^E := by
      apply Finset.prod_le_prod'
      intro p hp
      exact (Nat.pow_le_pow_left ((prime_cap p hp).trans (le_max_right _ _)) _).trans
        (Nat.pow_le_pow_right pos (multiplicity_cap hA (Nat.prime_of_mem_primeFactors hp) (charge p hp)))
    _ = M^(E*m.primeFactors.card) := by rw [Finset.prod_const,←pow_mul]
    _ ≤ M^(E*(P+1)) := Nat.pow_le_pow_right pos (Nat.mul_le_mul_left E size)

end ExponentProgressions

namespace ExponentProgressions

theorem residue_cap {A p r e b : ℕ} (hA:0<A) (pp:p.Prime) (rp:r.Prime)
    (rem:A%r≠0) (H : Finset ℕ) (pos : ∀z∈H,0<z) (hH : p%r∈H)
    (covers : ∀a∈Finset.Ico 1 r, ∀z∈H, ∃h∈Finset.range (r-1), (a*z^h+1)%r=0)
    (charge : ∀ I⊆Finset.range e, (∀ j∈I, ¬(A*p^j+1).Prime) → I.card≤b) :
    e<(r-1)*(b+2) := by
  have ar : A%r<r := Nat.mod_lt _ rp.pos
  obtain ⟨h,hh,seed⟩ := covers (A%r) (Finset.mem_Ico.mpr ⟨by omega,ar⟩) (p%r) hH
  have ne : p≠r := by
    rintro rfl
    have := pos _ hH
    simp at this
  have eqr := (((Nat.mod_modEq A r).mul ((Nat.mod_modEq p r).pow h)).add_right 1)
  have dvd : r∣A*p^h+1 := (eqr.dvd_iff (dvd_refl _)).mp (Nat.dvd_of_mod_eq_zero seed)
  have cap := progression_cap hA pp rp ne dvd charge
  have hsmall := Finset.mem_range.mp hh
  calc
    e ≤ h+(r-1)*(b+1) := cap
    _ < (r-1)+(r-1)*(b+1) := Nat.add_lt_add_right hsmall _
    _ = (r-1)*(b+2) := by ring

theorem absolute_tests {t p e b : ℕ} (pp:p.Prime)
    (charge : ∀ I⊆Finset.range e, (∀ j∈I, ¬(2^t*p^j+1).Prime) → I.card≤b) :
    (p%3=2 → e<2*(b+2)) ∧
    (p%5∈({2,3}:Finset ℕ) → e<4*(b+2)) ∧
    (p%7∈({3,5}:Finset ℕ) → e<6*(b+2)) := by
  have nrem (r : ℕ) (rp:r.Prime) (r2:r≠2) : 2^t%r≠0 := by
    intro zero
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
      (rp.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero zero)))
  refine ⟨?_,?_,?_⟩
  · intro z
    exact residue_cap (r:=3) (by positivity) pp (by decide) (nrem 3 (by decide) (by decide))
      {2} (by decide) (by simpa using z) (by decide) charge
  · intro z
    exact residue_cap (r:=5) (by positivity) pp (by decide) (nrem 5 (by decide) (by decide))
      {2,3} (by decide) z (by decide) charge
  · intro z
    exact residue_cap (r:=7) (by positivity) pp (by decide) (nrem 7 (by decide) (by decide))
      {3,5} (by decide) z (by decide) charge

end ExponentProgressions

namespace ExponentProgressions

/-- Reducing the initial exponent modulo a prime period does not change divisibility. -/
theorem reduce_sample {A p s w : ℕ} (pp:p.Prime) (sp:s.Prime) (ne:p≠s)
    (dv:s∣A*p^w+1) : s∣A*p^(w%(s-1))+1 := by
  have fer := Nat.ModEq.pow_card_sub_one_eq_one sp ((Nat.coprime_primes pp sp).mpr ne)
  have f : p^((s-1)*(w/(s-1))) ≡ 1 [MOD s] := by
    simpa only [pow_mul,one_pow] using fer.pow (w/(s-1))
  have pmod : p^w ≡ p^(w%(s-1)) [MOD s] := by
    calc
      p^w = p^((s-1)*(w/(s-1))+w%(s-1)) := by rw [Nat.div_add_mod]
      _ ≡ p^(w%(s-1)) [MOD s] := by
        simpa only [pow_add,one_mul] using f.mul_right (p^(w%(s-1)))
  exact (((pmod.mul_left A).add_right 1).dvd_iff (dvd_refl _)).mp dv

/-- If the scalar is B raised to an odd power, the multiplicity bound depends on B alone.
In particular the odd part of the two-adic valuation index need not be bounded. -/
theorem odd_power_cap {B w p e b : ℕ} (pos:0<B) (ow:Odd w) (pp:p.Prime)
    (charge : ∀ I⊆Finset.range e, (∀ j∈I, ¬(B^w*p^j+1).Prime) → I.card≤b) :
    e≤B*(B+1)*(b+2) := by
  obtain ⟨r,rp,dvd⟩ := Nat.exists_prime_and_dvd (show B+1≠1 by omega)
  have rb := Nat.le_of_dvd (by omega : 0<B+1) dvd
  by_cases ne : p≠r
  · have sample : r∣B^w+1 := dvd.trans (by simpa only [one_pow] using ow.nat_add_dvd_pow_add_pow B 1)
    have limit := progression_cap (A:=B^w) (h:=0) (pow_pos pos _) pp rp ne
      (by simpa using sample) charge
    have step : r-1≤B*(B+1) := by
      have := Nat.le_mul_of_pos_left (B+1) pos
      omega
    rw [Nat.zero_add] at limit
    exact limit.trans (Nat.mul_le_mul step (by omega : b+1≤b+2))
  · have eq : p=r := by omega
    have plim : p≤B+1 := by omega
    obtain ⟨s,sp,sdv⟩ := Nat.exists_prime_and_dvd (show B*p+1≠1 by
      have := Nat.mul_pos pos pp.pos
      omega)
    have ns : p≠s := by
      rintro rfl
      exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_left p B)).2 sdv)
    have base : s∣B^w*p^w+1 := sdv.trans (by
      simpa only [mul_pow,one_pow] using ow.nat_add_dvd_pow_add_pow (B*p) 1)
    have limit := progression_cap (pow_pos pos _) pp sp ns (reduce_sample pp sp ns base) charge
    have hpos : 0<s-1 := by have := sp.two_le; omega
    have hrem := Nat.mod_lt w hpos
    have su := Nat.le_of_dvd (by positivity : 0<B*p+1) sdv
    have step : s-1≤B*(B+1) := by have := Nat.mul_le_mul_left B plim; omega
    calc
      e ≤ w%(s-1)+(s-1)*(b+1) := limit
      _ ≤ (s-1)+(s-1)*(b+1) := Nat.add_le_add_right hrem.le _
      _ = (s-1)*(b+2) := by ring
      _ ≤ B*(B+1)*(b+2) := Nat.mul_le_mul_right _ step

theorem cap_for_valuation_phase {u w p e b : ℕ} (ow:Odd w) (pp:p.Prime)
    (charge : ∀ I⊆Finset.range e, (∀ j∈I, ¬(2^(2^u*w)*p^j+1).Prime) → I.card≤b) :
    e≤2^(2^u)*(2^(2^u)+1)*(b+2) := by
  apply odd_power_cap (B:=2^(2^u)) (w:=w) (p:=p) (by positivity) ow pp
  simpa only [pow_mul] using charge

end ExponentProgressions

namespace CyclotomicCosts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_eq_sum_proper_add sum_udiv_eq_prod)

/-- An exact balance with the given simple primes reconstructs an integer
satisfying every hypothesis of the original boundedness problem. -/
theorem recover {a : ℕ} (pos : 0<a) {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ 3<p)
    (five : 5∈P) (seven : 17∈P) (eleven : 11∉P)
    (bal : (2^a+1)*(1+3^764)*(∏p∈P,(p+1))=2^(a+1)*3^764*(∏p∈P,p)) :
    ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
      (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) ∧ n.factorization 3=764 ∧
      5∣n ∧ ¬11∣n ∧ 17∣n ∧ padicValNat 2 n=a := by
  classical
  let n := 2^a*3^764*(∏ p∈P,p)
  have two : 2∉P := fun h => by have := (pr 2 h).2; omega
  have three : 3∉P := fun h => by have := (pr 3 h).2; omega
  have prodPos := Finset.prod_pos (fun p h => (pr p h).1.pos)
  have nn : n≠0 := by dsimp [n]; positivity
  have factors (p : ℕ) : n.factorization p =
      (if p=2 then a else 0)+(if p=3 then 764 else 0)+(if p∈P then 1 else 0) := by
    simp only [n,Nat.factorization_mul (show 2^a*3^764≠0 by positivity) prodPos.ne',
      Nat.factorization_mul (show 2^a≠0 by positivity) (show 3^764≠0 by positivity),
      Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,Nat.prime_two.factorization,
      Nat.prime_three.factorization,Finsupp.single_apply,nsmul_eq_mul]
    rw [Nat.factorization_prod_apply (fun q h => (pr q h).1.ne_zero)]
    have summ : (∑q∈P,q.factorization p)=if p∈P then 1 else 0 := by
      calc
        _ = ∑q∈P,if q=p then (1:ℕ) else 0 := Finset.sum_congr rfl (fun q h => by
          rw [(pr q h).1.factorization,Finsupp.single_apply])
        _ = _ := by simp
    rw [summ]

    by_cases h2 : p=2 <;> by_cases h3 : p=3 <;> simp only [eq_comm (a:=2) (b:=p),eq_comm (a:=3) (b:=p),h2,h3,ite_true,ite_false,mul_zero,mul_one] <;> rfl
  have pf : n.primeFactors=insert 2 (insert 3 P) := by
    rw [show n=2^a*3^764*(∏p∈P,p) by rfl,Nat.primeFactors_mul (show 2^a*3^764≠0 by positivity) prodPos.ne',
      Nat.primeFactors_mul (show 2^a≠0 by positivity) (show 3^764≠0 by positivity),
      Nat.primeFactors_prime_pow pos.ne' Nat.prime_two,Nat.primeFactors_prime_pow (by decide : (764:ℕ)≠0) Nat.prime_three,
      Nat.primeFactors_prod (fun p h => (pr p h).1)]
    simp
  have at2 : n.factorization 2=a := by rw [factors,if_pos rfl,if_neg (by decide : (2:ℕ)≠3),if_neg two]; omega
  have at3 : n.factorization 3=764 := by simp [factors,three]
  have simple (p : ℕ) (h : p∈P) : n.factorization p=1 := by
    have hp := (pr p h).2
    simp [factors,h,show p≠2 by omega,show p≠3 by omega]
  have prodEq : (∏p∈n.primeFactors,(1+p^n.factorization p))=2*n := by
    rw [pf,Finset.prod_insert (by simp [two]),Finset.prod_insert three,at2,at3]
    have uniform : (∏p∈P,(1+p^n.factorization p))=∏p∈P,(p+1) :=
      Finset.prod_congr rfl (fun p h => by rw [simple p h,pow_one,Nat.add_comm])
    rw [uniform]
    calc
      _ = (2^a+1)*(1+3^764)*(∏p∈P,(p+1)) := by rw [Nat.add_comm 1 (2^a),Nat.mul_assoc]
      _ = _ := bal
      _ = 2*n := by
        have reorder (x y z : ℕ) : x*2*y*z=2*(x*y*z) := by ring
        rw [pow_succ (2:ℕ) a]; exact reorder _ _ _
  have perfect : Erdos1052.IsUnitaryPerfect n := by
    have total := sum_udiv_eq_sum_proper_add nn
    rw [sum_udiv_eq_prod nn,prodEq] at total
    exact ⟨by omega,Nat.pos_of_ne_zero nn⟩
  have classify (p : ℕ) : p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3 := by
    constructor
    · rintro ⟨pp,hp,dv⟩
      have twole := (pp.pow_dvd_iff_le_factorization nn).mp dv
      by_contra ne
      rw [factors,if_neg hp,if_neg ne] at twole
      split_ifs at twole <;> omega
    · rintro rfl
      exact ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization nn).mpr (by omega)⟩
  have yes (p : ℕ) (hp : p∈P) : p∣n := Nat.dvd_of_factorization_pos (by rw [simple p hp]; decide)
  have no : ¬11∣n := by
    intro h
    have := Nat.mem_primeFactors.mpr ⟨show Nat.Prime 11 by norm_num,h,nn⟩
    simpa [pf,eleven] using this
  exact ⟨n,perfect,classify,at3,yes _ five,no,yes _ seven,(Nat.factorization_def n Nat.prime_two).symm.trans at2⟩

theorem min_level {t m : ℕ} (om : Odd m) (div : 16384∣2^t*m) : 14≤t := by
  have eq : (2^t*m).factorization 2=t := by
    rw [Nat.factorization_mul (by positivity) om.pos.ne',Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨v,h⟩ := om; omega),add_zero]
  have h := (Nat.prime_two.pow_dvd_iff_le_factorization (n:=2^t*m) (mul_ne_zero (pow_ne_zero _ (by decide)) om.pos.ne')).mp
    (show 2^14∣2^t*m by exact div)
  rwa [eq] at h

end CyclotomicCosts

namespace FermatExclusions
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1 hiding H1 H2 main

private theorem residue_square {p : ℕ} (w e x y : ℕ) (he : e<2^w) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ t => t)
      (fun _ rec i z t => rec (i/2) (z*z%p) (if i%2=0 then t else t*z%p)) w e x y : ℕ) : ZMod p)
        = (y:ZMod p)*(x:ZMod p)^e := by
  induction w generalizing e x y with
  | zero =>
    have e0 : e=0 := by simpa using he
    subst e
    simp
  | succ w ih =>
    have hs : e/2<2^w := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa [pow_succ] using he)
    simp only [ih _ _ _ hs, ZMod.natCast_mod, Nat.cast_mul]
    have rep := Nat.mod_add_div e 2
    by_cases even : e%2=0
    · rw [if_pos even,←pow_two,←pow_mul]
      rw [even,zero_add] at rep
      rw [rep]
    · rw [if_neg even,ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul,mul_assoc,←pow_succ']
      congr 2
      omega

private theorem divisor_orders {p F : ℕ} (hp : 2≤p) (hf : 0<F) (size : p≤F^2) (b : ZMod p)
    (whole : b^F=1) (proper : ∀ q, q.Prime → q∣F → IsUnit (b^(F/q)-1)) : p.Prime := by
  by_contra notprime
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  let _ : Fact q.Prime := ⟨hq⟩
  let f := ZMod.castHom (Nat.minFac_dvd p) (ZMod q)
  have hwhole : (f b)^F=1 := by rw [←map_pow,whole,map_one]
  have nz : f b≠0 := by
    intro z
    rw [z,zero_pow hf.ne'] at hwhole
    exact zero_ne_one hwhole
  have ord : orderOf (f b)=F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hf hwhole
    intro r prime div eq
    have unit := (proper r prime div).map f
    rw [map_sub,map_pow,map_one,eq,sub_self] at unit
    exact not_isUnit_zero unit
  have divides : F∣q-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have hq2 := hq.two_le
  have shorter := Nat.le_of_dvd (by omega : 0<q-1) divides
  have small : q^2≤p := Nat.minFac_sq_le_self (by omega) notprime
  have larger := Nat.pow_lt_pow_left (by omega : F<q) (by decide : (2:ℕ)≠0)
  omega

private theorem certify_prime (p g w F : ℕ) (fs : List ℕ)
    (limits : 2≤p ∧ 0<F ∧ p≤F^2 ∧ F<2^w) (fac : fs.prod = F) (pr : ∀ q ∈ fs, q.Prime) :
    let power (e : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ t => t) (fun _ rec i z t => rec (i/2) (z*z%p) (if i%2=0 then t else t*z%p)) w e g 1
    power F = 1 → fs.dedup.all (fun q => decide ((power (F/q)+p-1).Coprime p)) = true → p.Prime := by
  intro power whole parts
  have ev (e : ℕ) (he : e ≤ F) : ((power e : ℕ) : ZMod p) = (g : ZMod p)^e := by
    simpa [power] using residue_square (p:=p) w e g 1 (he.trans_lt limits.2.2.2)
  apply divisor_orders limits.1 limits.2.1 limits.2.2.1 (g : ZMod p) (by rw [←ev _ le_rfl,whole]; simp)
  intro q hq dv
  have d : q ∣ (fs : Multiset ℕ).prod := by simpa only [Multiset.prod_coe,fac] using dv
  obtain ⟨r,hr,dd⟩ := hq.prime.exists_mem_multiset_dvd d
  have hrl : r ∈ fs := hr
  have eq := (Nat.prime_dvd_prime_iff_eq hq (pr r hrl)).mp dd
  subst r
  have cop := of_decide_eq_true (List.all_eq_true.mp parts q (List.mem_dedup.mpr hrl))
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr cop
  have pos : 1 ≤ power (F/q)+p := by have := limits.1; omega
  simpa only [Nat.cast_sub pos,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,add_zero,ev _ (Nat.div_le_self _ _)] using unit

private theorem cert_2 : Nat.Prime 2 := by norm_num

private theorem cert_3 : Nat.Prime 3 := by norm_num

private theorem cert_5 : Nat.Prime 5 := by norm_num

private theorem cert_17 : Nat.Prime 17 := by norm_num

private theorem cert_31 : Nat.Prime 31 := by norm_num

private theorem cert_43 : Nat.Prime 43 := by norm_num

private theorem cert_67 : Nat.Prime 67 := by norm_num

private theorem cert_89 : Nat.Prime 89 := by norm_num

private theorem cert_401 : Nat.Prime 401 := by norm_num

private theorem cert_593 : Nat.Prime 593 := by norm_num

private theorem cert_877 : Nat.Prime 877 := by norm_num

private theorem cert_1571 : Nat.Prime 1571 := by norm_num

private theorem cert_2551 : Nat.Prime 2551 := by norm_num

private theorem cert_2693 : Nat.Prime 2693 := by norm_num

private theorem cert_5227 : Nat.Prime 5227 :=
  certify_prime 5227 4660 8 134 [2, 67] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_67, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_57223 : Nat.Prime 57223 :=
  certify_prime 57223 45679 9 289 [17, 17] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_17,cert_17, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_64633 : Nat.Prime 64633 :=
  certify_prime 64633 37269 12 2693 [2693] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2693, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_109471 : Nat.Prime 109471 :=
  certify_prime 109471 16963 9 445 [5, 89] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_5,cert_89, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_778777 : Nat.Prime 778777 :=
  certify_prime 778777 247100 12 2631 [3, 877] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_3,cert_877, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_845309 : Nat.Prime 845309 :=
  certify_prime 845309 829196 11 1604 [2, 2, 401] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_401, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_1715533 : Nat.Prime 1715533 :=
  certify_prime 1715533 1471031 11 1571 [1571] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_1571, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_5613799 : Nat.Prime 5613799 :=
  certify_prime 5613799 409914 13 5227 [5227] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_5227, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_8014493 : Nat.Prime 8014493 :=
  certify_prime 8014493 322198 16 64633 [64633] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_64633, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_9852391 : Nat.Prime 9852391 :=
  certify_prime 9852391 1107188 17 109471 [109471] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_109471, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_16149761 : Nat.Prime 16149761 :=
  certify_prime 16149761 7574486 13 7936 [2, 2, 2, 2, 2, 2, 2, 2, 31] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_31, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_603867617 : Nat.Prime 603867617 :=
  certify_prime 603867617 143760465 21 1715533 [1715533] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_1715533, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_9661881871 : Nat.Prime 9661881871 :=
  certify_prime 9661881871 3722635537 20 845309 [845309] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_845309, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_52795084261 : Nat.Prime 52795084261 :=
  certify_prime 52795084261 47737372144 19 286115 [5, 57223] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_5,cert_57223, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_69210067953703 : Nat.Prime 69210067953703 :=
  certify_prime 69210067953703 29340671654301 24 16028986 [2, 8014493] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_8014493, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_152130000944503 : Nat.Prime 152130000944503 :=
  certify_prime 152130000944503 96251341558119 25 19704782 [2, 9852391] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_9852391, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_643620696810643 : Nat.Prime 643620696810643 :=
  certify_prime 643620696810643 231470826049721 26 50524191 [3, 3, 5613799] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_3,cert_3,cert_5613799, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_96807997810649793469 : Nat.Prime 96807997810649793469 :=
  certify_prime 96807997810649793469 92842823517706618899 46 69210067953703 [69210067953703] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_69210067953703, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_1766730974551267606529 : Nat.Prime 1766730974551267606529 :=
  certify_prime 1766730974551267606529 1376847502659110510616 37 68719476736 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_8717008205877092841673 : Nat.Prime 8717008205877092841673 :=
  certify_prime 8717008205877092841673 7489757976306770974940 50 643620696810643 [643620696810643] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_643620696810643, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_7482850493766970889994241 : Nat.Prime 7482850493766970889994241 :=
  certify_prime 7482850493766970889994241 6574505395523657976864857 46 35184372088832 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_138039492158183647005381791 : Nat.Prime 138039492158183647005381791 :=
  certify_prime 138039492158183647005381791 38525616313246336528446594 67 96807997810649793469 [96807997810649793469] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_96807997810649793469, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_4057181540151185357230047233 : Nat.Prime 4057181540151185357230047233 :=
  certify_prime 4057181540151185357230047233 3551147245697510815198170828 67 73786976294838206464 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_520961043404985083798310879233 : Nat.Prime 520961043404985083798310879233 :=
  certify_prime 520961043404985083798310879233 273888562947818541914953637891 78 151115727451828646838272 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_1443765874709062348345951911937 : Nat.Prime 1443765874709062348345951911937 :=
  certify_prime 1443765874709062348345951911937 274054763553368411767245900921 75 18889465931478580854784 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 :=
  certify_prime 64658705994591851009055774868504577 57387459140392130815973189709741210 60 885754532384997376 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 52795084261] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_52795084261, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_246947940268608417020015902258307792897 : Nat.Prime 246947940268608417020015902258307792897 :=
  certify_prime 246947940268608417020015902258307792897 144151615699543381943700514381670420878 88 154742504910672534362390528 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_8453027931784477309850388309101819121893377 : Nat.Prime 8453027931784477309850388309101819121893377 :=
  certify_prime 8453027931784477309850388309101819121893377 1072164223072367669068786388686930292256902 102 2535301200456458802993406410752 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem cert_116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 :=
  certify_prime 116928085873074369829035993834596371340386703423373313 26025428549665092161256651222317182304336557653000787 89 571277849780361156471881728 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 8717008205877092841673] (by decide) (by decide)
    (by simp only [List.forall_mem_cons];exact ⟨cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_2,cert_8717008205877092841673, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

private theorem fermat_factor {r t : ℕ}
    (check : Nat.rec (2:ℕ) (fun _ z => z*z%r) t + 1 = r) :
    r ∣ 2^(2^t)+1 := by
  have ev (j : ℕ) : ((Nat.rec (2:ℕ) (fun _ z => z*z%r) j : ℕ) : ZMod r) = (2:ZMod r)^(2^j) := by
    induction j with
    | zero => simp
    | succ j ih => simp only [Nat.cast_mul,ZMod.natCast_mod,pow_succ (2:ℕ) j,pow_mul,ih,pow_two]
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [←ev t,←Nat.cast_one,←Nat.cast_add,check,ZMod.natCast_self]

/-- Each selected exact dyadic valuation forces a forbidden prime along the successor chain. -/
theorem excluded {n t : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (e : n.factorization 3=764) (no11 : ¬11∣n)
    (selected : t∈({14,22,28,43,61,72,75,83,96} : Finset ℕ)) : padicValNat 2 n % (2 * 2^t) ≠ 2^t := by
  intro phase
  obtain ⟨P,ps,no,balanceEq⟩ := balance perfect unique e no11
  obtain ⟨edge,root⟩ := chain_tools ps balanceEq
  simp only [Finset.mem_insert,Finset.mem_singleton] at selected
  rcases selected with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have g0 := root 116928085873074369829035993834596371340386703423373313 (2^14) cert_116928085873074369829035993834596371340386703423373313 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    have g1 := edge 9661881871 116928085873074369829035993834596371340386703423373313 cert_9661881871 (by decide) (by decide) g0 (by decide)
    have g2 := edge 603867617 9661881871 cert_603867617 (by decide) (by decide) g1 (by decide)
    have g3 := edge 2551 603867617 cert_2551 (by decide) (by decide) g2 (by decide)
    exact bad_mem ps balanceEq no g3 (by decide)
  · have g0 := root 64658705994591851009055774868504577 (2^22) cert_64658705994591851009055774868504577 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    have g1 := edge 16149761 64658705994591851009055774868504577 cert_16149761 (by decide) (by decide) g0 (by decide)
    have g2 := edge 593 16149761 cert_593 (by decide) (by decide) g1 (by decide)
    exact bad_mem ps balanceEq no g2 (by decide)
  · have g0 := root 1766730974551267606529 (2^28) cert_1766730974551267606529 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    exact bad_mem ps balanceEq no g0 (by decide)
  · have g0 := root 7482850493766970889994241 (2^43) cert_7482850493766970889994241 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    have g1 := edge 43 7482850493766970889994241 cert_43 (by decide) (by decide) g0 (by decide)
    exact bad_mem ps balanceEq no g1 (by decide)
  · have g0 := root 4057181540151185357230047233 (2^61) cert_4057181540151185357230047233 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    exact bad_mem ps balanceEq no g0 (by decide)
  · have g0 := root 1443765874709062348345951911937 (2^72) cert_1443765874709062348345951911937 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    have g1 := edge 152130000944503 1443765874709062348345951911937 cert_152130000944503 (by decide) (by decide) g0 (by decide)
    exact bad_mem ps balanceEq no g1 (by decide)
  · have g0 := root 520961043404985083798310879233 (2^75) cert_520961043404985083798310879233 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    have g1 := edge 138039492158183647005381791 520961043404985083798310879233 cert_138039492158183647005381791 (by decide) (by decide) g0 (by decide)
    exact bad_mem ps balanceEq no g1 (by decide)
  · have g0 := root 246947940268608417020015902258307792897 (2^83) cert_246947940268608417020015902258307792897 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    have g1 := edge 43 246947940268608417020015902258307792897 cert_43 (by decide) (by decide) g0 (by decide)
    exact bad_mem ps balanceEq no g1 (by decide)
  · have g0 := root 8453027931784477309850388309101819121893377 (2^96) cert_8453027931784477309850388309101819121893377 (by decide) (by decide) (fermat_factor (by decide +kernel)) phase
    have g1 := edge 778777 8453027931784477309850388309101819121893377 cert_778777 (by decide) (by decide) g0 (by decide)
    exact bad_mem ps balanceEq no g1 (by decide)

end FermatExclusions

namespace FermatExclusionsPeriods
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1 hiding H1 H2 main

/-- Once a positive block of squarings sends two to its negative, every
positive repetition of that block has the same value. -/
private theorem block {r k t : ℕ} (kp : 0<k) (tp : 0<t) (multiple : k∣t)
    (first : (2:ZMod r)^(2^k)=-2) : (2:ZMod r)^(2^t)=-2 := by
  obtain ⟨b,rfl⟩ := multiple
  have run (j : ℕ) : (2:ZMod r)^(2^(k*(j+1)))=-2 := by
    induction j with
    | zero => simpa using first
    | succ j ih =>
      rw [Nat.mul_succ k (j+1),pow_add, pow_mul,ih]
      exact (((by decide : Even (2:ℕ)).pow_of_ne_zero kp.ne').neg_pow _).trans first
  cases b with
  | zero => simp at tp
  | succ j => exact run j

private theorem hit {t k r : ℕ} (kp : 0<k) (tp : 0<t) (ke : k∣t)
    (certificate : Nat.rec (2:ℕ) (fun _ z => z*z%r) k + 2=r) :
    r∣(2^(2^t)+1)+1 := by
  have ev (j : ℕ) : ((Nat.rec (2:ℕ) (fun _ z=>z*z%r) j:ℕ):ZMod r) = (2:ZMod r)^(2^j) := by
    induction j with
    | zero => simp
    | succ j ih => simp only [Nat.cast_mul,ZMod.natCast_mod,pow_succ (2:ℕ) j,pow_mul,ih,pow_two]
  have eqn := congrArg (Nat.cast : ℕ→ZMod r) certificate
  rw [Nat.cast_add,ZMod.natCast_self,ev] at eqn
  have first : (2:ZMod r)^(2^k)=-2 := eq_neg_of_add_eq_zero_left (by simpa using eqn)
  have all := block kp tp ke first
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [all]
  ring

/-- At each positive multiple of these periods the Fermat number at the exact
dyadic level must be composite when eleven is absent. -/
theorem composite {n t : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (e : n.factorization 3=764)
    (no11 : ¬11∣n) (tp : 0<t) (phase : padicValNat 2 n % (2*2^t)=2^t)
    (divisible : ∃ k∈({3,34,158,166,221}:Finset ℕ),k∣t) : ¬(2^(2^t)+1).Prime := by
  intro prime
  obtain ⟨P,ps,no,balanceEq⟩ := balance perfect unique e no11
  obtain ⟨edge,root⟩ := chain_tools ps balanceEq
  have min : 2≤2^t := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤t from tp)
  have more : 4≤(2:ℕ)^(2^t) := Nat.pow_le_pow_right (by decide : 0<2) min
  have start := root (2^(2^t)+1) (2^t) prime (by omega) (by omega) dvd_rfl phase
  have excluded (q : ℕ) (qp : q.Prime) (mem : q∈P) (bad : q%11=10) : False :=
    bad_mem ps balanceEq no mem (Or.inr (Or.inl bad))
  obtain ⟨k,mem,mul⟩ := divisible
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · have d := hit (r:=43) (by decide) tp mul (by decide +kernel)
    exact excluded 43 (by norm_num) (edge _ _ (by norm_num) (by decide) (by decide) start d) (by decide)
  · have d := hit (r:=262147) (by decide) tp mul (by decide +kernel)
    have g := edge _ _ (by norm_num) (by decide) (by decide) start d
    exact excluded 65537 (by norm_num) (edge _ _ (by norm_num) (by decide) (by decide) g (by decide)) (by decide)
  · have d := hit (r:=64489) (by decide) tp mul (by decide +kernel)
    have g := edge _ _ (by norm_num) (by decide) (by decide) start d
    have v := edge 6449 _ (by norm_num) (by decide) (by decide) g (by decide)
    exact excluded 43 (by norm_num) (edge _ _ (by norm_num) (by decide) (by decide) v (by decide)) (by decide)
  · have d := hit (r:=166667) (by decide) tp mul (by decide +kernel)
    have g := edge _ _ (by norm_num) (by decide) (by decide) start d
    exact excluded 43 (by norm_num) (edge _ _ (by norm_num) (by decide) (by decide) g (by decide)) (by decide)
  · have d := hit (r:=7963) (by decide) tp mul (by decide +kernel)
    exact excluded 7963 (by norm_num) (edge _ _ (by norm_num) (by decide) (by decide) start d) (by decide)

end FermatExclusionsPeriods

namespace BinaryPrimeChildren
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem from_n {n : ℕ} (unitary : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (three : n.factorization 3 = 764) (five : 5 ∣ n) (eleven : ¬11 ∣ n) (seventeen : 17 ∣ n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 < p) ∧ 5 ∈ P ∧ 17 ∈ P ∧ 11 ∉ P ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ 764) * ∏ p ∈ P, (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ 764 * ∏ p ∈ P, p := by
  classical
  have nz := unitary.2.ne'
  have hb : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, Nat.dvd_of_factorization_pos (three ▸ by decide), nz⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr r2 r3
    have rp := Nat.prime_of_mem_primeFactors hr
    have pos := rp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors hr)
    by_contra!
    exact r3 ((only r).mp ⟨rp,r2,(rp.pow_dvd_iff_le_factorization nz).2 (by omega)⟩)
  obtain ⟨pr, eq⟩ := kernel_balance_one unitary hb (by decide) simple
  rw [three, Nat.factorization_def n Nat.prime_two] at eq
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ))
  have mem {p : ℕ} : p ∈ P ↔ p.Prime ∧ 3 < p ∧ p ∣ n := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h2, pp, d, -⟩, h3⟩
      exact ⟨pp,by have := pp.two_le; omega,d⟩
    · rintro ⟨pp,pl,d⟩
      exact ⟨⟨by omega,pp,d,nz⟩,by omega⟩
  exact ⟨P,fun _ h => ⟨(mem.mp h).1,(mem.mp h).2.1⟩,mem.mpr ⟨by decide,by decide,five⟩,
    mem.mpr ⟨by decide,by decide,seventeen⟩,fun h => eleven (mem.mp h).2.2,eq⟩

theorem source_residue {a p : ℕ} (ha : 16384 ∣ a) (pp : p.Prime) (p2 : p ≠ 2)
    (src : p ∣ 2 ^ a + 1) : ∃ v : ℕ, p = 65536 * v + 1 := by
  obtain ⟨h, rfl⟩ := ha
  have raw : p ∣ (2 ^ h) ^ (2 ^ 14) + 1 := by
    simpa only [← pow_mul, show 2 ^ 14 = 16384 by decide, Nat.mul_comm h] using src
  obtain ⟨u, hu⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 raw
  norm_num1 at hu
  have : Fact p.Prime := ⟨pp⟩
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff p2).2 (Or.inl (by omega))
  have hs0 : (2 : ZMod p) ^ (16384 * h) + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 src
  have lift : p ∣ (s.val ^ h) ^ (2 ^ 15) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
    rw [← pow_mul s h 32768, show h*32768=2*(16384*h) by ring, pow_mul, sq, ← hs]
    exact hs0
  obtain ⟨v, hv⟩ := Nat.pow_pow_add_primeFactors_one_lt pp p2 lift
  exact ⟨v,by simpa only [show 2 ^ (15+1) = 65536 by decide, Nat.mul_comm v] using hv⟩

private theorem inverse_table : ∀ i : Fin 765,
    let u := ((10923 : ZMod 32768) ^ i.val).val
    793 ≤ u ∨ (i.val = 0 ∧ u = 1) ∨
      ∃ q ∈ ([5,7,13,19,61,131] : List ℕ), (2 * 3 ^ i.val * u - 1) % q = 0 := by
  decide +kernel

theorem cofactor_floor {p v j t : ℕ} (pr : p.Prime) (phase : p = 65536*v+1)
    (budget : j ≤ 764) (shift : p+1 = 2*3^j*t) : 793 ≤ t := by
  by_contra! small
  have eq : 3^j*t=32768*v+1 := by rw [Nat.mul_assoc] at shift; omega
  have hmod : (3 : ZMod 32768)^j*(t:ZMod 32768)=1 := by
    have ee := congrArg (fun a : ℕ => (a:ZMod 32768)) eq
    push_cast at ee
    simpa only [show (32768:ZMod 32768)=0 by decide, zero_mul, zero_add] using ee
  have hh : (t:ZMod 32768)=(10923:ZMod 32768)^j := calc
    (t:ZMod 32768)=((10923:ZMod 32768)*3)^j*t := by
      rw [show (10923:ZMod 32768)*3=1 by decide,one_pow,one_mul]
    _ = _ := by rw [mul_pow,mul_assoc,hmod,mul_one]
  have ht := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (by omega)] at ht
  obtain c | c | ⟨q,hq,hd⟩ := inverse_table ⟨j,by omega⟩
  · change 793 ≤ ((10923 : ZMod 32768)^j).val at c
    omega
  · change j=0 ∧ _ at c
    rw [←ht] at c
    obtain ⟨rfl,rfl⟩ := c
    simp at shift
    have := pr.two_le
    omega
  · change (2*3^j*((10923:ZMod 32768)^j).val-1)%q=0 at hd
    rw [←ht,←shift] at hd
    have hdiv : q∣p := Nat.dvd_of_mod_eq_zero (by simpa using hd)
    have qp : q.Prime ∧ q≤131 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have := (Nat.prime_dvd_prime_iff_eq qp.1 pr).mp hdiv
    have := pr.two_le
    omega

private theorem ternary_budget {a e X : ℕ} {P : Finset ℕ}
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (eq : X * ∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p)
    {p : ℕ} (pP : p ∈ P) : (p+1).factorization 3 ≤ e := by
  have nonzero : (∏ p ∈ P, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p h => (pr p h).1.ne_zero
  have no3 : ¬ 3 ∣ ∏ p ∈ P, p :=
    Nat.prime_three.prime.not_dvd_finsetProd (fun p h hd =>
      (Nat.ne_of_lt (pr p h).2) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p h).1).mp hd))
  have dv : p+1 ∣ 2^(a+1)*3^e*∏ p ∈ P, p := eq ▸
    ((Finset.dvd_prod_of_mem (fun x : ℕ => x+1) pP).mul_left X)
  have bd := (Nat.factorization_le_iff_dvd (Nat.succ_ne_zero p)
    (mul_ne_zero (by positivity) nonzero)).mpr dv 3
  rw [Nat.factorization_mul (by positivity) nonzero, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd no3, Nat.add_zero,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_three, Nat.prime_two.factorization_pow] at bd
  simpa using bd

theorem root_data {a : ℕ} {P : Finset ℕ} (positive : 0 < a) (large : 16384 ∣ a)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (eq : (2^a+1)*(1+3^764)*∏ p ∈ P, (p+1) = 2^(a+1)*3^764*∏ p ∈ P, p)
    {p : ℕ} (hp : p ∈ (2^a+1).primeFactors) :
    p ∈ P ∧ (∃ v, p=65536*v+1) ∧
    ∃ j t : ℕ, j ≤ 764 ∧ p+1=2*3^j*t ∧ 793 ≤ t ∧ ¬2 ∣ t ∧ ¬3 ∣ t := by
  have hh := Nat.mem_primeFactors.mp hp
  have p2 := (even_two.pow_of_ne_zero positive.ne').add_one.ne_two_of_dvd_nat hh.2.1
  obtain ⟨v,hv⟩ := source_residue large hh.1 p2 hh.2.1
  have pbig : 3 < p := by have := hh.1.two_le; omega
  have hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2 := fun r hr =>
    ⟨(pr r hr).1,by have := (pr r hr).2; omega⟩
  have member := (facts hP (prime_dvd_prime_pow (e:=764) Nat.prime_three) eq).2.1 p hh.1 p2
    (by simp only [Finset.mem_singleton]; omega) hh.2.1
  let m := 32768*v+1
  have hm : m*2=p+1 := by dsimp [m]; omega
  have mp : 0 < m := by dsimp [m]; omega
  have dm : m ∣ p+1 := ⟨2, hm.symm⟩
  have bound := ((Nat.factorization_le_iff_dvd mp.ne' (Nat.succ_ne_zero p)).mpr dm 3).trans
    (ternary_budget pr eq member)
  let t := m / 3^m.factorization 3
  have decom : 3^m.factorization 3*t=m := Nat.ordProj_mul_ordCompl_eq_self m 3
  have shift : p+1=2*3^m.factorization 3*t := by rw [mul_assoc,decom]; omega
  have tdm : t ∣ m := Nat.ordCompl_dvd m 3
  refine ⟨member,⟨v,hv⟩,m.factorization 3,t,bound,shift,cofactor_floor hh.1 hv bound shift,?_,
    Nat.not_dvd_ordCompl Nat.prime_three mp.ne'⟩
  intro hd
  have := hd.trans tdm
  dsimp [m] at this
  omega

theorem distinct_children {a : ℕ} {P : Finset ℕ} (positive : 0<a) (large : 16384∣a)
    (pr : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (eq : (2^a+1)*(1+3^764)*∏ p ∈ P, (p+1) = 2^(a+1)*3^764*∏ p ∈ P, p) :
    ∃ f : ℕ → ℕ, Set.InjOn f ((2^a+1).primeFactors : Set ℕ) ∧
      ∀ p ∈ (2^a+1).primeFactors, f p ∈ P ∧ f p ∣ p+1 ∧
        ¬f p ∣ 2^a+1 ∧ ¬f p ∣ 1+3^764 := by
  classical
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p h =>
    ⟨(pr p h).1,by have := (pr p h).2; omega⟩
  obtain ⟨closure,-,unique,bin,-,-,-,tern⟩ :=
    facts hP (prime_dvd_prime_pow (e:=764) Nat.prime_three) eq
  have chooseChild (p : ℕ) (hp : p ∈ (2^a+1).primeFactors) :
      ∃ r, r.Prime ∧ 3<r ∧ r∣p+1 := by
    obtain ⟨-, -, j,t,-,ht,sz,no2,no3⟩ := root_data positive large pr eq hp
    have prime := Nat.minFac_prime (by omega : t≠1)
    have dvd := Nat.minFac_dvd t
    exact ⟨_,prime,by have := prime.two_le; by_contra! h
                      have : t.minFac=2 ∨ t.minFac=3 := by omega
                      rcases this with h|h
                      · exact no2 (h ▸ dvd)
                      · exact no3 (h ▸ dvd),
      dvd.trans (by rw [ht]; exact dvd_mul_left t _)⟩
  let f (p : ℕ) := if h : p ∈ (2^a+1).primeFactors then (chooseChild p h).choose else 0
  have fs (p : ℕ) (hp : p ∈ (2^a+1).primeFactors) :
      (f p).Prime ∧ 3<f p ∧ f p ∣ p+1 := by
    simpa only [f,dif_pos hp] using (chooseChild p hp).choose_spec
  have pP (p : ℕ) (hp : p ∈ (2^a+1).primeFactors) := (root_data positive large pr eq hp).1
  have nz (q : ℕ) (hq : 3 < q) : q ∉ ({3} : Finset ℕ) := by simpa using (by omega : q≠3)
  refine ⟨f,?_,?_⟩
  · intro p hp q hq heq
    obtain ⟨rp,rs,rd⟩ := fs p hp
    have dd := (fs q hq).2.2
    rw [←heq] at dd
    exact unique _ rp (by omega) (nz _ rs) p (pP p hp) q (pP q hq) rd dd
  · intro p hp
    obtain ⟨rp,rs,rd⟩ := fs p hp
    exact ⟨closure _ rp (by omega) (nz _ rs) p (pP p hp) rd,rd,
      fun d => bin _ rp (by omega) (nz _ rs) d p (pP p hp) rd,
      fun d => tern _ rp (by omega) (nz _ rs) d p (pP p hp) rd⟩

end BinaryPrimeChildren

open Finset CyclotomicCosts

/-- Bound the dyadic valuation after eliminating nine complete levels and imposing the proved source restrictions. -/
def H1 : Prop :=
  let admissible (t m : ℕ) (P : Finset ℕ) : Prop :=
    let a := 2^t*m
    14≤t ∧ t∉({14,22,28,43,61,72,75,83,96} : Finset ℕ) ∧ Odd m ∧
    (∀ p∈P,p.Prime ∧ 3<p) ∧ 5∈P ∧ 17∈P ∧ 11∉P ∧
    (2^a+1)*(1+3^764)*(∏p∈P,(p+1))=2^(a+1)*3^764*(∏p∈P,p) ∧
    m.primeFactors.card≤9 ∧
    ((∃l∈({3,34,158,166,221}:Finset ℕ),l∣t) → ¬(2^(2^t)+1).Prime) ∧
    (∀ p∈m.primeFactors,∀ u w : ℕ, t=2^u*w → Odd w →
      m.factorization p≤2^(2^u)*(2^(2^u)+1)*764) ∧
    (∀ p∈m.primeFactors, (p%3=2 → m.factorization p<1528) ∧
      (p%5∈({2,3}:Finset ℕ) → m.factorization p<3056) ∧
      (p%7∈({3,5}:Finset ℕ) → m.factorization p<4584)) ∧
    (∀ p∈(2^a+1).primeFactors, (∃v : ℕ,p=65536*v+1) ∧
      ∃j c : ℕ,j≤764 ∧ p+1=2*3^j*c ∧ 793≤c ∧ ¬2∣c ∧ ¬3∣c) ∧
    (∃f : ℕ → ℕ, Set.InjOn f ((2^a+1).primeFactors : Set ℕ) ∧
      ∀p∈(2^a+1).primeFactors,f p∈P ∧ f p∣p+1 ∧ ¬f p∣2^a+1 ∧ ¬f p∣1+3^764)
  ∃ T : ℕ, ∀ t m P, admissible t m P → t≤T

/-- At each fixed dyadic valuation, bound just the odd prime divisors. Their multiplicities are already controlled. -/
def H2 : Prop :=
  let admissible (t m : ℕ) (P : Finset ℕ) : Prop :=
    let a := 2^t*m
    14≤t ∧ t∉({14,22,28,43,61,72,75,83,96} : Finset ℕ) ∧ Odd m ∧
    (∀ p∈P,p.Prime ∧ 3<p) ∧ 5∈P ∧ 17∈P ∧ 11∉P ∧
    (2^a+1)*(1+3^764)*(∏p∈P,(p+1))=2^(a+1)*3^764*(∏p∈P,p) ∧
    m.primeFactors.card≤9 ∧
    ((∃l∈({3,34,158,166,221}:Finset ℕ),l∣t) → ¬(2^(2^t)+1).Prime) ∧
    (∀ p∈m.primeFactors,∀ u w : ℕ, t=2^u*w → Odd w →
      m.factorization p≤2^(2^u)*(2^(2^u)+1)*764) ∧
    (∀ p∈m.primeFactors, (p%3=2 → m.factorization p<1528) ∧
      (p%5∈({2,3}:Finset ℕ) → m.factorization p<3056) ∧
      (p%7∈({3,5}:Finset ℕ) → m.factorization p<4584)) ∧
    (∀ p∈(2^a+1).primeFactors, (∃v : ℕ,p=65536*v+1) ∧
      ∃j c : ℕ,j≤764 ∧ p+1=2*3^j*c ∧ 793≤c ∧ ¬2∣c ∧ ¬3∣c) ∧
    (∃f : ℕ → ℕ, Set.InjOn f ((2^a+1).primeFactors : Set ℕ) ∧
      ∀p∈(2^a+1).primeFactors,f p∈P ∧ f p∣p+1 ∧ ¬f p∣2^a+1 ∧ ¬f p∣1+3^764)
  ∀ t : ℕ, ∃ Q : ℕ, ∀ m P, admissible t m P → ∀p∈m.primeFactors,p≤Q

theorem constrained {t m : ℕ} {P : Finset ℕ} (ht : 14≤t) (om : Odd m) (pr : ∀p∈P,p.Prime ∧ 3<p)
    (five : 5∈P) (seven : 17∈P) (eleven : 11∉P)
    (eq : (2^(2^t*m)+1)*(1+3^764)*(∏p∈P,(p+1))=2^(2^t*m+1)*3^764*(∏p∈P,p)) :
  let admissible (t m : ℕ) (P : Finset ℕ) : Prop :=
    let a := 2^t*m
    14≤t ∧ t∉({14,22,28,43,61,72,75,83,96} : Finset ℕ) ∧ Odd m ∧
    (∀ p∈P,p.Prime ∧ 3<p) ∧ 5∈P ∧ 17∈P ∧ 11∉P ∧
    (2^a+1)*(1+3^764)*(∏p∈P,(p+1))=2^(a+1)*3^764*(∏p∈P,p) ∧
    m.primeFactors.card≤9 ∧
    ((∃l∈({3,34,158,166,221}:Finset ℕ),l∣t) → ¬(2^(2^t)+1).Prime) ∧
    (∀ p∈m.primeFactors,∀ u w : ℕ, t=2^u*w → Odd w →
      m.factorization p≤2^(2^u)*(2^(2^u)+1)*764) ∧
    (∀ p∈m.primeFactors, (p%3=2 → m.factorization p<1528) ∧
      (p%5∈({2,3}:Finset ℕ) → m.factorization p<3056) ∧
      (p%7∈({3,5}:Finset ℕ) → m.factorization p<4584)) ∧
    (∀ p∈(2^a+1).primeFactors, (∃v : ℕ,p=65536*v+1) ∧
      ∃j c : ℕ,j≤764 ∧ p+1=2*3^j*c ∧ 793≤c ∧ ¬2∣c ∧ ¬3∣c) ∧
    (∃f : ℕ → ℕ, Set.InjOn f ((2^a+1).primeFactors : Set ℕ) ∧
      ∀p∈(2^a+1).primeFactors,f p∈P ∧ f p∣p+1 ∧ ¬f p∣2^a+1 ∧ ¬f p∣1+3^764)
  admissible t m P := by
  intro admissible
  have ap : 0<2^t*m := Nat.mul_pos (Nat.two_pow_pos _) om.pos
  have div : 16384∣2^t*m := (show 2^14∣2^t from pow_dvd_pow 2 ht).trans (dvd_mul_right _ _)
  have stage := profile ht om pr eq
  obtain ⟨n,h,s,e,_,no,_,rep⟩ := recover ap pr five seven eleven eq
  have phase : padicValNat 2 n % (2*2^t)=2^t := by
    rw [rep,Nat.mul_comm 2 (2^t),Nat.mul_mod_mul_left,Nat.odd_iff.mp om,mul_one]
  have skip : t∉({14,22,28,43,61,72,75,83,96} : Finset ℕ) :=
    fun selected => FermatExclusions.excluded h s e no selected phase
  refine ⟨ht,skip,om,pr,five,seven,eleven,eq,stage.1,
    FermatExclusionsPeriods.composite h s e no (by omega) phase,?_,?_,?_,BinaryPrimeChildren.distinct_children ap div pr eq⟩
  · intro p hp u w tw ow
    exact ExponentProgressions.cap_for_valuation_phase ow (Nat.prime_of_mem_primeFactors hp) (tw ▸ stage.2 p hp)
  · intro p hp
    exact ExponentProgressions.absolute_tests (Nat.prime_of_mem_primeFactors hp) (stage.2 p hp)
  · intro p hp
    exact (BinaryPrimeChildren.root_data ap div pr eq hp).2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨T,boundT⟩ boundPrime
  choose Q boundQ using boundPrime
  let B (t : ℕ) := 2^t*(max 1 (Q t))^((1+2^t*(2^t+1)*(762+1))*(Q t+1))
  refine ⟨(Finset.range (T+1)).sup B,?_⟩
  intro n unitary only e five eleven seven large
  by_cases zero : padicValNat 2 n=0
  · rw [zero]; exact Nat.zero_le _
  obtain ⟨t,m,om,fac⟩ := Nat.exists_eq_two_pow_mul_odd zero
  have ht := min_level om (fac ▸ large)
  obtain ⟨P,pr,h5,h17,h11,eq⟩ := BinaryPrimeChildren.from_n unitary only e five eleven seven
  rw [fac] at eq
  have ready := constrained ht om pr h5 h17 h11 eq
  have tCap := boundT t m P ready
  have pCap := boundQ t m P ready
  have reduced := profile ht om pr eq
  have mCap := ExponentProgressions.oddpart_cap (Nat.two_pow_pos t) om.pos.ne' pCap reduced.2
  rw [fac]
  exact (Nat.mul_le_mul_left (2^t) mCap).trans (Finset.le_sup (f:=B)
    (Finset.mem_range.mpr (show t<T+1 by omega)))

/-- Every completion of either child reconstructs a model of the original step. -/
theorem necessary (orig : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1.H2) : H1 ∧ H2 := by
  obtain ⟨A,cap⟩ := orig
  have bound (t m : ℕ) (P : Finset ℕ) (ht : 14≤t) (om : Odd m) (pr : ∀p∈P,p.Prime ∧ 3<p)
      (five : 5∈P) (seven : 17∈P) (eleven : 11∉P)
      (eq : (2^(2^t*m)+1)*(1+3^764)*(∏p∈P,(p+1))=2^(2^t*m+1)*3^764*(∏p∈P,p)) : 2^t*m≤A := by
    have ap := Nat.mul_pos (Nat.two_pow_pos t) om.pos
    obtain ⟨n,h,s,e,h5,h11,h17,place⟩ := recover ap pr five seven eleven eq
    rw [←place]
    apply cap n h s e h5 h11 h17
    rw [place]
    exact (show 2^14∣2^t from pow_dvd_pow 2 ht).trans (dvd_mul_right _ _)
  constructor
  · refine ⟨A,?_⟩
    rintro t m P ⟨ht,_,om,pr,five,seven,eleven,eq,_⟩
    exact (Nat.le_of_lt (show t<2^t from Nat.lt_two_pow_self)).trans
      ((Nat.le_mul_of_pos_right (2^t) om.pos).trans (bound t m P ht om pr five seven eleven eq))
  · intro t
    refine ⟨A,?_⟩
    rintro m P ⟨ht,_,om,pr,five,seven,eleven,eq,_⟩ p hp
    exact (Nat.le_of_dvd om.pos (Nat.dvd_of_mem_primeFactors hp)).trans
      ((Nat.le_mul_of_pos_left m (Nat.two_pow_pos t)).trans (bound t m P ht om pr five seven eleven eq))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H2_R1
