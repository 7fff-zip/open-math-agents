import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2
import Mathlib

/-! The links from q to 2q-1 in the exponent-five branch raise the valuation of q-1 by one. At every height the difference between terminal and initial counts equals the number of links at that height. A single periodic gcd test bounds the lengths of the rejected runs. The remaining estimate compares endpoint counts across all surviving chains.

Credit to gdyan2022 for the successor split in PR 64059 and to JaviSoto for the unitary balance used there. The chain-length argument in PR 40868 is due to physbuzz. The small-prime covering congruences in PR 55733 are due to builtfirst-ops. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1
open Finset
open scoped Classical

/-- Cancel the interior vertices before summing any weight. -/
theorem cancel_interior (E F : Finset ℕ) (w : ℕ → ℕ) :
    (∑ q ∈ F \ E, w q) + (∑ q ∈ E, w q) =
    (∑ q ∈ E \ F, w q) + (∑ q ∈ F, w q) := by
  have part (A B : Finset ℕ) : (∑ q ∈ A \ B,w q)+(∑ q ∈ A ∩ B,w q) = ∑ q ∈ A,w q := by
    rw [← Finset.sum_union]
    · congr 1
      ext q
      simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
      tauto
    · exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hy).2)
  have a := part E F
  have b := part F E
  rw [Finset.inter_comm F E] at b
  omega

/-- Endpoints at a height cut account for every crossing link exactly once. -/
theorem cut_balance (E : Finset ℕ) (f v : ℕ → ℕ)
    (inj : Set.InjOn f E) (step : ∀ q ∈ E, v (f q) = v q+1) (j : ℕ) :
    let F := E.image f
    ((F \ E).filter (fun q => j < v q)).card =
      ((E \ F).filter (fun q => j < v q)).card + (E.filter (fun q => v q=j)).card := by
  dsimp only
  let w : ℕ → ℕ := fun q => if j < v q then 1 else 0
  have eq := cancel_interior E (E.image f) w
  rw [Finset.sum_image inj] at eq
  have one (q : ℕ) (hq : q ∈ E) : w (f q) = w q + (if v q=j then 1 else 0) := by
    dsimp [w]
    rw [step q hq]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl one, Finset.sum_add_distrib] at eq
  simp only [w,Finset.sum_boole, Nat.cast_id] at eq
  omega

theorem endpoint_sizes (E : Finset ℕ) (f : ℕ → ℕ) (inj : Set.InjOn f E) :
    ((E.image f) \ E).card = (E \ (E.image f)).card := by
  have eq := cancel_interior E (E.image f) (fun _ => 1)
  simp [Finset.card_image_of_injOn inj] at eq
  omega

theorem endpoint_moment (E : Finset ℕ) (f v : ℕ → ℕ)
    (inj : Set.InjOn f E) (step : ∀ q ∈ E, v (f q) = v q+1) :
    (∑ q ∈ E.image f \ E, v q) = (∑ q ∈ E \ E.image f, v q) + E.card := by
  have eq := cancel_interior E (E.image f) v
  rw [Finset.sum_image inj,Finset.sum_congr rfl step,Finset.sum_add_distrib] at eq
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at eq
  omega

/-- Summing the tail counts recovers the truncated first moment. -/
theorem tail_sum (S : Finset ℕ) (v : ℕ → ℕ) (H : ℕ) :
    (∑ j ∈ range H,(S.filter (fun q => j < v q)).card) = ∑ q ∈ S,min H (v q) := by
  induction H with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ,ih]
    have add (q : ℕ) (_ : q ∈ S) : min (h+1) (v q) = min h (v q) + (if h<v q then 1 else 0) := by
      split_ifs <;> omega
    rw [sum_congr rfl add,sum_add_distrib]
    simp

theorem moment_le_of_tail_le (A B : Finset ℕ) (u v : ℕ → ℕ)
    (tails : ∀ j, (A.filter (fun q => j<u q)).card ≤ (B.filter (fun q => j<v q)).card) :
    (∑ q ∈ A,u q) ≤ ∑ q ∈ B,v q := by
  let H := max (A.sup u) (B.sup v)
  have bound := Finset.sum_le_sum (s := range H) (fun j _ => tails j)
  rw [tail_sum, tail_sum] at bound
  have left (q : ℕ) (hq : q∈A) : min H (u q)=u q :=
    min_eq_right ((Finset.le_sup hq).trans (le_max_left ..))
  have right (q : ℕ) (hq : q∈B) : min H (v q)=v q :=
    min_eq_right ((Finset.le_sup hq).trans (le_max_right ..))
  simpa only [Finset.sum_congr rfl left,Finset.sum_congr rfl right] using bound

/-- A shifted comparison of marginal endpoint counts can match different chains. -/
theorem edge_bound (E : Finset ℕ) (f v : ℕ → ℕ) (K : ℕ)
    (inj : Set.InjOn f E) (step : ∀ q ∈ E, v (f q)=v q+1)
    (shift : ∀ j, ((E.image f \ E).filter (fun q => j+K<v q)).card ≤
      ((E \ E.image f).filter (fun q => j<v q)).card) :
    E.card ≤ K*(E \ E.image f).card := by
  let L := E \ E.image f
  let R := E.image f \ E
  have shifted : ∀ j, (R.filter (fun q => j<v q-K)).card ≤ (L.filter (fun q => j<v q)).card := by
    intro j
    simpa only [Nat.lt_sub_iff_add_lt] using shift j
  have m := moment_le_of_tail_le R L (fun q => v q-K) v shifted
  have upper : (∑ q ∈ R,v q) ≤ (∑ q ∈ R,(v q-K)) + R.card*K := by
    calc
      _ ≤ ∑ q ∈ R,((v q-K)+K) := sum_le_sum (fun q _ => by omega)
      _ = _ := by simp [sum_add_distrib]
  have lower : (∑ q ∈ R,v q)=(∑ q ∈ L,v q)+E.card := endpoint_moment E f v inj step
  have eq : R.card=L.card := endpoint_sizes E f inj
  rw [eq,Nat.mul_comm L.card] at upper
  change E.card ≤ K*L.card
  omega

/-- Conversely any shift larger than the total number of edges suffices.
If it failed, each of K+1 disjoint height levels would contain an edge. -/
theorem shift_of_edge_bound (E : Finset ℕ) (f v : ℕ → ℕ) (K : ℕ)
    (inj : Set.InjOn f E) (step : ∀ q ∈ E, v (f q)=v q+1) (bound : E.card ≤ K) (j : ℕ) :
    ((E.image f \ E).filter (fun q => j+K<v q)).card ≤
      ((E \ E.image f).filter (fun q => j<v q)).card := by
  by_contra! bad
  let L := E \ E.image f
  let R := E.image f \ E
  have mon (S : Finset ℕ) {a b : ℕ} (hab : a ≤ b) :
      (S.filter (fun q => b<v q)).card ≤ (S.filter (fun q => a<v q)).card :=
    card_le_card (fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1, lt_of_le_of_lt hab (mem_filter.mp hq).2⟩)
  have all (z : ℕ) (hz : z ∈ range (K+1)) : j+z ∈ E.image v := by
    have hz' := mem_range.mp hz
    have c := cut_balance E f v inj step (j+z)
    have hr := mon R (a:=j+z) (b:=j+K) (by omega)
    have hl := mon L (a:=j) (b:=j+z) (by omega)
    change (R.filter _).card = (L.filter _).card + _ at c
    change (L.filter _).card < (R.filter _).card at bad
    have pos : 0 < (E.filter (fun q => v q=j+z)).card := by omega
    obtain ⟨q,hq⟩ := card_pos.mp pos
    exact mem_image.mpr ⟨q,(mem_filter.mp hq).1,(mem_filter.mp hq).2⟩
  have cnt := card_le_card_of_injOn (f:=fun z => j+z) all (fun _ _ _ _ h => Nat.add_left_cancel h)
  have im : (E.image v).card ≤ E.card := card_image_le
  simp only [card_range] at cnt
  omega

/-- The half-predecessor, if prime, is present in the support. -/
theorem half_in_support {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (hq : q∈n.primeFactors) (res : q%3=1) (half : ((q+1)/2).Prime) :
    (q+1)/2 ∈ n.primeFactors := by
  obtain ⟨prime,d,_⟩ := Nat.mem_primeFactors.mp hq
  have q2 : q ≠ 2 := by omega
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two q2)
  have hp2 : (q+1)/2 ≠ 2 := by omega
  have hval : n.factorization q=1 := by
    have lo := prime.factorization_pos_of_dvd hn.2.ne' d
    by_contra! ne
    have sq := (prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization q)
    have := (rep q).mp ⟨prime,q2,sq⟩
    omega
  have dvd := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) hq
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,hval,pow_one] at dvd
  have he : (q+1)/2 ∣ 1+q := ⟨2,by omega⟩
  rcases half.dvd_mul.mp (he.trans dvd) with h | h
  · exact (hp2 ((Nat.prime_dvd_prime_iff_eq half Nat.prime_two).mp h)).elim
  · exact Nat.mem_primeFactors.mpr ⟨half,h,hn.2.ne'⟩

theorem image_links {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    let E := n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors)
    E.image (fun q => 2*q-1) =
      n.primeFactors.filter (fun r => r%3=1 ∧ ((r+1)/2).Prime) := by
  dsimp only
  ext r
  constructor
  · intro hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    obtain ⟨mem,res,nxt⟩ := mem_filter.mp hq
    have prime := Nat.prime_of_mem_primeFactors mem
    have pos := prime.two_le
    exact mem_filter.mpr ⟨nxt,by omega,by simpa [show (2*q-1+1)/2=q by omega] using prime⟩
  · intro hr
    obtain ⟨mem,res,half⟩ := mem_filter.mp hr
    have prime := Nat.prime_of_mem_primeFactors mem
    have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
    have eq : 2*((r+1)/2)-1=r := by omega
    exact mem_image.mpr ⟨(r+1)/2, mem_filter.mpr
      ⟨half_in_support hn rep mem res half,by omega,by rwa [eq]⟩,eq⟩

theorem link_height {q : ℕ} (hq : 1<q) :
    (2*q-1-1).factorization 2 = (q-1).factorization 2+1 := by
  rw [show 2*q-1-1=(q-1)*2 by omega,Nat.factorization_mul (by omega) (by decide),
    Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two]

theorem link_kernel {q : ℕ} (hq : 1<q) :
    ordCompl[2] (2*q-1-1) = ordCompl[2] (q-1) := by
  rw [show 2*q-1-1=2^1*(q-1) by simp; omega, Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]

/-- Move a prescribed phase into a full period above the small-prime exceptions. -/
theorem place_phase (d v i : ℕ) (hd : 0<d) (hi : i<d) :
    ∃ j t : ℕ, d ≤ j ∧ j<2*d ∧ j+v = d*t+i := by
  have rem := Nat.mod_lt v hd
  have div := Nat.mod_add_div v d
  by_cases le : v%d ≤ i
  · refine ⟨d+i-v%d,v/d+1,by omega,by omega,?_⟩
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · refine ⟨2*d+i-v%d,v/d+2,by omega,by omega,?_⟩
    rw [Nat.mul_add]
    omega

/-- A single gcd tests every obstruction from the prime divisors of 2^d-1,
for every starting height. Any failed test supplies a composite before 2d steps. -/
theorem obstructed_run {d x : ℕ} (hd : 0<d) (hx : 1<x)
    (bad : ¬ (2^d-1).Coprime (∏ i ∈ range d,(2^i*ordCompl[2] (x-1)+1))) :
    ∃ j<2*d, ¬ (2^j*(x-1)+1).Prime := by
  let b := ordCompl[2] (x-1)
  let v := (x-1).factorization 2
  have decomp : 2^v*b=x-1 := Nat.ordProj_mul_ordCompl_eq_self .. 
  obtain ⟨r,prime,rd,prod⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  obtain ⟨i,imem,ri⟩ := (prime.prime.dvd_finsetProd_iff _).mp prod
  obtain ⟨j,t,lo,hi,eq⟩ := place_phase d v i hd (mem_range.mp imem)
  have hpow : (1:ℕ) ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have period := ((Nat.modEq_iff_dvd' hpow).mpr rd).symm
  have lifted : 2^(j+v) ≡ 2^i [MOD r] := by
    rw [eq,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (period.pow t).mul_right (2^i)
  have divides : r ∣ 2^j*(x-1)+1 := by
    have m := (lifted.mul_right b).add_right 1
    rw [pow_add,mul_assoc,decomp] at m
    exact (m.symm.dvd_iff (dvd_refl r)).mp ri
  have big := Nat.le_of_dvd (show 0<2^d-1 by have := Nat.le_self_pow hd.ne' 2; omega) rd
  have powle := Nat.pow_le_pow_right (by decide : 0<2) lo
  have mulle := Nat.le_mul_of_pos_right (2^j) (show 0<x-1 by omega)
  refine ⟨j,hi,fun hprime => ?_⟩
  have eqr := (Nat.prime_dvd_prime_iff_eq prime hprime).mp divides
  omega

/-- Every source lies on an uninterrupted run from a unique-predecessor boundary.
Only existence is needed for the counting bound. -/
theorem from_start (E : Finset ℕ) (pos : ∀ x ∈ E, 1<x) {x : ℕ} (hx : x∈E) :
    ∃ s ∈ E \ E.image (fun q => 2*q-1), ∃ k : ℕ, x=2^k*(s-1)+1 ∧
      ∀ i ≤ k, 2^i*(s-1)+1 ∈ E := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases incoming : x ∈ E.image (fun q => 2*q-1)
    · obtain ⟨y,hy,eq⟩ := mem_image.mp incoming
      have ybig := pos y hy
      change 2*y-1=x at eq
      obtain ⟨s,hs,k,val,all⟩ := ih y (by omega) hy
      have next : x=2^(k+1)*(s-1)+1 := by
        rw [pow_succ',mul_assoc]
        omega
      refine ⟨s,hs,k+1,next,fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with e | e
      · rw [e,← next]
        exact hx
      · exact all i (by omega)
    · have big := pos x hx
      refine ⟨x,mem_sdiff.mpr ⟨hx,incoming⟩,0,by simp; omega,?_⟩
      intro i hi
      have z : i=0 := by omega
      simpa [z, Nat.sub_add_cancel (show 1≤x by omega)] using hx

theorem count_short_runs (E : Finset ℕ) (K : ℕ) (pos : ∀ x ∈ E, 1<x)
    (missing : ∀ s ∈ E \ E.image (fun q => 2*q-1), ∃ j<K, 2^j*(s-1)+1 ∉ E) :
    E.card ≤ (E \ E.image (fun q => 2*q-1)).card*K := by
  let S := E \ E.image (fun q => 2*q-1)
  let g := fun z : ℕ × ℕ => 2^z.2*(z.1-1)+1
  have incl : E ⊆ (S ×ˢ range K).image g := by
    intro x hx
    obtain ⟨s,hs,k,eq,all⟩ := from_start E pos hx
    obtain ⟨j,hj,abs⟩ := missing s hs
    have small : k<K := by by_contra! h; exact abs (all j (by omega))
    exact mem_image.mpr ⟨(s,k),mem_product.mpr ⟨hs,mem_range.mpr small⟩,eq.symm⟩
  exact (card_le_card incl).trans (card_image_le.trans (by simp [S]))

/-- The excluded residues at a prime of the period form exactly one orbit.
This counts the locally admissible classes for any test period. -/
theorem count_allowed_residues {r d : ℕ} [Fact r.Prime] (hd : 0<d)
    (period : (2 : ZMod r)^d=1) :
    ((univ : Finset (ZMod r)).filter
      (fun z => ∀ i∈range d,(2 : ZMod r)^i*z+1≠0)).card = r-orderOf (2 : ZMod r) := by
  let a : ZMod r := 2
  let o := orderOf a
  have nz : a ≠ 0 := by
    intro eq
    change a^d=1 at period
    rw [eq,zero_pow hd.ne'] at period
    exact zero_ne_one period
  have divides : o ∣ d := orderOf_dvd_of_pow_eq_one period
  have op : 0<o := Nat.pos_of_dvd_of_pos divides hd
  have le : o ≤ d := Nat.le_of_dvd hd divides
  let F := (range o).image (fun i => -(a^i)⁻¹)
  have inj : Set.InjOn (fun i : ℕ => -(a^i)⁻¹) (range o) := by
    intro i hi j hj eq
    have e : a^i=a^j := inv_injective (neg_injective eq)
    exact pow_injOn_Iio_orderOf (mem_range.mp hi) (mem_range.mp hj) e
  have eq : (univ.filter (fun z : ZMod r => ∀ i∈range d,a^i*z+1≠0)) = univ \ F := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_sdiff]
    constructor
    · intro ok hit
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hit
      apply ok i (mem_range.mpr ((mem_range.mp hi).trans_le le))
      simp [pow_ne_zero i nz]
    · intro no i hi hit
      apply no
      have value : z = -(a^i)⁻¹ := by
        apply mul_left_cancel₀ (pow_ne_zero i nz)
        calc
          a^i*z = -1 := by linear_combination hit
          _ = a^i * -(a^i)⁻¹ := by simp [pow_ne_zero i nz]
      exact mem_image.mpr ⟨i%o,mem_range.mpr (Nat.mod_lt _ op),
        by rw [show a^(i%o)=a^i from pow_mod_orderOf a i,value]⟩
  change (univ.filter (fun z : ZMod r => ∀ i∈range d,a^i*z+1≠0)).card=_
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card]
  simp [F,card_image_of_injOn inj,o,a]

theorem local_test {d b r : ℕ} (prime : r.Prime) (per : r∣2^d-1)
    (pass : (2^d-1).Coprime (∏ i∈range d,(2^i*b+1))) :
    ∀ i∈range d, (2 : ZMod r)^i*(b : ZMod r)+1 ≠ 0 := by
  intro i hi eq
  have dvd : r ∣ 2^i*b+1 := (ZMod.natCast_eq_zero_iff ..).mp (by push_cast; exact eq)
  exact (Nat.not_coprime_of_dvd_of_dvd prime.one_lt per (dvd.trans
    (Finset.dvd_prod_of_mem (fun j : ℕ => 2^j*b+1) hi))) pass

/-- Chinese remaindering multiplies the local counts for any set of test primes. -/
theorem count_global_residues {ι : Type*} [Fintype ι] (p : ι → ℕ) [∀ k, Fact (p k).Prime]
    [NeZero (∏ k,p k)] (disjoint : Pairwise (fun i j => (p i).Coprime (p j)))
    {d : ℕ} (hd : 0<d) (period : ∀ k,(2 : ZMod (p k))^d=1) :
    let e := ZMod.prodEquivPi p disjoint
    ((univ : Finset (ZMod (∏ k,p k))).filter
      (fun z => ∀ k,∀ i∈range d,(2 : ZMod (p k))^i*e z k+1 ≠ 0)).card =
      ∏ k,(p k-orderOf (2 : ZMod (p k))) := by
  intro e
  let S := fun k => (univ : Finset (ZMod (p k))).filter
    (fun z => ∀ i∈range d,(2 : ZMod (p k))^i*z+1 ≠ 0)
  have eq : (univ.filter (fun z : ZMod (∏ k,p k) => ∀ k,∀ i∈range d,
      (2 : ZMod (p k))^i*e z k+1 ≠ 0)) =
      (Fintype.piFinset S).map e.symm.toEquiv.toEmbedding := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_map,Fintype.mem_piFinset]
    constructor
    · intro h
      exact ⟨e z,fun k => mem_filter.mpr ⟨mem_univ _,h k⟩,e.symm_apply_apply z⟩
    · rintro ⟨y,hy,eqz⟩ k
      have ez : e z=y := by rw [← eqz]; exact e.apply_symm_apply y
      rw [ez]
      exact (mem_filter.mp (hy k)).2
  rw [eq,card_map,Fintype.card_piFinset]
  exact prod_congr rfl (fun k _ => count_allowed_residues hd (period k))

/-- It suffices to reduce the odd kernel modulo a multiple of all distinct test primes. -/
theorem sieve_periodic {d M k b c : ℕ} (factors : 2^d-1 ∣ M^k) (eq : b ≡ c [MOD M]) :
    (2^d-1).Coprime (∏ i∈range d,(2^i*b+1)) ↔
      (2^d-1).Coprime (∏ i∈range d,(2^i*c+1)) := by
  have transfer {x y : ℕ} (same : x ≡ y [MOD M])
      (pass : (2^d-1).Coprime (∏ i∈range d,(2^i*x+1))) :
      (2^d-1).Coprime (∏ i∈range d,(2^i*y+1)) := by
    apply Nat.coprime_of_dvd
    intro r pr rd prod
    have rm := pr.dvd_of_dvd_pow (rd.trans factors)
    obtain ⟨i,hi,dy⟩ := (pr.prime.dvd_finsetProd_iff _).mp prod
    have dx := (((same.mul_left (2^i)).add_right 1).dvd_iff rm).mpr dy
    exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt rd (dx.trans
      (Finset.dvd_prod_of_mem (fun i : ℕ => 2^i*x+1) hi))) pass
  exact ⟨transfer eq,transfer eq.symm⟩

/-- Relate the numerical gcd test directly to the residue tuples in the CRT count. -/
theorem gcd_census {ι : Type*} [Fintype ι] (P : ι → ℕ) [∀ k,Fact (P k).Prime]
    [NeZero (∏ k,P k)] (pair : Pairwise (fun i j => (P i).Coprime (P j)))
    {d : ℕ} (hd : 0<d) (per : ∀ k,(2 : ZMod (P k))^d=1)
    (mul : (∏ k,P k) ∣ 2^d-1) (square : 2^d-1 ∣ (∏ k,P k)^2) :
    Nat.card {z : ZMod (∏ k,P k) // (2^d-1).Coprime (∏ i∈range d,(2^i*z.val+1))} =
      ∏ k,(P k-orderOf (2 : ZMod (P k))) := by
  let N := ∏ k,P k
  let e := ZMod.prodEquivPi P pair
  have val (z : ZMod N) (k : ι) : e z k = (z.val : ZMod (P k)) := by
    change ZMod.prodEquivPi P pair z k=_
    rw [ZMod.prodEquivPi_apply]
    conv_lhs => arg 2; rw [← ZMod.natCast_zmod_val z]
    simp
  have eqcond (z : ZMod N) :
      (2^d-1).Coprime (∏ i∈range d,(2^i*z.val+1)) ↔
        ∀ k,∀ i∈range d,(2 : ZMod (P k))^i*e z k+1≠0 := by
    constructor
    · intro pass k i hi
      rw [val]
      exact local_test (Fact.out : (P k).Prime) ((dvd_prod_of_mem P (mem_univ k)).trans mul) pass i hi
    · intro ok
      apply Nat.coprime_of_dvd
      intro r prime rd prod
      have div := prime.dvd_of_dvd_pow (rd.trans square)
      obtain ⟨k,_,d⟩ := (prime.prime.dvd_finsetProd_iff P).mp div
      have same := (Nat.prime_dvd_prime_iff_eq prime (Fact.out : (P k).Prime)).mp d
      obtain ⟨i,hi,dvd⟩ := (prime.prime.dvd_finsetProd_iff _).mp prod
      have h : (P k) ∣ 2^i*z.val+1 := same ▸ dvd
      have zero := (ZMod.natCast_eq_zero_iff ..).mpr h
      push_cast at zero
      exact ok k i hi (by rwa [val])
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  have eqf := Finset.filter_congr (s := (univ : Finset (ZMod N))) (fun z _ => eqcond z)
  rw [eqf]
  exact count_global_residues P pair hd per

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
/-- Exact period-sixty census modulo the product of the distinct test primes. -/
theorem sixty_census :
    let M := 76861433640456465
    Nat.card {z : ZMod M // (2^60-1).Coprime (∏ i∈range 60,(2^i*z.val+1))} =
      112738726464 := by
  intro M
  let P : Fin 11 → ℕ := ![3,5,7,11,13,31,41,61,151,331,1321]
  let O : Fin 11 → ℕ := ![2,4,3,10,12,5,20,60,15,30,60]
  let N := ∏ k,P k
  have eqM : M=N := by dsimp only [M,N,P]; decide +kernel
  have allprime : ∀ k,(P k).Prime := by dsimp only [P]; decide +kernel
  have distinct : ∀ i j : Fin 11,i≠j → P i ≠ P j := by dsimp only [P,O,N]; decide +kernel
  let facts (k : Fin 11) : Fact (P k).Prime := ⟨allprime k⟩
  let nz : NeZero N := ⟨by change (∏ k,P k) ≠ 0; exact Finset.prod_ne_zero_iff.mpr (fun k _ => (allprime k).ne_zero)⟩
  let nz' : NeZero (∏ k,P k) := nz
  have pair : Pairwise (fun i j => (P i).Coprime (P j)) :=
    fun i j ne => (Nat.coprime_primes (allprime i) (allprime j)).mpr (distinct i j ne)
  have table : ∀ k : Fin 11, 0<O k ∧ 2^(O k)%P k=1%P k ∧
      (∀ (i : Fin (O k)), (0 : ℕ) < (i : ℕ) → 2^(i : ℕ) % P k ≠ 1 % P k) ∧ 2^60%P k=1%P k := by
    dsimp only [P,O]
    decide +kernel
  have cast (k : Fin 11) (u : ℕ) : (2 : ZMod (P k))^u=1 ↔ 2^u%P k=1%P k := by
    simpa using ZMod.natCast_eq_natCast_iff' (2^u) 1 (P k)
  have order (k : Fin 11) : orderOf (2 : ZMod (P k))=O k := by
    apply (orderOf_eq_iff (table k).1).mpr
    refine ⟨(cast ..).mpr (table k).2.1,?_⟩
    intro i hi pos eq
    exact (table k).2.2.1 ⟨i,hi⟩ pos ((cast ..).mp eq)
  have per (k : Fin 11) : (2 : ZMod (P k))^60=1 := (cast ..).mpr (table k).2.2.2
  have total : (∏ k,(P k-O k))=112738726464 := by dsimp only [P,O,N]; decide +kernel
  have rhs : (∏ k,(P k-orderOf (2 : ZMod (P k))))=112738726464 := by
    simpa only [order] using total
  have mul : N∣2^60-1 := by dsimp only [P,O,N]; decide +kernel
  have square : 2^60-1 ∣ N^2 := by dsimp only [P,O,N]; decide +kernel
  rw [eqM]
  exact (gcd_census P pair (by decide : 0<60) per mul square).trans rhs

/-- Restricting to a class invariant on links commutes with deleting the interior. -/
theorem restricted_boundary (E : Finset ℕ) (f : ℕ → ℕ) (G : ℕ → Prop) [DecidablePred G]
    (inv : ∀ q ∈ E,G (f q) ↔ G q) :
    let X := E.filter G
    (X \ X.image f)=(E \ E.image f).filter G ∧
      (X.image f \ X)=(E.image f \ E).filter G := by
  dsimp only
  have im : (E.filter G).image f=(E.image f).filter G := by
    ext z
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp h
      obtain ⟨m,g⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem_image.mpr ⟨q,m,rfl⟩,(inv q m).mpr g⟩
    · intro h
      obtain ⟨m,g⟩ := mem_filter.mp h
      obtain ⟨q,hq,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨q,mem_filter.mpr ⟨hq,(inv q hq).mp g⟩,rfl⟩
  rw [im]
  constructor <;> ext z <;> simp only [mem_filter,mem_sdiff] <;> tauto

theorem arithmetic_boundary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) :
    let E := n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors)
    let F := E.image (fun q => 2*q-1)
    E \ F = n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors ∧ ¬((q+1)/2).Prime) ∧
    F \ E = n.primeFactors.filter (fun q => q%3=1 ∧ ((q+1)/2).Prime ∧ 2*q-1∉n.primeFactors) := by
  dsimp only
  rw [image_links hn rep]
  constructor <;> ext z <;> simp only [mem_filter,mem_sdiff] <;> tauto

/-- The populations rejected by the gcd sieve cost at most 2d edges per start.
The surviving populations need only satisfy a shifted comparison in aggregate. -/
theorem sieved_bound (E : Finset ℕ) (d B : ℕ) (hd : 0<d) (pr : ∀ q∈E,Nat.Prime q) :
    let f : ℕ → ℕ := fun q : ℕ => 2*q-1
    let v : ℕ → ℕ := fun q : ℕ => (q-1).factorization 2
    let G : ℕ → Bool := fun q => decide ((2^d-1).Coprime (∏ i∈range d,(2^i*ordCompl[2] (q-1)+1)))
    let L : Finset ℕ := E \ E.image f
    let R : Finset ℕ := E.image f \ E
    (∀ j : ℕ, (R.filter (fun q : ℕ => G q = true ∧ j+B<v q)).card ≤ (L.filter (fun q : ℕ => G q = true ∧ j<v q)).card) →
      E.card ≤ max B (2*d)*L.card := by
  intro f v G L R shift
  let X := E.filter (fun q => G q = true)
  let Y := E.filter (fun q => ¬ G q)
  have inv (q : ℕ) (hq : q∈E) : G (f q) ↔ G q := by
    dsimp [G,f]
    rw [link_kernel (pr q hq).one_lt]
  obtain ⟨xl,xr⟩ := restricted_boundary E f (fun q => G q = true) inv
  obtain ⟨yl,_⟩ := restricted_boundary E f (fun q => ¬G q) (fun q hq => not_congr (inv q hq))
  have inj : Set.InjOn f X := by
    intro a ha b hb eq
    dsimp [f] at eq
    have pa := (pr a (mem_filter.mp ha).1).two_le
    have pb := (pr b (mem_filter.mp hb).1).two_le
    omega
  have good : X.card ≤ B*(L.filter (fun q => G q = true)).card := by
    have r := edge_bound X f v B inj (fun q hq => link_height (pr q (mem_filter.mp hq).1).one_lt)
    rw [← xl]
    apply r
    intro j
    change (((E.filter (fun q => G q = true)).image f \ E.filter (fun q => G q = true)).filter _).card ≤
      ((E.filter (fun q => G q = true) \ (E.filter (fun q => G q = true)).image f).filter _).card
    rw [xl,xr]
    simpa only [filter_filter] using shift j
  have bad : Y.card ≤ (L.filter (fun q => ¬G q)).card*(2*d) := by
    rw [← yl]
    apply count_short_runs Y (2*d) (fun q hq => (pr q (mem_filter.mp hq).1).one_lt)
    intro s hs
    obtain ⟨mem,ng⟩ := mem_filter.mp (mem_sdiff.mp hs).1
    obtain ⟨j,hj,no⟩ := obstructed_run hd (pr s mem).one_lt (by simpa [G] using ng)
    exact ⟨j,hj,fun h => no (pr _ (mem_filter.mp h).1)⟩
  have pE : X.card+Y.card=E.card := card_filter_add_card_filter_not ..
  have pL : (L.filter (fun q => G q = true)).card + (L.filter (fun q => ¬G q)).card=L.card :=
    card_filter_add_card_filter_not ..
  rw [← pE,← pL,Nat.mul_add]
  exact Nat.add_le_add (good.trans (Nat.mul_le_mul_right _ (le_max_left ..)))
    (bad.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (le_max_right ..)))

/-- Necessity of the shifted comparison is preserved for every sieve period. -/
theorem sieved_necessary (E : Finset ℕ) (d K : ℕ) (pr : ∀ q∈E,Nat.Prime q) (cap : E.card ≤ K) :
    let f : ℕ → ℕ := fun q : ℕ => 2*q-1
    let v : ℕ → ℕ := fun q : ℕ => (q-1).factorization 2
    let G : ℕ → Bool := fun q => decide ((2^d-1).Coprime (∏ i∈range d,(2^i*ordCompl[2] (q-1)+1)))
    let L : Finset ℕ := E \ E.image f
    let R : Finset ℕ := E.image f \ E
    ∀ j : ℕ, (R.filter (fun q : ℕ => G q = true ∧ j+K<v q)).card ≤ (L.filter (fun q : ℕ => G q = true ∧ j<v q)).card := by
  intro f v G L R j
  let X := E.filter (fun q => G q = true)
  have inv (q : ℕ) (hq : q∈E) : G (f q) ↔ G q := by
    dsimp [G,f]
    rw [link_kernel (pr q hq).one_lt]
  obtain ⟨xl,xr⟩ := restricted_boundary E f (fun q => G q = true) inv
  have inj : Set.InjOn f X := by
    intro a ha b hb eq
    dsimp [f] at eq
    have pa := (pr a (mem_filter.mp ha).1).two_le
    have pb := (pr b (mem_filter.mp hb).1).two_le
    omega
  have cut := shift_of_edge_bound X f v K inj
    (fun q hq => link_height (pr q (mem_filter.mp hq).1).one_lt)
    ((Finset.card_filter_le ..).trans cap) j
  dsimp only [X] at cut
  rw [xl,xr] at cut
  simpa only [filter_filter] using cut

/-- Bound the starts of nonempty runs, recognized by their composite half-predecessor. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=0 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    (n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors ∧ ¬((q+1)/2).Prime)).card ≤ K

/-- At period sixty, compare only the two surviving endpoint distributions. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=0 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    let G : ℕ → Bool := fun q => decide ((2^60-1).Coprime (∏ i∈range 60,(2^i*ordCompl[2] (q-1)+1)))
    let L : Finset ℕ := n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors ∧ ¬((q+1)/2).Prime)
    let R : Finset ℕ := n.primeFactors.filter (fun q => q%3=1 ∧ ((q+1)/2).Prime ∧ 2*q-1∉n.primeFactors)
    ∀ j : ℕ, (R.filter (fun q : ℕ => G q = true ∧ j+K<(q-1).factorization 2)).card ≤
      (L.filter (fun q : ℕ => G q = true ∧ j<(q-1).factorization 2)).card

/-- Each endpoint criterion also follows from the parent bound. -/
theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2.H1) : H1 ∧ H2 := by
  obtain ⟨K,cap⟩ := parent
  constructor
  · refine ⟨K,?_⟩
    intro n hn rep h5 a ha d61 d31 odd skip allowed zero layers veto
    have bound := cap n hn rep h5 ha d61 d31 odd skip allowed zero layers veto
    rw [← (arithmetic_boundary hn rep).1]
    exact (card_le_card sdiff_subset).trans bound
  · refine ⟨K,?_⟩
    intro n hn rep h5 a ha d61 d31 odd skip allowed zero layers veto
    have bound := cap n hn rep h5 ha d61 d31 odd skip allowed zero layers veto
    let E := n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors)
    have pr (q : ℕ) (hq : q∈E) := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have sh := sieved_necessary E 60 K pr bound
    dsimp only [E] at sh
    rw [(arithmetic_boundary hn rep).1,(arithmetic_boundary hn rep).2] at sh
    exact sh

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2.H1 := by
  rintro ⟨A,starts⟩ ⟨B,shift⟩
  refine ⟨max B (2*60)*A,?_⟩
  intro n hn rep h5 a ha d61 d31 odd skip allowed zero layers veto
  let E := n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors)
  have pr (q : ℕ) (hq : q∈E) := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
  have s := starts n hn rep h5 ha d61 d31 odd skip allowed zero layers veto
  have h := shift n hn rep h5 ha d61 d31 odd skip allowed zero layers veto
  have b := sieved_bound E 60 B (by decide) pr
  dsimp only [E] at b
  rw [(arithmetic_boundary hn rep).1,(arithmetic_boundary hn rep).2] at b
  exact (b h).trans (Nat.mul_le_mul_left _ s)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2_H1_R1
