import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.Fermat

/-! The simple Fermat divisor and each of its suppliers give generators of the
principal units modulo every power of the divisor. Their compatible coordinates
have computable first digits, linked by the unitary-perfect identity. A proper
Fermat factor has a second prime factor of the seed of one of two distinct kinds.

The parent and its lifting and valuation analysis are due to @sobrien032.
The mod-24 and binary-exponent reductions are due to @Narden91 and @DPS0340.
The unitary-perfect product is the identity of Subbarao and Warren. We use
Mathlib's Lucas form for Fermat divisors and its principal-unit order theorem. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

/-- A component whose successor carries exactly one copy of z generates the
whole group of principal units at every positive precision. -/
lemma normalized_order {z u : ℕ} (pz : z.Prime) (z2 : z ≠ 2)
    (simple : (u+1).factorization z=1) (h : ℕ) :
    orderOf (-(u : ZMod (z^(h+1)))) = z^h := by
  have dz := (pz.dvd_iff_one_le_factorization (Nat.succ_ne_zero u)).mpr simple.ge
  obtain ⟨l,hl⟩ := dz
  change u+1=z*l at hl
  have zl : ¬z ∣ l := by
    intro k
    have d : z^2 ∣ u+1 := by rw [hl,pow_two]; exact Nat.mul_dvd_mul_left z k
    have v := (pz.pow_dvd_iff_le_factorization (Nat.succ_ne_zero u)).mp d
    change 2 ≤ (u+1).factorization z at v
    omega
  have ord := ZMod.orderOf_one_add_mul_prime pz z2 (-(l:ℤ)) (by rw [dvd_neg]; exact_mod_cast zl) h
  have cast : (u:ZMod (z^(h+1))) + 1 = z * l := by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod (z^(h+1))) hl
  convert ord using 2
  push_cast
  linear_combination -cast

/-- In a finite cyclic group elements of equal order have unique power
coordinates with respect to one another. -/
lemma common_coordinate {G : Type*} [CommGroup G] [Fintype G] [IsCyclic G]
    {x y : G} {m : ℕ} (mx : orderOf x=m) (my : orderOf y=m) :
    ∃ j < m, m.Coprime j ∧ x^j=y ∧ ∀ i < m, x^i=y → i=j := by
  classical
  have pos : 0 < m := mx ▸ orderOf_pos x
  let B := (range m).image (fun j => x^j)
  let T := univ.filter (fun g : G => g^m=1)
  have powers (i j : ℕ) (hi : i < m) (hj : j < m) (eq : x^i=x^j) : i=j :=
    (IsPrimitiveRoot.iff_orderOf.mpr mx).pow_inj hi hj eq
  have sub : B ⊆ T := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨mem_univ _,by rw [← pow_mul,Nat.mul_comm,pow_mul,←mx,pow_orderOf_eq_one,one_pow]⟩
  have size : B.card=m := by
    dsimp [B]
    rw [card_image_of_injOn,card_range]
    intro i hi j hj eq
    exact powers _ _ (mem_range.mp hi) (mem_range.mp hj) eq
  have same : B=T := eq_of_subset_of_card_le sub (size ▸ IsCyclic.card_pow_eq_one_le pos)
  have yB : y∈B := same ▸ mem_filter.mpr ⟨mem_univ _,my ▸ pow_orderOf_eq_one y⟩
  obtain ⟨j,hj,hxy⟩ := mem_image.mp yB
  have gcd : m.Coprime j := by
    have h := orderOf_pow (n:=j) x
    rw [hxy,mx,my] at h
    have dg := Nat.gcd_dvd_left m j
    have mp := Nat.div_mul_cancel dg
    rw [← h] at mp
    exact Nat.eq_one_of_dvd_one (by
      have hh : m * (m.gcd j) = m * 1 := by simpa using mp
      rw [Nat.mul_left_cancel pos hh])
  exact ⟨j,mem_range.mp hj,gcd,hxy,fun i hi eq => powers _ _ hi (mem_range.mp hj) (eq.trans hxy.symm)⟩

lemma unit_coordinate {z u v : ℕ} (pz : z.Prime) (z2 : z≠2)
    (su : (u+1).factorization z=1) (sv : (v+1).factorization z=1) (h : ℕ) :
    ∃ j < z^h, (z^h).Coprime j ∧ (-(u:ZMod (z^(h+1))))^j = -(v:ZMod (z^(h+1))) ∧
      ∀ i < z^h, (-(u:ZMod (z^(h+1))))^i = -(v:ZMod (z^(h+1))) → i=j := by
  let m := z^(h+1)
  let : NeZero m := ⟨pow_ne_zero _ pz.ne_zero⟩
  let : IsCyclic (ZMod m)ˣ := ZMod.isCyclic_units_of_prime_pow z pz z2 _
  have unit (t : ℕ) (ht : (t+1).factorization z=1) : IsUnit (-(t:ZMod m)) := by
    apply IsUnit.neg
    apply (ZMod.isUnit_iff_coprime _ _).mpr
    apply Nat.Coprime.pow_right
    refine (pz.coprime_iff_not_dvd.mpr ?_).symm
    intro dt
    exact pz.not_dvd_one ((Nat.dvd_add_right dt).mp ((pz.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mpr ht.ge))
  let x := (unit u su).unit
  let y := (unit v sv).unit
  have ord (t : ℕ) (ht : (t+1).factorization z=1) : orderOf (unit t ht).unit=z^h := by
    rw [← orderOf_injective _ Units.coeHom_injective (unit t ht).unit, Units.coeHom_apply,IsUnit.unit_spec]
    exact normalized_order pz z2 ht h
  obtain ⟨j,hj,copr,xy,unique⟩ := common_coordinate (x:=x) (y:=y) (ord _ su) (ord _ sv)
  refine ⟨j,hj,copr,?_,fun i hi eq => unique i hi (Units.ext ?_)⟩
  · have eq := congrArg (fun a : (ZMod m)ˣ => (a:ZMod m)) xy
    simpa [x,y,Units.val_pow_eq_pow_val] using eq
  · simpa [x,y,Units.val_pow_eq_pow_val] using eq
/-- The unit coordinates form a single compatible system across precisions. -/
theorem compatible_coordinates {z u v : ℕ} (pz : z.Prime) (z2 : z ≠ 2)
    (su : (u+1).factorization z=1) (sv : (v+1).factorization z=1) :
    ∃ j : ℕ → ℕ, ∀ h, j h < z^h ∧ (z^h).Coprime (j h) ∧
      (-(u:ZMod (z^(h+1))))^(j h) = -(v:ZMod (z^(h+1))) ∧
      j (h+1) % z^h = j h := by
  choose j bounds copr power unique using unit_coordinate pz z2 su sv
  refine ⟨j,fun h => ⟨bounds h,copr h,power h,?_⟩⟩
  apply unique h _ (Nat.mod_lt _ (pow_pos pz.pos _))
  rw [← normalized_order pz z2 su h,pow_mod_orderOf]
  let f := ZMod.castHom (pow_dvd_pow z (show h+1 ≤ h+1+1 by omega)) (ZMod (z^(h+1)))
  have e := congrArg f (power (h+1))
  simpa only [map_neg,map_natCast,map_pow] using e

/-- Exact short ledger makes each contributing edge have valuation one. -/
theorem exact_on_support {P R : Finset ℕ} {w : ℕ → ℕ} (sub : R ⊆ P)
    (lower : ∀ q ∈ R, 0 < w q) (budget : ∑ q ∈ P, w q=R.card) :
    ∀ p ∈ R, w p=1 := by
  classical
  intro p hp
  have sub' : R.erase p ⊆ P.erase p := by
    intro a ha
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1,sub (mem_erase.mp ha).2⟩
  have c : (R.erase p).card ≤ ∑ q ∈ P.erase p,w q := by
    calc
      _ = ∑ _ ∈ R.erase p,1 := by simp
      _ ≤ ∑ q ∈ R.erase p,w q := sum_le_sum fun q hq => lower q (mem_of_mem_erase hq)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub' fun _ _ _ => Nat.zero_le _
  have bal := sum_erase_add P w (sub hp)
  have card := card_erase_add_one hp
  have wp := lower p hp
  omega

lemma fermat_shape {a z : ℕ} (pure : a=2^a.factorization 2) (large : 64 ≤ a)
    (pz : z.Prime) (dv : z ∣ 2^a+1) : 4*a ∣ z-1 := by
  let t := a.factorization 2
  have high : 1 < t := by
    by_contra! small
    have le : 2^t ≤ 2^1 := Nat.pow_le_pow_right (by decide) small
    change a=2^t at pure
    omega
  have d : z ∣ Nat.fermatNumber t := by change z ∣ 2^(2^t)+1; rwa [← pure]
  obtain ⟨k,eq⟩ := Nat.fermat_primeFactors_one_lt t z high pz d
  refine ⟨k,?_⟩
  rw [eq,Nat.add_sub_cancel,pow_add,← pure]
  ring
/-- First digit of the elevated coordinate is the quotient of the two
incoming successor co-factors modulo z. -/
theorem first_digit {z u v j : ℕ} (pz : z.Prime) (du : z ∣ u+1) (dv : z ∣ v+1)
    (coord : (-(u:ZMod (z^2)))^j = -(v:ZMod (z^2))) :
    j*((u+1)/z) ≡ (v+1)/z [MOD z] := by
  let A := (u+1)/z
  let B := (v+1)/z
  have exactA : z*A=u+1 := Nat.mul_div_cancel' du
  have exactB : z*B=v+1 := Nat.mul_div_cancel' dv
  have ca : (z:ZMod (z^2))*A=u+1 := by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod (z^2)) exactA
  have cb : (z:ZMod (z^2))*B=v+1 := by simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] using congrArg (Nat.cast : ℕ → ZMod (z^2)) exactB
  have nil : (z:ZMod (z^2))^2=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have powers (i : ℕ) : (1-(z:ZMod (z^2))*A)^i=1-z*(i*A) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ (1-(z:ZMod (z^2))*A),ih,Nat.cast_succ]
      linear_combination (i*A^2)*nil
  have q := powers j
  rw [show 1-(z:ZMod (z^2))*A = -u by linear_combination -ca,coord] at q
  apply Nat.ModEq.mul_left_cancel' pz.ne_zero
  rw [← pow_two]
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  change (z:ZMod (z^2))*((j:ZMod (z^2))*A) = z*B
  linear_combination q-cb

/-- Only the residue of each discrete logarithm is needed in the global
unitary product ledger after the exact incoming power of z is cancelled. -/
theorem cofactor_product {P R : Finset ℕ} (hR : R ⊆ P) {z b n : ℕ}
    {F j : ℕ → ℕ} (pn : z.Prime) (dz : z ∣ b+1)
    (donor : ∀ p ∈ R, z ∣ F p)
    (digit : ∀ p ∈ R, j p*((b+1)/z) ≡ F p/z [MOD z])
    (balance : (b+1)*(∏ p ∈ P,F p)=2*n) :
    ((b+1)/z)^(R.card+1) * (∏ p ∈ R,j p) * (∏ p ∈ P \ R,F p)
      ≡ 2*n/z^(R.card+1) [MOD z] := by
  classical
  let C := (b+1)/z
  have sep := prod_sdiff (f:=F) hR
  have part : (∏ p ∈ R,F p)=z^R.card*(∏ p ∈ R,F p/z) := by
    calc
      _ = ∏ p ∈ R,z*(F p/z) := prod_congr rfl fun p hp => (Nat.mul_div_cancel' (donor p hp)).symm
      _ = _ := by rw [prod_mul_distrib]; simp
  have ledger : z^(R.card+1)*(C*(∏ p ∈ R,F p/z)*(∏ p ∈ P \ R,F p))=2*n := by
    rw [← balance,← sep,part,pow_succ,← Nat.mul_div_cancel' dz]
    dsimp [C]
    ring
  rw [← ledger,Nat.mul_div_cancel_left _ (pow_pos pn.pos _)]
  apply Nat.ModEq.mul_right
  change C^(R.card+1)*(∏ p ∈ R,j p) ≡ C*(∏ p ∈ R,F p/z) [MOD z]
  have same : (∏ p ∈ R,j p*C) ≡ ∏ p ∈ R,F p/z [MOD z] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    apply prod_congr rfl
    intro p hp
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (digit p hp)
  have h := same.mul_left C
  simp only [prod_mul_distrib,prod_const] at h
  convert h using 1
  rw [pow_succ]; ring

theorem fermat_supplier_coordinates {n a z : ℕ} {S : Finset ℕ}
    (up : Erdos1052.IsUnitaryPerfect n) (ha : a=padicValNat 2 n) (large : 64≤a)
    (pure : ordCompl[2] a=1) (sp : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n)
    (pz : z.Prime) (z2 : z≠2) (seed : (2^a+1).factorization z=1)
    (sum : n.factorization z = 1+∑ p∈n.primeFactors.erase 2,(1+p^n.factorization p).factorization z) :
    let P := n.primeFactors.erase 2
    let F := fun p : ℕ => 1+p^n.factorization p
    let R := S.filter (fun p => z ∣ F p)
    n.factorization z=1+R.card →
      4*a ∣ z-1 ∧ ∃ j : ℕ → ℕ → ℕ,
        (∀ p ∈ R, ∀ h, j p h < z^h ∧ (z^h).Coprime (j p h) ∧
          (-(2^a:ℕ):ZMod (z^(h+1)))^(j p h) = -((p^n.factorization p:ℕ):ZMod (z^(h+1))) ∧
          j p (h+1) % z^h = j p h) ∧
        (∀ p ∈ R, j p 1*((2^a+1)/z) ≡ F p/z [MOD z]) ∧
        ((2^a+1)/z)^(n.factorization z) * (∏ p ∈ R,j p 1) * (∏ p ∈ P \ R,F p)
          ≡ 2*n/z^(n.factorization z) [MOD z] := by
  intro P F R val
  have nz := up.2.ne'
  have sz : z ∣ 2^a+1 := (pz.dvd_iff_one_le_factorization (by positivity)).mpr seed.ge
  have shape := fermat_shape (LTS1052S4E.power_two_exponent pure) large pz sz
  have sub : R ⊆ P := by
    intro p hp
    obtain ⟨pp,p2,pn⟩ := (sp p).mp (mem_filter.mp hp).1
    exact mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans pn,nz⟩⟩
  have sum' : ∑ p ∈ P,(F p).factorization z=R.card := by
    change n.factorization z = 1+∑ p∈P,(F p).factorization z at sum
    omega
  have one := exact_on_support sub (w:=fun p => (F p).factorization z)
    (fun p hp => (pz.dvd_iff_one_le_factorization (by dsimp [F]; positivity)).mp (mem_filter.mp hp).2) sum'
  have points (p : ℕ) (hp : p∈R) :
      ∃ j : ℕ → ℕ, ∀ h, j h < z^h ∧ (z^h).Coprime (j h) ∧
        (-((2^a:ℕ):ZMod (z^(h+1))))^(j h) = -((p^n.factorization p:ℕ):ZMod (z^(h+1))) ∧
        j (h+1) % z^h=j h := by
    apply compatible_coordinates pz z2 seed
    simpa only [F,Nat.add_comm 1] using one p hp
  classical
  let j (p : ℕ) : ℕ → ℕ := if hp : p∈R then (points p hp).choose else fun _ => 0
  have coords (p : ℕ) (hp : p∈R) := (points p hp).choose_spec
  have digits (p : ℕ) (hp : p ∈ R) : j p 1*((2^a+1)/z) ≡ F p/z [MOD z] := by
    have c := (coords p hp 1).2.2.1
    rw [show F p=p^n.factorization p+1 by dsimp [F]; omega]
    apply first_digit pz sz (by simpa [F,Nat.add_comm] using (mem_filter.mp hp).2)
    simpa only [j,dif_pos hp] using c
  refine ⟨shape,j,fun p hp => by simpa only [j,dif_pos hp] using coords p hp,digits,?_⟩
  rw [val,Nat.add_comm 1]
  apply cofactor_product sub pz sz (fun p hp => (mem_filter.mp hp).2) digits
  · have fact : n.factorization 2=a := by rw [Nat.factorization_def n Nat.prime_two,←ha]
    have twoN := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0),nz⟩
    have perfect := (sum_udiv_eq_prod nz).symm.trans (sum_udiv_of_isUnitaryPerfect up).2
    have pop := Finset.mul_prod_erase n.primeFactors F twoN
    change F 2 * (∏ p ∈ P,F p) = _ at pop
    change (2^a+1)*(∏ p ∈ P,F p)=2*n
    rw [show 2^a+1=F 2 by simp [F,fact,Nat.add_comm],pop]
    exact perfect

lemma simple_three_collision {n p q : ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (e3 : n.factorization 3=1) (ps : n.factorization p=1) (qs : n.factorization q=1)
    (p3 : p%3=2) (q3 : q%3=2) (ne : p≠q) : False := by
  let F := fun t : ℕ => 1+t^n.factorization t
  have full : (∏ t ∈ n.primeFactors,F t)=2*n :=
    (sum_udiv_eq_prod up.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect up).2
  have hp : p ∈ n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff,ps]; decide
  have hq : q ∈ n.primeFactors := by rw [← Nat.support_factorization,Finsupp.mem_support_iff,qs]; decide
  have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hp hq
  have nine : 3^2 ∣ 2*n := by
    rw [← full]
    apply dvd_trans _ (prod_dvd_prod_of_subset {p,q} _ F sub)
    simp only [prod_insert (by simpa using ne : p ∉ ({q}:Finset ℕ)),prod_singleton,F,ps,qs,pow_one,pow_two]
    exact Nat.mul_dvd_mul (by omega) (by omega)
  have high := (Nat.prime_three.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) up.2.ne')).mp nine
  rw [Nat.factorization_mul (by decide) up.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),e3] at high
  omega

/-- A Fermat prime divisor whose predecessor is a power of two must be the
entire Fermat number. -/
lemma full_of_binary_pred {a z : ℕ} (pure : a=2^a.factorization 2)
    (pz : z.Prime) (z2 : z≠2) (div : z ∣ 2^a+1)
    (binary : ∃ s : ℕ, z = 2^s+1) : z=2^a+1 := by
  obtain ⟨s,hs⟩ := binary
  let : Fact z.Prime := ⟨pz⟩
  let : Fact (2<z) := ⟨lt_of_le_of_ne pz.two_le z2.symm⟩
  have neg (r : ℕ) (hr : z ∣ 2^r+1) : (2:ZMod z)^r = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hr
    push_cast at eq
    exact eq_neg_of_add_eq_zero_left eq
  have oa : orderOf (2:ZMod z)=2*a := by
    let t := a.factorization 2
    change a=2^t at pure
    have x := neg a div
    rw [pure] at x ⊢
    rw [← pow_succ']
    apply orderOf_eq_prime_pow
    · rw [x]; exact ZMod.neg_one_ne_one
    · rw [pow_succ,pow_mul,x,neg_one_sq]
  have ns := neg s (by rw [hs])
  have ds : 2*a ∣ 2*s := oa ▸ orderOf_dvd_of_pow_eq_one (by rw [Nat.mul_comm,pow_mul,ns,neg_one_sq])
  have sp : 0<s := by by_contra! zero; simp [Nat.eq_zero_of_le_zero zero] at hs; omega
  have as := Nat.le_of_dvd (by omega : 0<2*s) ds
  have low := Nat.le_of_dvd (by positivity : 0<2^a+1) div
  have exp : s≤a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
  have : s=a := by omega
  rwa [this] at hs

lemma complement {n a z : ℕ} {S : Finset ℕ} (up : Erdos1052.IsUnitaryPerfect n)
    (ha : a=padicValNat 2 n) (large : 64 ≤ a) (pure : ordCompl[2] a=1)
    (sp : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (e3 : n.factorization 3=1)
    (pz : z.Prime) (zmod : z%24=17) (seed : (2^a+1).factorization z=1)
    (proper : z≠2^a+1) :
    let C := (2^a+1)/z
    12*a ∣ C-1 ∧ ¬(∃ s : ℕ, z=2^s+1) ∧ ∃ q : ℕ, q.Prime ∧ q ∣ C ∧
      q≠z ∧ 4*a ∣ q-1 ∧ (12*a ∣ q-1 ∨ (q%3=2 ∧ q∈S)) := by
  intro C
  have ap := LTS1052S4E.power_two_exponent pure
  let t := a.factorization 2
  change a=2^t at ap
  have z2 : z≠2 := by omega
  have dz : z ∣ 2^a+1 := (pz.dvd_iff_one_le_factorization (by positivity)).mpr seed.ge
  have Cfactor : z*C=2^a+1 := Nat.mul_div_cancel' dz
  have cp : 1<C := by
    by_contra! h
    interval_cases C <;> simp_all
  have nd : ¬z ∣ C := by
    intro h
    have sq : z^2 ∣ 2^a+1 := by rw [← Cfactor,pow_two]; exact Nat.mul_dvd_mul_left z h
    have bad := (pz.pow_dvd_iff_le_factorization (by positivity)).mp sq
    omega
  have ht : 2≤t := by
    by_contra! h
    have l : 2^t≤2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have t2 : t+2≤a := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' ht
    rw [ap,hk,pow_add]; have := k.lt_two_pow_self; norm_num; omega
  have fd : 4*a ∣ 2^a := by
    calc 4*a = 2^(2+t) := by rw [pow_add,← ap]; norm_num
      _ ∣ _ := pow_dvd_pow _ (by omega)
  have zm := fermat_shape ap large pz dz
  have C4 : 4*a ∣ C-1 := by
    have zm' : z ≡ 1 [MOD 4*a] := ((Nat.modEq_iff_dvd' pz.one_le).mpr zm).symm
    have pm := zm'.mul_right C
    rw [Cfactor,one_mul] at pm
    have fm := (Nat.modEq_zero_iff_dvd.mpr fd).add_right 1
    apply (Nat.modEq_iff_dvd' (by omega : 1≤C)).mp
    exact fm.symm.trans pm
  have az : 2 ∣ a := ap ▸ dvd_pow_self 2 (by omega : t≠0)
  have one3 : 2^a ≡ 1 [MOD 3] := by
    obtain ⟨l,hl⟩ := az
    rw [hl,pow_mul]
    exact (by simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow l)
  have c3 : C%3=1 := by
    have e := congrArg (·%3) Cfactor
    rw [Nat.mul_mod,Nat.add_mod] at e
    change 2^a%3=1%3 at one3
    have zz : z%3=2 := by omega
    rw [zz,one3] at e
    omega
  have cop : (4*a).Coprime 3 := by
    rw [ap]
    exact Nat.Coprime.mul_left (by decide) (Nat.Coprime.pow_left _ (by decide))
  have comb (x : ℕ) (hx : 4*a ∣ x) (h3 : 3 ∣ x) : 12*a ∣ x := by
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using (cop.mul_dvd_of_dvd_of_dvd hx h3)
  refine ⟨comb _ C4 (by omega),fun h => proper (full_of_binary_pred ap pz z2 dz h),?_⟩
  have f2 : n.factorization 2=a := by rw [Nat.factorization_def n Nat.prime_two,←ha]
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega),up.2.ne'⟩
  have all : 2^a+1 ∣ 2*n := by
    have full := (sum_udiv_eq_prod up.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect up).2
    rw [← full]
    simpa [f2,Nat.add_comm] using dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) two
  have csmall (p : ℕ) (pp : p.Prime) (pc : p ∣ C) :
      p≠z ∧ p≠2 ∧ p ∣ n ∧ 4*a ∣ p-1 ∧ (p%3=1 ∨ p%3=2) := by
    have pf : p ∣ 2^a+1 := pc.trans (Cfactor ▸ dvd_mul_left C z)
    have shape := fermat_shape ap large pp pf
    have big := Nat.le_of_dvd (show 0<p-1 by have := pp.one_lt; omega) shape
    have p2 : p≠2 := by omega
    have p3 : p≠3 := by omega
    have cop3 : p%3≠0 := fun (h : p%3=0) => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero h)).symm
    exact ⟨fun e => nd (e ▸ pc),p2,(pp.dvd_mul.mp (pf.trans all)).resolve_left
      (fun k => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp k)),shape,by omega⟩
  have simple (p : ℕ) (pp : p.Prime) (p2 : p≠2) (pn : p ∣ n) (ps : p∉S) : n.factorization p=1 := by
    have high := pp.factorization_pos_of_dvd up.2.ne' pn
    have low : ¬ 2≤n.factorization p := fun h => ps ((sp p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization up.2.ne').mpr h⟩)
    omega
  by_contra! fail
  have simple2 (p : ℕ) (pp : p.Prime) (pc : p ∣ C) : p%3=2 ∧ n.factorization p=1 := by
    obtain ⟨ne,p2,pn,shape,mod3⟩ := csmall p pp pc
    have f := fail p pp pc ne shape
    rcases mod3 with h|h
    · exact (f.1 (comb _ shape (by omega))).elim
    · exact ⟨h,simple _ pp p2 pn (f.2 h)⟩
  obtain ⟨p,pp,pc⟩ := Nat.exists_prime_and_dvd (by omega : C≠1)
  obtain ⟨p3,ps⟩ := simple2 p pp pc
  let D := C/p
  have dprod : p*D=C := Nat.mul_div_cancel' pc
  have ndp : D≠1 := by intro h; rw [h,mul_one] at dprod; omega
  obtain ⟨q,qp,qd⟩ := Nat.exists_prime_and_dvd ndp
  have qc : q ∣ C := qd.trans (dprod ▸ dvd_mul_left D p)
  obtain ⟨q3,qs⟩ := simple2 q qp qc
  apply simple_three_collision up e3 ps qs p3 q3
  intro eq
  have sq : p^2 ∣ C := by rw [← dprod,pow_two]; exact Nat.mul_dvd_mul_left p (eq ▸ qd)
  have high := (pp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) up.2.ne')).mp
    (sq.trans ((Cfactor ▸ dvd_mul_left C z).trans all))
  have p2 := (csmall p pp pc).2.1
  rw [Nat.factorization_mul (by decide) up.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)),ps] at high
  omega

/-- The binary successor is itself prime and its normalized cofactor is one. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
  (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
  (∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
  let a := padicValNat 2 n
  let P := n.primeFactors.erase 2
  let e := n.factorization
  let F := fun p : ℕ => 1+p^e p
  64≤a → ordCompl[2] a=1 → e 3=1 → a+1=∑ p∈P,(F p).factorization 2 →
  ∀ z∈S, z.Prime → z%24=17 → 4*a ∣ z-1 → Even (e z) →
  e z=1+∑ p∈P,(F p).factorization z → (2^a+1).factorization z=1 →
  let R := S.filter (fun p => z ∣ F p)
  R.Nonempty → z∉R → e z=1+R.card → e z≤S.card →
  ∀ j : ℕ → ℕ → ℕ, (∀ p∈R, ∀ h, j p h < z^h ∧ (z^h).Coprime (j p h) ∧
    (-((2^a:ℕ):ZMod (z^(h+1))))^(j p h) = -((p^e p:ℕ):ZMod (z^(h+1))) ∧
    j p (h+1)%z^h=j p h) →
  z=2^a+1 → (∀ p∈R, j p 1 ≡ F p/z [MOD z]) →
  (∏ p∈R,j p 1)*(∏ p∈P \ R,F p) ≡ 2*n/z^(e z) [MOD z] → a≤A

/-- The complementary factor has a prime congruent to one modulo twelve times the binary exponent. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
  (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
  (∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
  let a := padicValNat 2 n
  let P := n.primeFactors.erase 2
  let e := n.factorization
  let F := fun p : ℕ => 1+p^e p
  64≤a → ordCompl[2] a=1 → e 3=1 → a+1=∑ p∈P,(F p).factorization 2 →
  ∀ z∈S, z.Prime → z%24=17 → 4*a ∣ z-1 → Even (e z) →
  e z=1+∑ p∈P,(F p).factorization z → (2^a+1).factorization z=1 →
  let R := S.filter (fun p => z ∣ F p)
  R.Nonempty → z∉R → e z=1+R.card → e z≤S.card →
  ∀ j : ℕ → ℕ → ℕ, (∀ p∈R, ∀ h, j p h < z^h ∧ (z^h).Coprime (j p h) ∧
    (-((2^a:ℕ):ZMod (z^(h+1))))^(j p h) = -((p^e p:ℕ):ZMod (z^(h+1))) ∧
    j p (h+1)%z^h=j p h) →
  let C := (2^a+1)/z
  (∀ p∈R, j p 1*C ≡ F p/z [MOD z]) →
  C^(e z)*(∏ p∈R,j p 1)*(∏ p∈P \ R,F p) ≡ 2*n/z^(e z) [MOD z] →
  z≠2^a+1 → 12*a ∣ C-1 → (¬ ∃ t : ℕ, z=2^t+1) →
  ∀ q : ℕ, q.Prime → q ∣ C → q≠z → 12*a ∣ q-1 → a≤A

/-- The complementary factor has a second repeated prime congruent to two modulo three. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) →
  (∀ r∈S, 6299+2101*S.card≤4*r ∧ 2100≤r) →
  (∏ r∈S, (((r:ℚ)+1)/((r:ℚ)-2-(S.card:ℚ)))) ≤ 2101/2097 →
  let a := padicValNat 2 n
  let P := n.primeFactors.erase 2
  let e := n.factorization
  let F := fun p : ℕ => 1+p^e p
  64≤a → ordCompl[2] a=1 → e 3=1 → a+1=∑ p∈P,(F p).factorization 2 →
  ∀ z∈S, z.Prime → z%24=17 → 4*a ∣ z-1 → Even (e z) →
  e z=1+∑ p∈P,(F p).factorization z → (2^a+1).factorization z=1 →
  let R := S.filter (fun p => z ∣ F p)
  R.Nonempty → z∉R → e z=1+R.card → e z≤S.card →
  ∀ j : ℕ → ℕ → ℕ, (∀ p∈R, ∀ h, j p h < z^h ∧ (z^h).Coprime (j p h) ∧
    (-((2^a:ℕ):ZMod (z^(h+1))))^(j p h) = -((p^e p:ℕ):ZMod (z^(h+1))) ∧
    j p (h+1)%z^h=j p h) →
  let C := (2^a+1)/z
  (∀ p∈R, j p 1*C ≡ F p/z [MOD z]) →
  C^(e z)*(∏ p∈R,j p 1)*(∏ p∈P \ R,F p) ≡ 2*n/z^(e z) [MOD z] →
  z≠2^a+1 → 12*a ∣ C-1 → (¬ ∃ t : ℕ, z=2^t+1) →
  ∀ q : ℕ, q.Prime → q ∣ C → q≠z → 4*a ∣ q-1 → q%3=2 → q∈S → a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨D,hD⟩
  refine ⟨max A (max B D),?_⟩
  intro n up _ S sp _ weight a F _ _ pure e3 wall large floor z zs pz big mod3 _ _ even _ _ ledger seed R _ active znot _ _ _ val _ small
  obtain ⟨shape,j,coords,digits,prod⟩ := fermat_supplier_coordinates up rfl large pure sp pz (by omega) seed ledger val
  have useA := hA n up S sp floor weight large pure e3 wall z zs pz mod3 shape even ledger seed active znot val small j coords
  by_cases full : z=2^a+1
  · have one : (2^a+1)/z=1 := by rw [← full,Nat.div_self pz.pos]
    have digs (p : ℕ) (hp : p∈R) := digits p hp
    change (2^(padicValNat 2 n)+1)/z=1 at one
    simp only [one,mul_one] at digs
    simp only [one,one_pow,one_mul] at prod
    exact (useA full digs prod).trans (le_max_left _ _)
  · obtain ⟨cc,nb,q,qp,qd,qz,qs,hq⟩ := complement up rfl large pure sp e3 pz mod3 seed full
    rcases hq with h|⟨hm,ins⟩
    · have bound := hB n up S sp floor weight large pure e3 wall z zs pz mod3 shape even ledger seed active znot val small j coords
        digits prod full cc nb q qp qd qz h
      exact bound.trans ((le_max_left B D).trans (le_max_right A _))
    · have bound := hD n up S sp floor weight large pure e3 wall z zs pz mod3 shape even ledger seed active znot val small j coords
        digits prod full cc nb q qp qd qz qs hm ins
      exact bound.trans ((le_max_right B D).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2_H3_R1_H2_R1_H2_R1
