import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1
import Mathlib

/-!
# Mersenne siblings and binary path corrections

The source trichotomy is due to DPS0340 in reduction 49225. The logarithmic bound and the cost in powers of two are noted by defvs in desk note 276713.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1_H3_R1
open Finset

/-- Bound the prime factors simultaneously inherited by the exponent a and the binary order. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      ∀ p ∈ S,
        let C := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
        let T := 3+c+C
        let K := (Finset.Icc (T+1) (1+p).bitIndices.length).filter (fun k => k.Prime ∧
          (mersenne k).Prime ∧ mersenne k∣1+p)
        let M := ∏ k ∈ K,mersenne k
        let O := orderOf (2:ZMod M)
        C<p → K.Nonempty → M∣1+p → O=∏k∈K,k → T < a.primeFactors.card →
          (Nat.gcd O a).primeFactors.card≤L

/-- Bound the odd prime factors of the single signed path order in the complementary case. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2 ^ a + 1 ∣ c * ∏ p ∈ S, p →
      (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q →
      (∀ r ∈ S, r ∣ 2 ^ a + 1 ∨ r ∣ (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) ∨
        ∃ p ∈ S, r < p ∧ r ∣ 1 + p) →
      ∀ p ∈ S,
        let C := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
        let T := 3+c+C
        let K := (Finset.Icc (T+1) (1+p).bitIndices.length).filter (fun k => k.Prime ∧
          (mersenne k).Prime ∧ mersenne k∣1+p)
        let M := ∏ k ∈ K,mersenne k
        let O := orderOf (2:ZMod M)
        C<p → K.Nonempty → M∣1+p → O=∏k∈K,k → ¬O∣a →
        ∀ A B : ℕ,B<A → A*p=2^a+1+B → A*(p-1)<2^a+1 →
        let D := 1+A+B
        M∣2^a+D → (¬∃ j : ℕ,D=2^j) →
        (∀k∈K,k≤D.bitIndices.length+1 ∧ mersenne k≤2*D+1 ∧
          (k∣a → mersenne k∣D+1) ∧ (¬k∣a → orderOf (D:ZMod (mersenne k))=2*k)) →
        ((orderOf (D:ZMod M)).primeFactors.erase 2).card≤L

/-- Collapse a strictly increasing supply chain, retaining its multiplier and additive loss. -/
lemma trace {S : Finset ℕ} {F C u : ℕ} (fp : 0<F) (cp : 0<C)
    (bound : S⊆Finset.Icc 3 u) (source : ∀p∈S,p∣F ∨ p∣C ∨ ∃r∈S,p<r ∧ p∣1+r)
    (p : ℕ) (hp : p∈S) :
    p≤C ∨ ∃A B : ℕ, B<A ∧ A*p=F+B := by
  have go (j : ℕ) (p : ℕ) (hp : p∈S) (rank : u-p=j) :
      p≤C ∨ ∃A B : ℕ,B<A ∧ A*p=F+B := by
    induction j using Nat.strong_induction_on generalizing p with
    | h j ih =>
      rcases source p hp with seed|fixed|⟨r,hr,up,k,step⟩
      · obtain ⟨k,hk⟩ := seed
        right; exact ⟨k,0,by have positive : 0<p*k := hk ▸ fp; exact Nat.pos_of_mul_pos_left positive,
          by rw [hk,Nat.add_zero,Nat.mul_comm]⟩
      · exact Or.inl (Nat.le_of_dvd cp fixed)
      · have ru := (Finset.mem_Icc.mp (bound hr)).2
        have kbig : 2≤k := by
          by_contra! small
          rcases (by omega : k=0 ∨ k=1) with rfl|rfl <;> simp_all
          omega
        rcases ih (u-r) (by omega) r hr rfl with low|⟨A,B,l,eq⟩
        · exact Or.inl (by omega)
        right
        refine ⟨A*k,B+A,by nlinarith [Nat.mul_le_mul_left A kbig],?_⟩
        calc
          A*k*p = A*(p*k) := by ring
          _ = A*(1+r) := by rw [step]
          _ = F+(B+A) := by nlinarith
  exact go _ p hp rfl

/-- Divisibility of the path correction and of the parent by the same Mersenne child. -/
lemma correction {q a p A B : ℕ} (edge : q∣1+p) (eq : A*p=2^a+1+B) :
    q∣2^a+(1+A+B) := by
  have h := dvd_mul_of_dvd_right edge A
  rwa [show A*(1+p)=2^a+(1+A+B) by nlinarith] at h

lemma parent_cofactor_bound {p F A B : ℕ} (lo : 1<p) (loss : B<A) (eq : A*p=F+B) :
    A*(p-1)<F := by
  have split : p=p-1+1 := by omega
  have de : A*p=A*(p-1)+A := by conv_lhs => rw [split]; rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Rotation of binary exponents preserves divisibility by a Mersenne modulus. -/
lemma rotation_dvd {k : ℕ} (kp : 0<k) (L : List ℕ)
    (divides : 2^k-1 ∣ (L.map (fun (e : ℕ) => 2^e)).sum) (r : ZMod k) :
    2^k-1 ∣ (L.map (fun (e : ℕ) => 2^(((e:ZMod k)+r).val))).sum := by
  let : NeZero k := ⟨kp.ne'⟩
  let q : ℕ := 2^k-1
  have one : (2:ZMod q)^k=1 := by
    have pos := Nat.two_pow_pos k
    have eq : 2^k=q+1 := by dsimp [q]; omega
    rw [←Nat.cast_ofNat (R:=ZMod q) (n:=2),←Nat.cast_pow,eq,Nat.cast_add,ZMod.natCast_self]; simp
  have term (e : ℕ) : (2:ZMod q)^(((e:ZMod k)+r).val)=(2:ZMod q)^(e+r.val) := by
    have lift : (e:ZMod k)+r=((e+r.val:ℕ):ZMod k) := by rw [Nat.cast_add,ZMod.natCast_zmod_val]
    rw [lift,ZMod.val_natCast,←pow_eq_pow_mod _ one]
  have sums (xs : List ℕ) :
      (((xs.map (fun (e : ℕ) => 2^(((e:ZMod k)+r).val))).sum:ℕ):ZMod q)=
      (((xs.map (fun (e : ℕ) => 2^e)).sum:ℕ):ZMod q)*(2:ZMod q)^r.val := by
    induction xs with
    | nil => simp
    | cons e xs ih =>
      simp only [List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul,ih,term,pow_add]
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  rw [sums,(ZMod.natCast_eq_zero_iff _ q).mpr divides,zero_mul]

/-- Summing the k cyclic rotations counts a full geometric series for each binary token. -/
lemma rotation_sum {k : ℕ} [NeZero k] (kp : 0<k) (L : List ℕ) :
    ∑r : ZMod k,(L.map (fun (e : ℕ) => 2^(((e:ZMod k)+r).val))).sum=L.length*(2^k-1) := by
  have geometric : ∑r : ZMod k,(2:ℕ)^r.val=2^k-1 := by
    have rep : ∑r : ZMod k,(2:ℕ)^r.val=∑r : Fin k,(2:ℕ)^r.val := by
      cases k with
      | zero => omega
      | succ n => rfl
    rw [rep,Fin.sum_univ_eq_sum_range]
    have series (n : ℕ) : ∑i∈Finset.range n,(2:ℕ)^i=2^n-1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih,pow_succ]; have := Nat.two_pow_pos n; omega
    exact series _
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Finset.sum_add_distrib,ih,Nat.succ_mul]
    have rotate := Equiv.sum_comp (Equiv.addLeft (e:ZMod k)) (fun r : ZMod k => (2:ℕ)^r.val)
    change (∑r : ZMod k,(2:ℕ)^(((e:ZMod k)+r).val))=∑r : ZMod k,(2:ℕ)^r.val at rotate
    rw [rotate,geometric,Nat.add_comm]

/-- A positive sum of binary powers divisible by 2^k-1 needs at least k summands. -/
lemma weight_bound {k : ℕ} (kp : 0<k) (L : List ℕ) (non : L≠[])
    (dv : 2^k-1 ∣ (L.map (fun (e : ℕ) => 2^e)).sum) : k≤L.length := by
  let : NeZero k := ⟨kp.ne'⟩
  have each (r : ZMod k) : 2^k-1≤(L.map (fun (e : ℕ) => 2^(((e:ZMod k)+r).val))).sum := by
    apply Nat.le_of_dvd _ (rotation_dvd kp L dv r)
    cases L with
    | nil => contradiction
    | cons e xs => simp only [List.map_cons,List.sum_cons]; positivity
  have count := Finset.sum_le_sum (s:=Finset.univ) (fun r _ => each r)
  rw [rotation_sum kp L] at count
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul] at count
  have hq : 0<2^k-1 := by have := Nat.one_lt_two_pow kp.ne'; omega
  exact Nat.le_of_mul_le_mul_right count hq

/-- Recover the prime exponent directly from the two-adic factorization of a sibling. -/
lemma decode {q : ℕ} (prime : q.Prime) (large : 3<q) (power : ordCompl[2] (1+q)=1) :
    let k := (1+q).factorization 2
    k.Prime ∧ 2<k ∧ 2^k=q+1 ∧ mersenne k=q := by
  intro k
  have h := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  rw [power,Nat.mul_one] at h
  change 2^k=1+q at h
  have m : mersenne k=q := by unfold mersenne; omega
  have pk := Nat.Prime.of_mersenne (m ▸ prime)
  refine ⟨pk,?_,by omega,m⟩
  by_contra! small
  interval_cases k <;> norm_num at h <;> omega

/-- The same correction must contain sufficient binary weight for every sibling exponent. -/
lemma twin_weight {k p a D : ℕ} (kp : 0<k) (edge : 2^k-1∣1+p) (other : 2^k-1∣2^a+D) :
    k ≤ min (1+p).bitIndices.length (D.bitIndices.length+1) := by
  have non : (1+p).bitIndices≠[] := by
    intro empty
    have h := Nat.sum_map_two_pow_bitIndices (1+p)
    rw [empty] at h
    simp at h; omega
  apply le_min
  · apply weight_bound kp _ non; simpa using edge
  · simpa using weight_bound kp (a::D.bitIndices) (by simp) (by simpa using other)

/-- The common correction is negative a power of two modulo every sibling. -/
lemma sectors {q k a D : ℕ} (qprime : q.Prime) (qlarge : 3<q) (kprime : k.Prime)
    (klarge : 2<k) (power : 2^k=q+1) (dvd : q∣2^a+D) :
    (k∣a → q∣D+1) ∧ (¬k∣a → orderOf (D:ZMod q)=2*k) ∧ q≤2*D+1 := by
  let : Fact q.Prime := ⟨qprime⟩
  let : Fact k.Prime := ⟨kprime⟩
  have one : (2:ZMod q)^k=1 := by
    rw [←Nat.cast_ofNat (R:=ZMod q) (n:=2),←Nat.cast_pow,power,Nat.cast_add,ZMod.natCast_self]; simp
  have two_ne : (2:ZMod q)≠1 := by
    intro eq
    have h := congrArg ZMod.val eq
    have val : ((2:ℕ):ZMod q).val=2 := ZMod.val_natCast_of_lt (by omega)
    change (2:ZMod q).val=2 at val
    rw [val,ZMod.val_one'' (by omega)] at h
    omega
  have ord : orderOf (2:ZMod q)=k := orderOf_eq_prime one two_ne
  have zero := (ZMod.natCast_eq_zero_iff _ q).mpr dvd
  push_cast at zero
  have neg : (D:ZMod q)=(-1)*(2:ZMod q)^a := by linear_combination zero
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t,rfl⟩
    rw [pow_mul,one,one_pow] at zero
    apply (ZMod.natCast_eq_zero_iff _ q).mp
    push_cast; linear_combination zero
  · intro no
    have cop := kprime.coprime_iff_not_dvd.mpr no
    have ap : a≠0 := fun eq => no (eq ▸ dvd_zero k)
    have powerOrd : orderOf ((2:ZMod q)^a)=k := by
      rw [orderOf_pow' (2:ZMod q) ap,ord,cop.gcd_eq_one,Nat.div_one]
    have negOrd : orderOf (-1:ZMod q)=2 := by rw [orderOf_neg_one,ZMod.ringChar_zmod_n,if_neg (by omega)]
    rw [neg,(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,negOrd,powerOrd]
    rw [negOrd,powerOrd]
    exact (Nat.coprime_primes Nat.prime_two kprime).mpr (by omega)
  · have d : q∣2^(a%k)+D := by
      apply (ZMod.natCast_eq_zero_iff _ q).mp
      push_cast; rwa [←pow_eq_pow_mod _ one]
    have le := Nat.le_of_dvd (by positivity) d
    have lt := Nat.mod_lt a kprime.pos
    have pw := Nat.pow_le_pow_right (by decide : 0<2) (show a%k+1≤k by omega)
    rw [pow_succ,power] at pw
    omega

/-- Every large prime divisor of a successor is an actual support prime in the original balance. -/
lemma large_divisor_in_support {a c u p q : ℕ} {S : Finset ℕ} (cp : 0<c) (hp : p∈S)
    (prime : ∀r∈S,Nat.Prime r) (mass : u*(∏r∈S,(1+r))=(2*(2^a*c))*(∏r∈S,r))
    (pq : q.Prime) (odd : 2<q) (cut : c<q) (dv : q∣1+p) : q∈S := by
  have all := dvd_mul_of_dvd_right (dv.trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r) hp)) u
  rw [mass] at all
  have two : ¬q∣2 := fun h => (by omega : ¬q≤2) (Nat.le_of_dvd (by decide) h)
  have nc : ¬q∣c := fun h => (by omega : ¬q≤c) (Nat.le_of_dvd cp h)
  have nb : ¬q∣2*(2^a*c) := fun h =>
    ((pq.dvd_mul.mp ((pq.dvd_mul.mp h).resolve_left two)).elim (fun pow => two (pq.dvd_of_dvd_pow pow)) nc)
  have pr := (pq.dvd_mul.mp all).resolve_left nb
  obtain ⟨r,hr,hqr⟩ := (pq.prime.dvd_finsetProd_iff (fun r : ℕ => r)).mp pr
  have eq := (Nat.prime_dvd_prime_iff_eq pq (prime r hr)).mp hqr
  exact eq ▸ hr

/-- Both unrestricted arithmetic tests recover only actual Mersenne siblings above the cutoff. -/
lemma recover_sibling {a c u p k : ℕ} {S : Finset ℕ} (cp : 0<c) (hp : p∈S)
    (prime : ∀r∈S,Nat.Prime r) (mass : u*(∏r∈S,(1+r))=(2*(2^a*c))*(∏r∈S,r))
    (cut : c+3<k) (pq : (mersenne k).Prime) (dv : mersenne k∣1+p) :
    let q := mersenne k
    q∈S.filter (fun q => 3<q ∧ ordCompl[2] (1+q)=1 ∧ q∣1+p) ∧ (1+q).factorization 2=k := by
  intro q
  have pow : 1+q=2^k := by dsimp [q,mersenne]; have := Nat.two_pow_pos k; omega
  have kl : k≤q := by have := Nat.lt_two_pow_self (n:=k); omega
  have mem := large_divisor_in_support cp hp prime mass pq (by omega) (by omega) dv
  exact ⟨Finset.mem_filter.mpr ⟨mem,by omega,by rw [pow,Nat.ordCompl_self_pow Nat.prime_two],dv⟩,
    by rw [pow,Nat.factorization_pow_self Nat.prime_two]⟩

lemma count_split {Y E J : Finset ℕ} (f : ℕ→ℕ) {T : ℕ} (inject : Set.InjOn f (Y:Set ℕ))
    (split : ((Y.filter (fun q => T<f q)).image f)=E∪J) (apart : Disjoint E J) :
    Y.card≤(T+1)+E.card+J.card := by
  classical
  have cover : Y.image f ⊆ Finset.range (T+1) ∪ (E∪J) := by
    intro k hk
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
    by_cases hi : T<f q
    · apply Finset.mem_union_right
      rw [←split]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq,hi⟩)
    exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  rw [Finset.card_image_of_injOn inject,Finset.card_range,Finset.card_union_of_disjoint apart] at h
  omega

/-- A simultaneous power congruence at pairwise coprime moduli is equivalent to the congruence at their product. -/
lemma mod_product (K : Finset ℕ) (m : ℕ→ℕ) (cop : (K:Set ℕ).Pairwise (fun i j => (m i).Coprime (m j)))
    (b z t : ℕ) :
    (b^t ≡ z [MOD ∏k∈K,m k]) ↔ ∀k∈K,b^t ≡ z [MOD m k] := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert k K off ih =>
    have old := fun i (hi : i∈K) j (hj : j∈K) (ne : i≠j) =>
      cop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) ne
    have split : (m k).Coprime (∏i∈K,m i) := by
      apply Nat.Coprime.prod_right
      intro i hi
      exact cop (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hi) (fun eq => off (eq ▸ hi))
    rw [Finset.prod_insert off,←Nat.modEq_and_modEq_iff_modEq_mul split,ih old]
    simp

/-- Product of distinct prime moduli and prime local orders gives the exact aggregate order. -/
lemma aggregate (K : Finset ℕ) (m : ℕ→ℕ) (base : ℕ)
    (prime : ∀k∈K,Nat.Prime k) (mp : ∀k∈K,Nat.Prime (m k))
    (inj : Set.InjOn m (K:Set ℕ)) (orders : ∀k∈K,orderOf (base:ZMod (m k))=k) :
    orderOf (base:ZMod (∏k∈K,m k))=∏k∈K,k := by
  have cop : (K:Set ℕ).Pairwise (fun i j => (m i).Coprime (m j)) := by
    intro i hi j hj ne
    exact (Nat.coprime_primes (mp i hi) (mp j hj)).mpr (fun e => ne (inj hi hj e))
  have one (M t : ℕ) : (orderOf (base:ZMod M)∣t) ↔ base^t ≡ 1 [MOD M] := by
    rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff]
    push_cast; rfl
  have test (t : ℕ) : orderOf (base:ZMod (∏k∈K,m k))∣t ↔ ∀k∈K,k∣t := by
    rw [one,mod_product K m cop]
    exact forall₂_congr (fun k hk => by rw [←one,orders k hk])
  apply Nat.dvd_antisymm
  · exact (test _).mpr (fun k hk => Finset.dvd_prod_of_mem id hk)
  · have each := (test _).mp (dvd_refl _)
    exact Finset.prod_primes_dvd _ (fun k hk => (prime k hk).prime) each

/-- Taking a power discards the inherited prime factors of the squarefree aggregate order.
The minus sign contributes exactly one factor of two. -/
lemma signed_order {O M a D : ℕ} (ap : a≠0) (mp : 2<M) (odd : Odd O)
    (base : orderOf (2:ZMod M)=O) (cong : M∣2^a+D) :
    orderOf (D:ZMod M)=2*(O/Nat.gcd O a) := by
  let : Fact (1<M) := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  have eq := (ZMod.natCast_eq_zero_iff _ M).mpr cong
  push_cast at eq
  have neg : (D:ZMod M)=(-1)*(2:ZMod M)^a := by linear_combination eq
  have z : orderOf (-1:ZMod M)=2 := by rw [orderOf_neg_one,ZMod.ringChar_zmod_n,if_neg (by omega)]
  have b : orderOf ((2:ZMod M)^a)=O/Nat.gcd O a := by rw [orderOf_pow' _ ap,base]
  have divisor : O/Nat.gcd O a ∣ O := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have cop : Nat.Coprime 2 (O/Nat.gcd O a) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    exact fun h => odd.not_two_dvd_nat (h.trans divisor)
  rw [neg,(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime,z,b]
  rwa [z,b]

lemma prime_support_product (K : Finset ℕ) (prime : ∀k∈K,Nat.Prime k) :
    (∏k∈K,k).primeFactors=K := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | @insert k K off ih =>
    have pk := prime k (Finset.mem_insert_self _ _)
    have old := fun i (h : i∈K) => prime i (Finset.mem_insert_of_mem h)
    have nonzero : (∏i∈K,i)≠0 := Finset.prod_ne_zero_iff.mpr (fun i hi => (old i hi).ne_zero)
    rw [Finset.prod_insert off,Nat.primeFactors_mul pk.ne_zero nonzero,pk.primeFactors,ih old]
    simp

/-- The large sibling exponents are determined solely by the parent integer and the cutoff. -/
lemma intrinsic {a c u p T : ℕ} {S : Finset ℕ} (cp : 0<c) (hp : p∈S)
    (prime : ∀r∈S,Nat.Prime r) (mass : u*(∏r∈S,(1+r))=(2*(2^a*c))*(∏r∈S,r))
    (cut : c+3≤T) :
    let K := (Finset.Icc (T+1) (1+p).bitIndices.length).filter (fun k => k.Prime ∧
      (mersenne k).Prime ∧ mersenne k∣1+p)
    let Y := S.filter (fun q => 3<q ∧ ordCompl[2] (1+q)=1 ∧ q∣1+p)
    let exponent (q : ℕ) := (1+q).factorization 2
    ((Y.filter (fun q => T<exponent q)).image exponent)=K ∧ Set.InjOn exponent (Y:Set ℕ) := by
  classical
  intro K Y exponent
  have decodeY {q : ℕ} (h : q∈Y) : (exponent q).Prime ∧ 2<exponent q ∧
      2^(exponent q)=q+1 ∧ mersenne (exponent q)=q := by
    obtain ⟨mem,big,pure,_⟩ := Finset.mem_filter.mp h
    exact decode (prime q mem) big pure
  refine ⟨?_,fun x hx y hy eq => (decodeY hx).2.2.2.symm.trans ((congrArg mersenne eq).trans (decodeY hy).2.2.2)⟩
  ext k
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨inside,hi⟩ := Finset.mem_filter.mp hq
    obtain ⟨pk,_,_,m⟩ := decodeY inside
    obtain ⟨ins,_,_,edge⟩ := Finset.mem_filter.mp inside
    have non : (1+p).bitIndices≠[] := by
      intro empty
      have eq := Nat.sum_map_two_pow_bitIndices (1+p)
      rw [empty] at eq; simp at eq; omega
    have w := weight_bound pk.pos _ non (by
      rw [Nat.sum_map_two_pow_bitIndices]; change mersenne (exponent q)∣1+p; rwa [m])
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,w⟩,pk,by rw [m]; exact prime q ins,by rwa [m]⟩
  · intro h
    obtain ⟨hbox,_,pq,dv⟩ := Finset.mem_filter.mp h
    have hi := (Finset.mem_Icc.mp hbox).1
    obtain ⟨inside,exp⟩ := recover_sibling cp hp prime mass (by omega : c+3<k) pq dv
    exact Finset.mem_image.mpr ⟨mersenne k,Finset.mem_filter.mpr ⟨inside,by change T<(1+mersenne k).factorization 2; omega⟩,exp⟩

/-- The disjoint prime supports of two integers measure the inherited and complementary orders exactly. -/
lemma order_partition {a p A B T : ℕ} (ap : 0<a) (cut : 3≤T) (path : A*p=2^a+1+B) :
    let K := (Finset.Icc (T+1) (1+p).bitIndices.length).filter (fun k => k.Prime ∧
      (mersenne k).Prime ∧ mersenne k∣1+p)
    let M := ∏k∈K,mersenne k
    let O := orderOf (2:ZMod M)
    let D := 1+A+B
    K.Nonempty → O=∏k∈K,k ∧ M∣1+p ∧
      orderOf (D:ZMod M)=2*(O/Nat.gcd O a) ∧
      (Nat.gcd O a).primeFactors=K.filter (fun k => k∣a) ∧
      (orderOf (D:ZMod M)).primeFactors.erase 2=K.filter (fun k => ¬k∣a) := by
  classical
  intro K M O D non
  have info {k : ℕ} (hk : k∈K) : k.Prime ∧ (mersenne k).Prime ∧ mersenne k∣1+p :=
    (Finset.mem_filter.mp hk).2
  have high {k : ℕ} (h : k∈K) : 3<k := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1; omega
  have large {k : ℕ} (h : k∈K) : 2 < mersenne k := by
    have q := strictMono_mersenne (high h)
    exact lt_trans (by decide : 2 < mersenne 3) q
  have pm : 0<M := Finset.prod_pos (fun i hi => (info hi).2.1.pos)
  obtain ⟨k₀,inside⟩ := non
  have big : 2<M := (large inside).trans_le (Nat.le_of_dvd pm (Finset.dvd_prod_of_mem mersenne inside))
  have base (k : ℕ) (hk : k∈K) : orderOf (2:ZMod (mersenne k))=k := by
    let : Fact k.Prime := ⟨(info hk).1⟩
    let : Fact (mersenne k).Prime := ⟨(info hk).2.1⟩
    apply orderOf_eq_prime
    · have eq : 2^k=mersenne k+1 := by unfold mersenne; have := Nat.two_pow_pos k; omega
      rw [←Nat.cast_ofNat (R:=ZMod (mersenne k)) (n:=2),←Nat.cast_pow,eq,Nat.cast_add,ZMod.natCast_self]; simp
    · intro eq
      have h := congrArg ZMod.val eq
      have v := ZMod.val_natCast_of_lt (a:=2) (large hk)
      change (2:ZMod (mersenne k)).val=2 at v
      rw [v,ZMod.val_one'' (by have := large hk; omega)] at h; omega
  have o : O=∏k∈K,k := aggregate K mersenne 2 (fun _ h => (info h).1)
    (fun _ h => (info h).2.1) strictMono_mersenne.injective.injOn base
  have md : M∣1+p := by
    have h := Finset.prod_primes_dvd (s:=K.image mersenne) (1+p) (fun i hi => by
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi; exact (info hk).2.1.prime)
      (fun i hi => by obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hi; exact (info hk).2.2)
    simpa only [Finset.prod_image strictMono_mersenne.injective.injOn] using h
  have odd : Odd O := by
    apply Nat.not_even_iff_odd.mp
    intro even
    obtain ⟨i,hi,dv⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff id).mp (o ▸ even.two_dvd)
    exact ((info hi).1.odd_of_ne_two (by have := high hi; omega)).not_two_dvd_nat dv
  have ord := signed_order ap.ne' big odd (show orderOf (2:ZMod M)=O from rfl) (correction md path)
  have nz : O≠0 := by obtain ⟨v,hv⟩ := odd; omega
  have support : O.primeFactors=K := by rw [o,prime_support_product K (fun k hk => (info hk).1)]
  have sq : Squarefree O := by
    rw [o]; apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro i hi j hj ne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (info hi).1 (info hj).1).mpr ne)
    · intro i hi; exact (info hi).1.prime.squarefree
  have gpos : 0<Nat.gcd O a := Nat.gcd_pos_of_pos_right _ ap
  have split := Nat.div_mul_cancel (Nat.gcd_dvd_left O a)
  have bpos : O/Nat.gcd O a≠0 := by intro h; rw [h,zero_mul] at split; omega
  have cop := Nat.coprime_div_gcd_of_squarefree sq ap.ne'
  refine ⟨o,md,ord,?_,?_⟩
  · rw [Nat.primeFactors_gcd nz ap.ne',support]
    ext k; simp only [Finset.mem_inter,Finset.mem_filter]
    exact and_congr_right (fun hk => ⟨Nat.dvd_of_mem_primeFactors,fun dv => Nat.mem_primeFactors.mpr ⟨(info hk).1,dv,ap.ne'⟩⟩)
  · rw [ord,Nat.primeFactors_mul (by decide) bpos,Nat.prime_two.primeFactors]
    ext k
    simp only [Finset.mem_erase,Finset.mem_union,Finset.mem_singleton,Finset.mem_filter]
    constructor
    · rintro ⟨ne,eq|h⟩
      · contradiction
      have pk := Nat.prime_of_mem_primeFactors h
      have dv := Nat.dvd_of_mem_primeFactors h
      have hk : k∈K := support ▸ Nat.mem_primeFactors.mpr ⟨pk,dv.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)),nz⟩
      exact ⟨hk,fun ka => Nat.not_coprime_of_dvd_of_dvd pk.one_lt dv ka cop⟩
    · rintro ⟨hk,ka⟩
      have pk := (info hk).1
      have ko := Nat.dvd_of_mem_primeFactors (support.symm ▸ hk)
      have kd := pk.dvd_mul.mp (split.symm ▸ ko)
      have ne : k≠2 := by have := high hk; omega
      exact ⟨ne,Or.inr (Nat.mem_primeFactors.mpr ⟨pk,kd.resolve_right (fun h => ka (h.trans (Nat.gcd_dvd_right _ _))),bpos⟩)⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1.H3 := by
  classical
  intro inherited primitive c odd powerful
  obtain ⟨L₁,first⟩ := inherited c odd powerful
  obtain ⟨L₂,second⟩ := primitive c odd powerful
  let C := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
  let T := 3+c+C
  refine ⟨(T+1)+max L₁ T+L₂,?_⟩
  intro a S b u five four bound primes mass seed oddMass source p hp
  let K := (Finset.Icc (T+1) (1+p).bitIndices.length).filter (fun k => k.Prime ∧
    (mersenne k).Prime ∧ mersenne k∣1+p)
  let M := ∏k∈K,mersenne k
  let O := orderOf (2:ZMod M)
  let Y := S.filter (fun q => 3<q ∧ ordCompl[2] (1+q)=1 ∧ q∣1+p)
  let f (q : ℕ) := (1+q).factorization 2
  change Y.card≤_
  have cp : 0<c := by obtain ⟨z,h⟩ := odd; omega
  have fixed : 0<C := Finset.prod_pos (fun _ _ => by positivity)
  have cut : c+3≤T := by dsimp [T]; omega
  obtain ⟨image,inject⟩ := intrinsic cp hp (fun r hr => (primes r hr).1) mass cut
  change Set.InjOn f (Y:Set ℕ) at inject
  change ((Y.filter (fun q => T<f q)).image f)=K at image
  by_cases below : p≤C
  · have sub : Y⊆Finset.range (C+2) := by
      intro q hq
      have := Nat.le_of_dvd (by omega : 0<1+p) (Finset.mem_filter.mp hq).2.2.2
      exact Finset.mem_range.mpr (by omega)
    have lim := Finset.card_le_card sub; rw [Finset.card_range] at lim
    dsimp [T]; omega
  obtain ⟨A,B,loss,eq⟩ := (trace (by positivity : 0<2^a+1) fixed bound source p hp).resolve_left below
  by_cases empty : K=∅
  · have zero : ((Y.filter (fun q => T<f q)).image f)=∅∪(∅:Finset ℕ) := by simpa only [Finset.empty_union] using image.trans empty
    have cnt := count_split f inject zero (by simp)
    simp only [Finset.card_empty,Nat.add_zero] at cnt; omega
  have non := Finset.nonempty_iff_ne_empty.mpr empty
  let D := 1+A+B
  obtain ⟨base,md,order,support₁,support₂⟩ := order_partition (by omega : 0<a) (by dsimp [T]; omega : 3≤T) eq non
  change O=∏k∈K,k at base
  change M∣1+p at md
  change orderOf (D:ZMod M)=2*(O/Nat.gcd O a) at order
  change (Nat.gcd O a).primeFactors=K.filter (fun k => k∣a) at support₁
  change (orderOf (D:ZMod M)).primeFactors.erase 2=K.filter (fun k => ¬k∣a) at support₂
  have g₁ : ((Nat.gcd O a).primeFactors).card ≤ max L₁ T := by
    by_cases many : T<a.primeFactors.card
    · exact (first a S five four bound primes mass seed oddMass source p hp (by omega) non md base many).trans (le_max_left _ _)
    have sub : (Nat.gcd O a).primeFactors⊆a.primeFactors := by
      intro k hk
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hk,
        (Nat.dvd_of_mem_primeFactors hk).trans (Nat.gcd_dvd_right _ _),by omega⟩
    exact (Finset.card_le_card sub).trans (le_max_of_le_right (by omega))
  have g₂ : ((orderOf (D:ZMod M)).primeFactors.erase 2).card≤L₂ := by
    by_cases inheritedAll : O∣a
    · have nz : O≠0 := by
        rw [base]; exact Finset.prod_ne_zero_iff.mpr (fun k hk => (Finset.mem_filter.mp hk).2.1.ne_zero)
      rw [order,Nat.gcd_eq_left inheritedAll,Nat.div_self (Nat.pos_of_ne_zero nz),Nat.mul_one,Nat.prime_two.primeFactors]
      simp
    have details (k : ℕ) (hk : k∈K) : k≤D.bitIndices.length+1 ∧ mersenne k≤2*D+1 ∧
        (k∣a → mersenne k∣D+1) ∧ (¬k∣a → orderOf (D:ZMod (mersenne k))=2*k) := by
      obtain ⟨box,pk,pq,dv⟩ := Finset.mem_filter.mp hk
      have high := (Finset.mem_Icc.mp box).1
      have kl : 3<k := by omega
      have ql : 3 < mersenne k := lt_trans (by decide : 3 < mersenne 3) (strictMono_mersenne kl)
      have pow : 2^k=mersenne k+1 := by unfold mersenne; have := Nat.two_pow_pos k; omega
      have both := correction dv eq
      have w := twin_weight pk.pos dv both
      obtain ⟨g,j,s⟩ := sectors pq ql pk (by omega) pow both
      exact ⟨(le_min_iff.mp w).2,s,g,j⟩
    have nodyad : ¬∃j : ℕ,D=2^j := by
      rintro ⟨j,hj⟩
      obtain ⟨k,hk⟩ := non
      obtain ⟨box,pk,_,dv⟩ := Finset.mem_filter.mp hk
      have high := (Finset.mem_Icc.mp box).1
      have both := correction dv eq
      change mersenne k∣2^a+D at both
      rw [hj] at both
      have low := weight_bound pk.pos [a,j] (by simp) (by simpa [mersenne] using both)
      simp only [List.length_cons,List.length_nil] at low; omega
    exact second a S five four bound primes mass seed oddMass source p hp (by omega) non md base inheritedAll
      A B loss eq (parent_cofactor_bound (by have := (Finset.mem_Icc.mp (bound hp)).1; omega) loss eq)
      (correction md eq) nodyad details
  have partition : K=K.filter (fun k => k∣a) ∪ K.filter (fun k => ¬k∣a) := by ext k; simp; tauto
  have apart : Disjoint (K.filter (fun k => k∣a)) (K.filter (fun k => ¬k∣a)) :=
    Finset.disjoint_left.mpr (fun _ h j => (Finset.mem_filter.mp j).2 (Finset.mem_filter.mp h).2)
  have cnt := count_split f inject (image.trans partition) apart
  rw [←support₁,←support₂] at cnt
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H2_R1_H3_R1
