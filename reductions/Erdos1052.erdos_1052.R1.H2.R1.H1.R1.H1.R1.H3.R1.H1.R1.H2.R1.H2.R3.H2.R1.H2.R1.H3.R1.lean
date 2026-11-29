import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib.Tactic

/-!
The unary edges in the class 13 modulo 15 have binary exponent 3 modulo 4.
Exponent 3 can interrupt a deep chain; exponents at least 7 put their sources
in the stationary class 223 modulo 480. Consecutive exponents divisible by
three, including unequal ones, move the prime forward by one modulo seven.
This bounds the cost of short-edge interruptions by charging them to exits
of those stretches. A longest-path rank then handles every edge in the
original class. The boundary count uses PR 64382 and the disjoint-window
lemma uses PR 53129. The final transfer theorem checks the specialization
of that stationary-chain problem to the fixed balance in this file.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1

open Finset
open scoped BigOperators Classical

/-- Count exits from stretches divisible by three that contained a minimal exponent. -/
def H1 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i%15=13) →
    (∀ i < L, 1+f i=2^(e i)*f (i+1)) →
    ((range L).filter (fun j => ¬ 3 ∣ e j ∧ ∃ i < j, e i=3 ∧
      ∀ t : ℕ, i ≤ t → t < j → 3 ∣ e t)).card ≤ K

/-- Only a prime chain with every vertex in the single class 223 modulo 480 remains. -/
def H2 : Prop := ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ P ∧ f i%480=223) →
    (∀ i < L, ∃ j : ℕ, 1+f i=2^j*f (i+1)) → L ≤ D

theorem exponent_class {p q e : ℕ} (hp : p%15=13) (hq : q%15=13)
    (edge : 1+p=2^e*q) : e%4=3 := by
  have hp5 : p%5=3 := by omega
  have hq5 : q%5=3 := by omega
  have period (t : ℕ) : 2^t%5 = (if t%4=0 then 1 else if t%4=1 then 2 else if t%4=2 then 4 else 3) := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ,Nat.mul_mod,ih]
      split_ifs <;> omega
  have h := congrArg (· % 5) edge
  change (1+p)%5=(2^e*q)%5 at h
  rw [Nat.mul_mod,period,hq5] at h
  split_ifs at h <;> omega

theorem deep_source {p q e : ℕ} (hp : p%15=13) (deep : 7 ≤ e)
    (edge : 1+p=2^e*q) : p%480=223 := by
  have powdiv : (32:ℕ) ∣ 2^e := pow_dvd_pow _ (by omega : 5 ≤ e)
  have dvd : 32 ∣ 1+p := edge ▸ dvd_mul_of_dvd_left powdiv _
  have hp32 : p%32=31 := by omega
  have first : Nat.ModEq 15 p 223 := hp
  have second : Nat.ModEq 32 p 223 := hp32
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 32)).mp ⟨first,second⟩

theorem seven_edge_break {L : ℕ} (f e : ℕ → ℕ)
    (nodes : ∀ i ≤ L, (f i).Prime ∧ f i%15=13)
    (edges : ∀ i < L, 1+f i=2^(e i)*f (i+1)) (start : ℕ) (room : start+7≤L) :
    ¬ ∀ j < 7, 3 ∣ e (start+j) := by
  intro divisible
  have advance (j : ℕ) (hj : j < 7) :
      (f (start+(j+1)) : ZMod 7) = (f (start+j) : ZMod 7)+1 := by
    obtain ⟨u,eu⟩ := divisible j hj
    have cast := congrArg (Nat.cast : ℕ → ZMod 7) (edges (start+j) (by omega))
    push_cast at cast
    rw [eu,pow_mul,show (2:ZMod 7)^3=1 by decide,one_pow,one_mul] at cast
    rw [show start+(j+1)=start+j+1 by omega]
    simpa only [add_comm] using cast.symm
  have orbit (j : ℕ) (hj : j≤7) : (f (start+j) : ZMod 7) = (f start : ZMod 7)+j := by
    induction j with
    | zero => simp
    | succ j ih => rw [advance j (by omega),ih (by omega),Nat.cast_succ,add_assoc]
  let delta := -(f start : ZMod 7)
  have small := ZMod.val_lt delta
  have h := orbit delta.val small.le
  rw [ZMod.natCast_zmod_val] at h
  have zero : (f (start+delta.val) : ZMod 7)=0 := by simpa [delta] using h
  have dv := (ZMod.natCast_eq_zero_iff _ 7).mp zero
  obtain ⟨prime,res⟩ := nodes (start+delta.val) (by omega)
  rcases (Nat.dvd_prime prime).mp dv with one|equal <;> omega

theorem charge_bound (L p : ℕ) (marked aligned : ℕ → Prop)
    [DecidablePred marked] [DecidablePred aligned]
    (covered : ∀ i < L, marked i → aligned i)
    (short : ∀ i, i+p ≤ L → ¬ ∀ t < p, aligned (i+t)) :
    ((range L).filter marked).card ≤ (p-1)*(1+((range L).filter (fun j => ¬ aligned j ∧
      ∃ i < j, marked i ∧ ∀ k : ℕ, i ≤ k → k < j → aligned k)).card) := by
  classical
  let ends := (range L).filter (fun j => ¬ aligned j ∧
    ∃ i < j, marked i ∧ ∀ k : ℕ, i ≤ k → k < j → aligned k)
  let marks := (range L).filter marked
  have pick (i : ℕ) (hm : i ∈ marks) : ∃ j ∈ insert L ends, i < j ∧ j < i+p := by
    obtain ⟨hi,tag⟩ := mem_filter.mp hm
    have hL := mem_range.mp hi
    let boundary (k : ℕ) := i ≤ k ∧ (k=L ∨ ¬aligned k)
    have existsEnd : ∃ k, boundary k := ⟨L,hL.le,Or.inl rfl⟩
    let j := Nat.find existsEnd
    have spec : boundary j := Nat.find_spec existsEnd
    have below : j ≤ L := Nat.find_min' existsEnd ⟨hL.le,Or.inl rfl⟩
    have strict : i < j := by
      rcases spec with ⟨hle,done|off⟩
      · omega
      · exact lt_of_le_of_ne hle (fun eq => off (eq ▸ covered i hL tag))
    have within {k : ℕ} (lo : i ≤ k) (hi' : k < j) : aligned k := by
      by_contra absent
      exact Nat.find_min existsEnd hi' ⟨lo,Or.inr absent⟩
    have near : j < i+p := by
      by_contra! far
      exact short i (by omega) (fun t ht => within (by omega) (by omega))
    refine ⟨j,?_,strict,near⟩
    rcases spec.2 with done|off
    · exact mem_insert.mpr (Or.inl done)
    · by_cases last : j=L
      · exact mem_insert.mpr (Or.inl last)
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega),off,i,strict,tag,
          fun _ lo hi' => within lo hi'⟩)
  choose! dest inside after near using pick
  have sub : marks.card ≤ ((insert L ends) ×ˢ (range (p-1))).card := by
    apply card_le_card_of_injOn (fun i => (dest i,dest i-i-1))
    · intro i hi
      have := after i hi
      have := near i hi
      exact mem_product.mpr ⟨inside i hi,mem_range.mpr (show dest i-i-1 < p-1 by omega)⟩
    · intro i hi j hj eq
      obtain ⟨same,gap⟩ := Prod.mk.inj eq
      have := after i hi
      have := after j hj
      omega
  rw [card_product,card_range,mul_comm] at sub
  exact sub.trans (Nat.mul_le_mul_left (p-1) (by simpa only [add_comm] using card_insert_le L ends))

theorem rank_from_paths (valid : ℕ → Prop) (B : ℕ)
    (bound : ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, valid (f i)) →
       (∀ i < L, 1+f i=2^(e i)*f (i+1)) → L≤B) :
    ∃ rank : ℕ → ℕ, (∀ p, rank p ≤ B) ∧ ∀ p q, valid p → valid q →
        (∃ j : ℕ, p+1=2^j*q) → rank q < rank p := by
  classical
  let path (p L : ℕ) := ∃ f e : ℕ → ℕ, f 0=p ∧
    (∀ i ≤ L, valid (f i)) ∧ ∀ i < L, 1+f i=2^(e i)*f (i+1)
  let rank (p : ℕ) := Nat.findGreatest (path p) B
  refine ⟨rank,fun p => Nat.findGreatest_le _,?_⟩
  rintro p q vp vq ⟨j,edge⟩
  have base : path q 0 := ⟨fun _ => q,fun _ => 0,rfl,fun _ _ => vq,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨f,e,first,members,steps⟩ := Nat.findGreatest_spec (P:=path q) (Nat.zero_le B) base
  change ∀ i ≤ rank q, valid (f i) at members
  change ∀ i < rank q, 1+f i=2^(e i)*f (i+1) at steps
  let g : ℕ → ℕ := fun i => Nat.casesOn i p f
  let u : ℕ → ℕ := fun i => Nat.casesOn i j e
  have vertices (i : ℕ) (hi : i≤rank q+1) : valid (g i) := by
    cases i with
    | zero => exact vp
    | succ i => exact members i (by change i+1≤rank q+1 at hi; omega)
  have links (i : ℕ) (hi : i<rank q+1) : 1+g i=2^(u i)*g (i+1) := by
    cases i with
    | zero => change 1+p=2^j*f 0; rw [first]; simpa only [Nat.add_comm 1] using edge
    | succ i => exact steps i (by change i+1<rank q+1 at hi; omega)
  exact Nat.le_findGreatest (P:=path p) (bound _ g u vertices links) ⟨g,u,rfl,vertices,links⟩

lemma clean_block {A K : ℕ} (bad : ℕ → Prop) [DecidablePred bad] (apos : 0 < A)
    (budget : ((Finset.range (A*(K+1))).filter bad).card ≤ K) :
    ∃ s, s+A ≤ A*(K+1) ∧ ∀ i < A, ¬ bad (s+i) := by
  by_contra! hn
  have fail (b : Fin (K+1)) : ∃ i < A, bad (A*b.val+i) := by
    apply hn
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left A (by omega)
  choose j bound hit using fail
  let T := (Finset.range (A*(K+1))).filter bad
  let slot (b : Fin (K+1)) : T :=
    ⟨A*b.val+j b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Nat.mul_le_mul_left A (show b.val+1 ≤ K+1 by omega)
      rw [Nat.mul_succ] at this
      have := bound b
      omega),hit b⟩⟩
  have idx (b : Fin (K+1)) : (slot b).val / A = b.val := by
    dsimp only [slot]
    rw [Nat.mul_add_div apos, Nat.div_eq_of_lt (bound b), Nat.add_zero]
  have inj : Function.Injective slot := by
    intro b c eq
    apply Fin.ext
    rw [←idx b, ←idx c, eq]
  have hcard := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  change K+1 ≤ ((Finset.range (A*(K+1))).filter bad).card at hcard
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H3 := by
  classical
  rintro ⟨K,exits⟩ ⟨D,stationary⟩
  let shortCap := 6*(K+1)
  let B := (D+2)*(shortCap+1)
  refine ⟨B,?_⟩
  intro m positive even P prime noThree has41 has7 balance
  let valid (p : ℕ) := p ∈ P ∧ p%15=13
  have lengths (L : ℕ) (f e : ℕ → ℕ) (member : ∀ i ≤ L, valid (f i))
      (edges : ∀ i < L, 1+f i=2^(e i)*f (i+1)) : L ≤ B := by
    have visits := exits m positive even P prime noThree has41 has7 balance L f e member edges
    have nodes (i : ℕ) (hi : i≤L) : (f i).Prime ∧ f i%15=13 :=
      ⟨(prime _ (member i hi).1).1,(member i hi).2⟩
    have shortEdges := charge_bound L 7 (fun i => e i=3) (fun i => 3 ∣ e i)
      (fun i _ h => h ▸ dvd_rfl) (seven_edge_break f e nodes edges)
    have cap : ((range L).filter (fun i => e i=3)).card ≤ shortCap := by
      change _ ≤ 6*(K+1)
      exact shortEdges.trans (Nat.mul_le_mul_left 6 (by simpa only [add_comm] using Nat.add_le_add_right visits 1))
    by_contra! long
    have room : (D+2)*(shortCap+1) ≤ L := long.le
    have limited := (card_le_card (filter_subset_filter (fun i => e i=3) (range_mono room))).trans cap
    obtain ⟨s,hs,clear⟩ := clean_block (fun i => e i=3) (by omega : 0<D+2) limited
    have station (j : ℕ) (hj : j ≤ D+1) : f (s+j) ∈ P ∧ f (s+j)%480=223 := by
      have active : s+j<L := by omega
      have expClass := exponent_class (member _ active.le).2 (member (s+j+1) (by omega)).2 (edges _ active)
      have other := clear j (by omega)
      exact ⟨(member _ active.le).1,deep_source (member _ active.le).2 (by omega : 7≤e (s+j)) (edges _ active)⟩
    have impossible := stationary m positive even P prime noThree has41 has7 balance (D+1)
      (fun j => f (s+j)) station (fun j hj => ⟨e (s+j),edges (s+j) (by omega)⟩)
    omega
  obtain ⟨rank,cap,down⟩ := rank_from_paths valid B lengths
  exact ⟨rank,fun p _ => cap p,fun p hp q hq p13 q13 edge =>
    down p q ⟨hp,p13⟩ ⟨hq,q13⟩ edge⟩

theorem support_le_seed {P : Finset ℕ} {seed rhs : ℕ} (positive : 0<seed)
    (primes : ∀ p ∈ P, p.Prime ∧ p≠2)
    (balance : seed*(∏ p ∈ P,(p+1)) = rhs*(∏ p ∈ P,p)) {p : ℕ} (hp : p∈P) :
    p ≤ seed := by
  classical
  let q := P.max' ⟨p,hp⟩
  have hq : q ∈ P := max'_mem ..
  have pq := (primes q hq).1
  have divisor : q ∣ seed*(∏ r ∈ P,(r+1)) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (dvd_prod_of_mem id hq) _
  have inSeed : q ∣ seed := by
    rcases pq.dvd_mul.mp divisor with hit|inTail
    · exact hit
    · obtain ⟨t,ht,dvd⟩ := (pq.prime.dvd_finsetProd_iff (fun t : ℕ => t+1)).mp inTail
      have le : t≤q := le_max' _ _ ht
      obtain ⟨v,eq⟩ := dvd
      have qtwo := pq.two_le
      have oddq := pq.eq_two_or_odd'.resolve_left (primes q hq).2
      have oddt := (primes t ht).1.eq_two_or_odd'.resolve_left (primes t ht).2
      rcases oddt with ⟨t',tOdd⟩
      rcases oddq with ⟨q',qOdd⟩
      by_cases hv : 2≤v
      · have bound := Nat.mul_le_mul_left q hv
        omega
      · rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
        · simp at eq
        · rw [Nat.mul_one] at eq
          omega
  exact (le_max' _ _ hp).trans (Nat.le_of_dvd positive inSeed)

theorem stationary_edge_data {p q j : ℕ} (hp : p%480=223) (hq : q%480=223)
    (prime : q.Prime) (notTwo : q≠2) (edge : 1+p=2^j*q) :
    32 ∣ 1+p ∧ ordCompl[2] (1+p)=q ∧ (1+p).factorization 2%4=3 ∧ q<p := by
  have cls := exponent_class (by omega : p%15=13) (by omega : q%15=13) edge
  have odd : ¬2 ∣ q := fun h => notTwo (((Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp h).symm)
  have valuation : (1+p).factorization 2=j := by
    rw [edge,Nat.factorization_mul (by positivity) prime.ne_zero,Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd odd,add_zero]
  let tail := ordCompl[2] (1+p)
  have eq : 2^j*tail=2^j*q := calc
    _ = 2^((1+p).factorization 2)*tail := congrArg (fun t => 2^t*tail) valuation.symm
    _ = 1+p := Nat.ordProj_mul_ordCompl_eq_self _ _
    _ = _ := edge
  have factor : 2 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤j)
  have big := Nat.mul_le_mul_right q factor
  have positive := prime.two_le
  exact ⟨by omega,Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<2) j) eq,by rwa [valuation],by omega⟩

/-- Specializing the general stationary-chain bound of reduction
Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R1 at the fixed odd part 3^764
suffices for H2 here. The bounded exponents and the tiny supports are discharged. -/
theorem stationary_transfer
    (globalBound : ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2≤c.factorization p) →
      ∃ T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2^a*c
        let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
        5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p ∣ b) →
        u*(∏ p ∈ S,(1+p)) = (2*b)*(∏ p ∈ S,p) →
        ∀ f : ℕ → ℕ, (∀ i≤T, f i∈S) →
          (∀ i<T, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)) →
          (∀ i<T, f i%480=223 ∧ f (i+1)%480=223 ∧ (1+f i).factorization 2%4=3) → False) : H2 := by
  classical
  let c : ℕ := 3^764
  have cpos : 0<c := pow_pos (by decide) _
  have factorsC : c.primeFactors={3} := Nat.primeFactors_prime_pow (by decide) Nat.prime_three
  have oddC : Odd c := (by decide : Odd (3:ℕ)).pow
  have strong : ∀ p∈c.primeFactors, 2≤c.factorization p := by
    intro p hp
    have eq := mem_singleton.mp (factorsC ▸ hp)
    rw [eq]
    change 2≤((3:ℕ)^764).factorization 3
    rw [Nat.factorization_pow_self Nat.prime_three]
    decide
  obtain ⟨T,noChain⟩ := globalBound c oddC strong
  obtain ⟨tiny,tinyBound⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.finite_m_of_card 3
  let E := max 5 tiny
  refine ⟨max T ((2^E+1)*(1+c)),?_⟩
  intro m positive even P primes noThree has41 has7 balance L f member links
  let seed := (2^m+1)*(1+c)
  have seedPos : 0<seed := by dsimp [seed]; positivity
  have cap (p : ℕ) (hp : p∈P) : p ≤ seed :=
    support_le_seed seedPos primes balance hp
  have expData (i : ℕ) (hi : i<L) :
      32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1) ∧ (1+f i).factorization 2%4=3 ∧ f (i+1)<f i := by
    obtain ⟨j,edge⟩ := links i hi
    have node := primes _ (member (i+1) (by omega)).1
    exact stationary_edge_data (member i hi.le).2 (member (i+1) (by omega)).2 node.1 node.2 edge
  by_cases small : m ≤ E
  · have descend (i : ℕ) (hi : i≤L) : f i + i ≤ f 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h := (expData i (by omega)).2.2.2
        have prev := ih (by omega)
        omega
    have endCap := descend L le_rfl
    have rootCap := cap (f 0) (member 0 (Nat.zero_le _)).1
    have seedUp : seed ≤ (2^E+1)*(1+c) :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) small) _)
    exact (show L≤f 0 by omega).trans (rootCap.trans (seedUp.trans (le_max_right ..)))
  · have bigM : 5 ≤ m := by have := le_max_left 5 tiny; dsimp [E] at small; omega
    have bigP : 4≤P.card := by
      by_contra! limited
      have h := tinyBound m positive even P primes (by omega) balance
      exact small (h.trans (le_max_right ..))
    let b := 2^m*c
    have binaryPos : 0<2^m := pow_pos (by decide) _
    have support : b.primeFactors={2,3} := by
      dsimp only [b]
      rw [Nat.primeFactors_mul binaryPos.ne' cpos.ne',Nat.primeFactors_prime_pow positive.ne' Nat.prime_two,factorsC]
      simp
    have n2c : ¬2 ∣ c := fun h => (by decide : ¬(2:ℕ) ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h)
    have n3b : ¬3 ∣ (2:ℕ)^m := fun h => (by decide : ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    have bin : b.factorization 2=m := by
      dsimp only [b]
      rw [Nat.factorization_mul binaryPos.ne' cpos.ne',Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd n2c,add_zero]
    have ter : b.factorization 3=764 := by
      dsimp only [b]
      rw [Nat.factorization_mul binaryPos.ne' cpos.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd n3b,zero_add]
      exact Nat.factorization_pow_self Nat.prime_three
    have value : (∏ p ∈ b.primeFactors, (1+p^b.factorization p))=seed := by
      rw [support,prod_insert (by decide : 2 ∉ ({3} : Finset ℕ)),prod_singleton,bin,ter]
      change (1+2^m)*(1+c)=(2^m+1)*(1+c)
      rw [Nat.add_comm 1 (2^m)]
    have subset : P⊆Icc 3 seed := fun p hp => mem_Icc.mpr
      ⟨by have h := (primes p hp).1.two_le; have h' := (primes p hp).2; omega,cap p hp⟩
    have disjointCore (p : ℕ) (hp : p∈P) : p.Prime ∧ ¬p ∣ b := by
      have prime := (primes p hp).1
      refine ⟨prime,?_⟩
      intro dvd
      have inSup := Nat.mem_primeFactors.mpr ⟨prime,dvd,Nat.mul_ne_zero binaryPos.ne' cpos.ne'⟩
      change p∈b.primeFactors at inSup
      rw [support] at inSup
      simp only [mem_insert,mem_singleton] at inSup
      rcases inSup with eq|eq
      · exact (primes p hp).2 eq
      · exact noThree (eq ▸ hp)
    have eqn : seed*(∏ p∈P, (1+p))=(2*b)*(∏ p∈P,p) := by
      rw [pow_succ 2 m] at balance
      simpa only [seed,b,c,Nat.add_comm 1,mul_assoc,mul_comm,mul_left_comm] using balance
    by_contra! tooLong
    have enough : T≤L := (le_max_left ..).trans tooLong.le
    apply noChain m P bigM bigP (value.symm ▸ subset) disjointCore (value.symm ▸ eqn) f
      (fun i hi => (member i (hi.trans enough)).1)
    · intro i hi
      have h := expData i (hi.trans_le enough)
      exact ⟨h.1,h.2.1⟩
    · intro i hi
      exact ⟨(member i (hi.le.trans enough)).2,(member (i+1) (by omega)).2,
        (expData i (hi.trans_le enough)).2.2.1⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H3_R1
