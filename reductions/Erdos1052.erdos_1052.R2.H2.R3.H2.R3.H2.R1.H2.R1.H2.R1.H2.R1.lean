import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
Extend the low-multiplier segment backwards in the finite prime support.
At a maximal start above the fixed odd seed, an actual supplier must exist:
a prime that is 7 modulo 8 never divides 2^a+1. A pure supplier of a start
223 modulo 480 has exponent 3 modulo 4. Exponents 7 and 11 would extend
the segment, so the only pure entrances are an eightfold edge and a high
stationary jump. Every other supplier brings a distinct odd prime from
the fixed core or from the squarefree support. The reversal count survives
prepending an edge, without choosing a new phase for either multiplier.
The seed factorization and support-square arguments use the earlier
reductions R2.H2.R3 and R2.H2.R1.H3.R1.H1.R3 of this problem.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1

open Nat Finset
open scoped BigOperators Classical

/-- Low segments entered by a single eightfold predecessor. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors, (1+p^b.factorization p)
    5≤a → 4≤S.card → S ⊆ Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p∈S, (1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    (∏ p∈c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s∈S, 1+s≠128*g 0 ∧ 1+s≠2048*g 0) →
    (∃ s∈S, s%480=343 ∧ 1+s=8*g 0) →
    ((range L).filter (fun i => i+4<L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
      M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))).card ≤ K

/-- Low segments entered by a high stationary jump. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors, (1+p^b.factorization p)
    5≤a → 4≤S.card → S ⊆ Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p∈S, (1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    (∏ p∈c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s∈S, 1+s≠128*g 0 ∧ 1+s≠2048*g 0) →
    (∃ s∈S, ∃ v : ℕ, 15≤v ∧ v%4=3 ∧ s%480=223 ∧ 1+s=2^v*g 0) →
    ((range L).filter (fun i => i+4<L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
      M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))).card ≤ K

/-- A genuine second odd factor in the predecessor. -/
def H3 : Prop := ∀ c : ℕ, Odd c → (∀ p∈c.primeFactors, 2≤c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p∈b.primeFactors, (1+p^b.factorization p)
    5≤a → 4≤S.card → S ⊆ Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p∈S, (1+p))=(2*b)*(∏ p∈S,p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i≤L, g i∈S) →
    (∀ i<L, g i%480=223 ∧ 1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) →
    (∏ p∈c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s∈S, 1+s≠128*g 0 ∧ 1+s≠2048*g 0) →
    (∃ s∈S, ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠g 0 ∧ (r∣c ∨ r∈S) ∧ g 0*r ∣ 1+s) →
    ((range L).filter (fun i => i+4<L ∧ M i≠M (i+1) ∧ M (i+1)=M (i+2) ∧
      M (i+2)≠M (i+3) ∧ M (i+3)≠M (i+4))).card ≤ K

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]
theorem support_square_not_dvd {b d q : ℕ} {T : Finset ℕ}
    (hp : ∀ t ∈ T, t.Prime ∧ t ≠ 2 ∧ ¬ t ∣ d) (hq : q ∈ T) :
    ¬ q ^ 2 ∣ 2 ^ b * d * ∏ t ∈ T, t := by
  obtain ⟨hprime, htwo, hd⟩ := hp q hq
  have hq2 : ¬ q ∣ 2 := fun h => htwo ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hprime.ne_one)
  have hrem : ¬ q ∣ ∏ t ∈ T.erase q, t := by
    intro h
    obtain ⟨p, hmem, hdiv⟩ := (hprime.prime.dvd_finsetProd_iff id).mp h
    have hpq := Finset.mem_erase.mp hmem
    exact hpq.1 ((Nat.prime_dvd_prime_iff_eq hprime (hp p hpq.2).1).mp hdiv).symm
  intro hsquare
  have hsplit : 2 ^ b * d * (∏ t ∈ T, t) = q * (2 ^ b * d * ∏ t ∈ T.erase q, t) := by
    rw [← Finset.mul_prod_erase T (fun t => t) hq]
    ring
  rw [hsplit, pow_two, mul_dvd_mul_iff_left hprime.ne_zero] at hsquare
  rcases hprime.dvd_mul.mp hsquare with hleft | hright
  · rcases hprime.dvd_mul.mp hleft with hpow | hodd
    · exact hq2 (hprime.dvd_of_dvd_pow hpow)
    · exact hd hodd
  · exact hrem hright

theorem excludes_binary_seed {p a : ℕ} (hp : p.Prime) (res : p%480=223) : ¬p ∣ 2^a+1 := by
  intro dv
  let : Fact p.Prime := ⟨hp⟩
  have twoSquare := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr (Or.inr (by omega))
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr dv
  push_cast at h
  have neg : (2:ZMod p)^a = -1 := by linear_combination h
  have square : IsSquare (-1 : ZMod p) := neg ▸ twoSquare.pow a
  have := ZMod.exists_sq_eq_neg_one_iff.mp square
  omega

theorem supplier_above {p s : ℕ} (hp : p.Prime) (hs : s.Prime)
    (p2 : p≠2) (s2 : s≠2) (dvd : p ∣ 1+s) : p<s := by
  obtain ⟨v,eq⟩ := dvd
  have twop := hp.two_le
  obtain ⟨j,jOdd⟩ := hp.eq_two_or_odd'.resolve_left p2
  obtain ⟨i,iOdd⟩ := hs.eq_two_or_odd'.resolve_left s2
  by_cases large : 2≤v
  · have h := Nat.mul_le_mul_left p large
    omega
  · rcases (show v=0 ∨ v=1 by omega) with rfl|rfl
    · simp at eq
    · rw [Nat.mul_one] at eq
      omega

theorem pure_entrance {s p j : ℕ} (hp : p%480=223) (hs : s.Prime) (big : p<s)
    (edge : 1+s=2^j*p) (notLow : 1+s≠128*p ∧ 1+s≠2048*p) :
    (s%480=343 ∧ 1+s=8*p) ∨ (15≤j ∧ j%4=3 ∧ s%480=223) := by
  have p15 : p%15=13 := by omega
  have no3 : ¬3∣s := by
    intro h
    rcases (Nat.dvd_prime hs).mp h with one|eq <;> omega
  have no5 : ¬5∣s := by
    intro h
    rcases (Nat.dvd_prime hs).mp h with one|eq <;> omega
  have phase (t : ℕ) : 2^t%15=(if t%4=0 then 1 else if t%4=1 then 2 else if t%4=2 then 4 else 8) := by
    induction t with
    | zero => decide
    | succ t ih => rw [pow_succ,Nat.mul_mod,ih]; split_ifs <;> omega
  have test := congrArg (·%15) edge
  change (1+s)%15=(2^j*p)%15 at test
  rw [Nat.mul_mod,phase,p15] at test
  have cls : j%4=3 ∧ s%15=13 := by split_ifs at test <;> omega
  by_cases short : j=3
  · subst j
    left
    change 1+s=8*p at edge
    refine ⟨?_,edge⟩
    omega
  · right
    have no7 : j≠7 := by rintro rfl; exact notLow.1 edge
    have no11 : j≠11 := by rintro rfl; exact notLow.2 edge
    have high : 15≤j := by omega
    have div : 32 ∣ 1+s := edge ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 5≤j)) _
    have small : Nat.ModEq 32 s 223 := by change s%32=31; omega
    exact ⟨high,cls.1,(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 32)).mp
      (show Nat.ModEq 15 s 223 ∧ Nat.ModEq 32 s 223 from ⟨cls.2,small⟩)⟩

theorem closed_chain_origin {a c : ℕ} {S : Finset ℕ} (apos : 0<a) (odd : Odd c)
    (primes : ∀ p∈S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : (∏ p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏ p∈S,(1+p)) =
       (2*(2^a*c))*(∏ p∈S,p))
    {p : ℕ} (hp : p∈S) (res : p%480=223)
    (above : (∏ q∈c.primeFactors,(1+q^c.factorization q))<p)
    (last : ∀ s∈S, 1+s≠128*p ∧ 1+s≠2048*p) :
    (∃ s∈S, s%480=343 ∧ 1+s=8*p) ∨
    (∃ s∈S, ∃ v : ℕ, 15≤v ∧ v%4=3 ∧ s%480=223 ∧ 1+s=2^v*p) ∨
    (∃ s∈S, ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠p ∧ (r∣c ∨ r∈S) ∧ p*r ∣ 1+s) := by
  have c0 := odd.pos.ne'
  have rightEq : 2*(2^a*c)=2^(a+1)*c := by rw [pow_succ]; ac_rfl
  rw [sigma_power_two_times apos odd c0,rightEq] at balance
  let F := ∏ q∈c.primeFactors,(1+q^c.factorization q)
  have Fpos : 0<F := prod_pos fun _ _ => by omega
  have pp := (primes p hp).1
  have hit : p ∣ (2^a+1)*F*(∏ q∈S,(1+q)) := balance ▸
    dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _
  rcases pp.dvd_mul.mp hit with seed|tail
  · rcases pp.dvd_mul.mp seed with first|fixed
    · exact (excludes_binary_seed pp res first).elim
    · exact (above.not_ge (Nat.le_of_dvd Fpos fixed)).elim
  · obtain ⟨s,hs,div⟩ := (pp.prime.dvd_finsetProd_iff (fun z : ℕ => 1+z)).mp tail
    have twoCore : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 apos.ne') _
    have smalls (t : ℕ) (ht : t∈S) : t.Prime ∧ t≠2 ∧ ¬t∣c := by
      obtain ⟨tp,notCore⟩ := primes t ht
      exact ⟨tp,fun eq => notCore (eq.symm ▸ twoCore),
        fun dv => notCore (dvd_mul_of_dvd_right dv _)⟩
    have big := supplier_above pp (primes s hs).1 (smalls p hp).2.1 (smalls s hs).2.1 div
    obtain ⟨k,factors⟩ := div
    by_cases pure : ∃ j : ℕ, k=2^j
    · obtain ⟨j,rfl⟩ := pure
      rw [Nat.mul_comm p] at factors
      rcases pure_entrance res (primes s hs).1 big factors (last s hs) with small | large
      · exact Or.inl ⟨s,hs,small⟩
      · exact Or.inr (Or.inl ⟨s,hs,j,large.1,large.2.1,large.2.2,factors⟩)
    · have k0 : k≠0 := by rintro rfl; simp at factors
      have witness : ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ r≠2 := by
        by_contra! no
        exact pure ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd k0 (fun primeR dv => no _ primeR dv)⟩
      obtain ⟨r,rp,rk,r2⟩ := witness
      have mixed : p*r ∣ 1+s := factors ▸ Nat.mul_dvd_mul dvd_rfl rk
      have supply : 1+s ∣ 2^(a+1)*c*(∏ z∈S,z) := balance ▸
        dvd_mul_of_dvd_right (dvd_prod_of_mem (fun z : ℕ => 1+z) hs) _
      have other : r≠p := by
        rintro rfl
        have square : r^2 ∣ 1+s := by simpa only [pow_two] using mixed
        exact support_square_not_dvd smalls hp (square.trans supply)
      have inProduct : r ∣ 2^(a+1)*c*(∏ z∈S,z) :=
        (dvd_mul_left r p).trans (mixed.trans supply)
      have whereFrom : r∣c ∨ r∈S := by
        rcases rp.dvd_mul.mp inProduct with left|prod
        · rcases rp.dvd_mul.mp left with binary|fixed
          · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow binary))).elim
          · exact Or.inl fixed
        · obtain ⟨v,hv,rv⟩ := (rp.prime.dvd_finsetProd_iff id).mp prod
          exact Or.inr (((Nat.prime_dvd_prime_iff_eq rp (primes v hv).1).mp rv).symm ▸ hv)
      exact Or.inr (Or.inr ⟨s,hs,r,rp,r2,other,whereFrom,mixed⟩)

theorem maximal_segment (S : Finset ℕ) (L : ℕ) (g M : ℕ → ℕ)
    (pos : 0<L) (member : ∀ i≤L, g i∈S) (chain : ∀ i<L, g i%480=223 ∧
      1+g i=M i*g (i+1) ∧ (M i=128 ∨ M i=2048)) :
    let count (n : ℕ) (w : ℕ → ℕ) := ((range n).filter (fun i => i+4<n ∧ w i≠w (i+1) ∧
      w (i+1)=w (i+2) ∧ w (i+2)≠w (i+3) ∧ w (i+3)≠w (i+4))).card
    ∃ n : ℕ, ∃ f w : ℕ → ℕ, 0<n ∧ (∀ i≤n, f i∈S) ∧
      (∀ i<n, f i%480=223 ∧ 1+f i=w i*f (i+1) ∧ (w i=128 ∨ w i=2048)) ∧
      count L M ≤ count n w ∧ (∀ s∈S, 1+s≠128*f 0 ∧ 1+s≠2048*f 0) := by
  classical
  intro count
  let feasible (x : ℕ) := ∃ n : ℕ, ∃ f w : ℕ → ℕ, f 0=x ∧ 0<n ∧
    (∀ i≤n, f i∈S) ∧ (∀ i<n, f i%480=223 ∧ 1+f i=w i*f (i+1) ∧ (w i=128 ∨ w i=2048)) ∧
    count L M ≤ count n w
  let starts := S.filter feasible
  have origin : g 0∈starts := mem_filter.mpr ⟨member 0 (by omega),L,g,M,rfl,pos,member,chain,le_rfl⟩
  let x := starts.max' ⟨_,origin⟩
  have hx : x∈starts := max'_mem ..
  obtain ⟨n,f,w,first,npos,belongs,edges,many⟩ := (mem_filter.mp hx).2
  refine ⟨n,f,w,npos,belongs,edges,many,?_⟩
  have noParent (s : ℕ) (hs : s∈S) (A : ℕ) (low : A=128 ∨ A=2048)
      (incoming : 1+s=A*f 0) : False := by
    let F (i : ℕ) : ℕ := Nat.casesOn i s f
    let W (i : ℕ) : ℕ := Nat.casesOn i A w
    have res := (edges 0 npos).1
    have sr : s%480=223 ∧ f 0<s := by rcases low with h|h <;> rw [h] at incoming <;> omega
    have all (i : ℕ) (hi : i≤n+1) : F i∈S := by
      cases i with
      | zero => exact hs
      | succ i => exact belongs i (by omega)
    have extend (i : ℕ) (hi : i<n+1) :
        F i%480=223 ∧ 1+F i=W i*F (i+1) ∧ (W i=128 ∨ W i=2048) := by
      cases i with
      | zero => exact ⟨sr.1,incoming,low⟩
      | succ i => exact edges i (by omega)
    have monotone : count n w ≤ count (n+1) W := by
      dsimp only [count]
      apply card_le_card_of_injOn Nat.succ
      · intro i hi
        simp only [Finset.mem_coe,mem_filter,mem_range] at hi ⊢
        obtain ⟨inRange,hl,h₀,h₁,h₂,h₃⟩ := hi
        exact ⟨by omega,by omega,h₀,h₁,h₂,h₃⟩
      · exact Nat.succ_injective.injOn
    have larger : s∈starts := mem_filter.mpr ⟨hs,n+1,F,W,rfl,by omega,all,extend,many.trans monotone⟩
    have bound : s≤x := le_max' _ _ larger
    omega
  exact fun s hs => ⟨noParent s hs 128 (Or.inl rfl),noParent s hs 2048 (Or.inr rfl)⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro eight high fork c odd powerful
  obtain ⟨A,smallIn⟩ := eight c odd powerful
  obtain ⟨B,highIn⟩ := high c odd powerful
  obtain ⟨C,splitIn⟩ := fork c odd powerful
  let fixedSeed := ∏ p∈c.primeFactors, (1+p^c.factorization p)
  let K := max fixedSeed (max A (max B C))
  refine ⟨K,?_⟩
  intro a S b u a5 four sub prime balance L g M member chain
  by_cases zero : L=0
  · subst L; simp
  obtain ⟨n,f,w,npos,nodes,edges,old,root⟩ :=
    maximal_segment S L g M (Nat.pos_of_ne_zero zero) member chain
  apply old.trans
  by_cases covered : f 0 ≤ fixedSeed
  · have drop (i : ℕ) (hi : i<n) : f (i+1)<f i := by
      obtain ⟨_,eq,lo⟩ := edges i hi
      have pos := (prime _ (nodes (i+1) (by omega))).1.two_le
      rcases lo with t|t <;> rw [t] at eq <;> omega
    have descend (i : ℕ) (hi : i≤n) : f i+i ≤ f 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have h := drop i (by omega)
        have prev := ih (by omega)
        omega
    have cap := descend n le_rfl
    exact (card_filter_le ..).trans ((card_range n).le.trans
      ((show n≤f 0 by omega).trans (covered.trans (le_max_left ..))))
  · have big : fixedSeed < f 0 := lt_of_not_ge covered
    have source := closed_chain_origin (by omega : 0<a) odd prime balance (nodes 0 (by omega))
      (edges 0 npos).1 big root
    rcases source with h|h|h
    · exact (smallIn a S a5 four sub prime balance n f w nodes edges big root h).trans
        ((le_max_left ..).trans (le_max_right ..))
    · exact (highIn a S a5 four sub prime balance n f w nodes edges big root h).trans
        ((le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..)))
    · exact (splitIn a S a5 four sub prime balance n f w nodes edges big root h).trans
        ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
