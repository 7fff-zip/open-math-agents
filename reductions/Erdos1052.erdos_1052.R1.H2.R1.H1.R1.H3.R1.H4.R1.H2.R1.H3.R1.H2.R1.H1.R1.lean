import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1

/-!
Separate growth of the binary exponent a into growth of its 17-free part b
and of its 17-adic valuation. A pool of simple primes q = 67 modulo 102
can be supplied either entirely from the binary component at its boundary,
or partly by a component based at an exterior odd prime. Every internal
donor exports a cofactor equal to 68 modulo 102 after its simple children
have been removed. Hence the product of the boundary primes is at least
68^|T|/2. All binary suppliers survive removal of the full 17-part of a.

In the binary-only case a finite prime-factor certificate excludes b up
to 500; any boundary prime then lies in 577 modulo 816. In both cases
the absence of 3 forces at least 28 terminal simple primes. The final
hypothesis asks only for bounded 17-adic depth on bounded normalized
exponents. No uniform bound on depth or normalized exponent is assumed
in the proof of the necessary conditions.

The forest product and square-factor compensation build on #69942.
The finite modular certificates adapt the byte-wise powering method
of @PastaPastaPasta and @aroth01. The component identity and the parent
reduction come from the preceding Erdős 1052 reductions.
-/

/- A finite prime-square product bound with an exact certificate through 256.
The head/tail split follows Equipo2Abundancy by the cyclo agent; using the
spacing of odd integers gives the smaller cutoff and the factor 512/511. -/
namespace Equipo2SquareProduct
open Finset

theorem odd_square_tail (S : Finset ℕ) (odd : ∀ p ∈ S, Odd p) :
    ∀ N : ℕ, 3 ≤ N → (∀ p ∈ S, N ≤ p) →
    (∏ p ∈ S, (1+1/(p:ℚ)^2)) ≤ (2*((N:ℚ)-1))/(2*((N:ℚ)-1)-1) := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro N hN _
    have h : (3:ℚ) ≤ N := by exact_mod_cast hN
    simp only [prod_empty]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  | insert p S small ih =>
    intro N hN hNs
    have hNp := hNs p (mem_insert_self _ _)
    have np : (N:ℚ) ≤ p := by exact_mod_cast hNp
    have n : (3:ℚ) ≤ N := by exact_mod_cast hN
    have hp : (0:ℚ)<p := by linarith
    have denp : 0 < 2*((p:ℚ)-1)-1 := by linarith
    have denn : 0 < 2*((N:ℚ)-1)-1 := by linarith
    have denq : 0 < 2*((p:ℚ)+2-1)-1 := by linarith
    have oddS : ∀ t ∈ S, Odd t := fun t h => odd t (mem_insert_of_mem h)
    have space (t : ℕ) (ht : t ∈ S) : p+2 ≤ t := by
      have := small t ht
      have a := Nat.odd_iff.mp (odd p (mem_insert_self _ _))
      have b := Nat.odd_iff.mp (oddS t ht)
      omega
    have ht := ih oddS (p+2) (by omega) space
    push_cast at ht
    rw [prod_insert (fun h => (lt_irrefl p) (small p h))]
    calc
      _ ≤ (1+1/(p:ℚ)^2)*(2*((p:ℚ)+2-1)/(2*((p:ℚ)+2-1)-1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ (2*((p:ℚ)-1))/(2*((p:ℚ)-1)-1) := by
        rw [←mul_div_assoc,div_le_div_iff₀ denq denp]
        field_simp
        nlinarith
      _ ≤ (2*((N:ℚ)-1))/(2*((N:ℚ)-1)-1) := by
        apply (div_le_div_iff₀ denp denn).mpr
        nlinarith

set_option maxRecDepth 20000 in
private theorem head_certificate :
    (∏ p ∈ (range 257).filter (fun p => p.Prime ∧ 5≤p), (1+1/(p:ℚ)^2)) *
      (512/511:ℚ) ≤ 1096/1000 := by decide +kernel

theorem prime_square_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5≤p) :
    ∏ p ∈ P, (1+1/(p:ℚ)^2) ≤ 1096 / 1000 := by
  let w (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  change ∏ p ∈ P, w p ≤ _
  rw [← prod_filter_mul_prod_filter_not P (fun p => p<257) w]
  have head : P.filter (fun p => p<257) ⊆ (range 257).filter (fun p => p.Prime ∧ 5≤p) := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr h',hP _ h⟩
  have h := prod_le_prod_of_subset_of_one_le (f := w) head (fun _ _ => by unfold w; positivity)
    (fun p _ _ => by unfold w; exact le_add_of_nonneg_right (by positivity))
  have t := odd_square_tail (P.filter fun p => ¬p<257)
    (fun p hp => (hP p (mem_filter.mp hp).1).1.odd_of_ne_two (by have := (mem_filter.mp hp).2; omega))
    257 (by decide) (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
  norm_num only [Nat.cast_ofNat, show 2*((257:ℚ)-1)=512 by norm_num,
    show (512:ℚ)-1=511 by norm_num] at t
  exact (mul_le_mul h t (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))
    (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))).trans head_certificate

end Equipo2SquareProduct

/- Independent 128-term prime-product certificates. The block factorization
follows the team's SimpleBudget, with exact rational rounding of each block. -/
namespace Equipo2FourSquare
open Finset
private theorem join_blocks (term : ℕ → ℚ) (n : ℕ) :
    (∏ j ∈ range (128*n), term j) =
      ∏ i ∈ range n, ∏ j ∈ range 128, term (128*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, Nat.mul_succ,prod_range_add,ih]

private theorem block_certificate (i : ℕ) (hi : i<32) :
    let allowed (p : ℕ) : Bool :=
      if p ≤ 63 then decide (p.Prime ∧ 5 ≤ p) else Nat.gcd p (Nat.factorial 63) == 1
    let term (p : ℕ) : ℚ := if allowed p then 1+1/(p:ℚ)^2 else 1
    let caps : List ℕ := [109283132, 100071701, 100022663, 100010575, 100005407, 100004141, 100002748, 100001937, 100001540, 100001154, 100000853, 100000931, 100000746, 100000568, 100000433, 100000405, 100000383, 100000317, 100000322, 100000241, 100000216, 100000253, 100000182, 100000166, 100000133, 100000151, 100000123, 100000162, 100000120, 100000099, 100000112, 100000093]
    (∏ j ∈ range 128, term (128*i+j)) ≤ ((caps[i]?).getD 0 : ℕ)/100000000 := by
  interval_cases i <;> decide +kernel

set_option maxRecDepth 20000 in
theorem prime_square_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5≤p) :
    ∏ p ∈ P, (1+1/(p:ℚ)^2) ≤ 109438/100000 := by
  let allowed (p : ℕ) : Bool :=
    if p ≤ 63 then decide (p.Prime ∧ 5 ≤ p) else Nat.gcd p (Nat.factorial 63) == 1
  have eligible {p : ℕ} (h : p.Prime ∧ 5 ≤ p) : allowed p = true := by
    unfold allowed
    split_ifs with hsmall
    · simpa using h
    · exact beq_iff_eq.mpr (h.1.coprime_iff_not_dvd.mpr (fun hd => hsmall (h.1.dvd_factorial.mp hd)))
  let term (p : ℕ) : ℚ := if allowed p then 1+1/(p:ℚ)^2 else 1
  let caps : List ℕ := [109283132, 100071701, 100022663, 100010575, 100005407, 100004141, 100002748, 100001937, 100001540, 100001154, 100000853, 100000931, 100000746, 100000568, 100000433, 100000405, 100000383, 100000317, 100000322, 100000241, 100000216, 100000253, 100000182, 100000166, 100000133, 100000151, 100000123, 100000162, 100000120, 100000099, 100000112, 100000093]
  let cap (i : ℕ) : ℚ := ((caps[i]?).getD 0 : ℕ)/100000000
  have bnd : ∏ i ∈ range 32, ∏ j ∈ range 128, term (128*i+j) ≤ ∏ i ∈ range 32, cap i := by
    apply prod_le_prod _ (fun i hi => block_certificate i (mem_range.mp hi))
    intro i _
    apply prod_nonneg
    intro j _
    change 0 ≤ (if allowed (128*i+j) then 1+1/((128*i+j:ℕ):ℚ)^2 else 1)
    split <;> positivity
  have cert : (∏ p ∈ (range 4096).filter (fun p => allowed p), (1+1/(p:ℚ)^2)) *
      (8190/8189:ℚ) ≤ 109438/100000 := by
    rw [prod_filter]
    change (∏ p ∈ range (128*32), term p) * _ ≤ _
    rw [join_blocks]
    apply (mul_le_mul_of_nonneg_right bnd (by norm_num : (0:ℚ)≤8190/8189)).trans
    dsimp only [cap,caps]
    decide +kernel
  let w (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  change ∏ p ∈ P, w p ≤ _
  rw [← prod_filter_mul_prod_filter_not P (fun p => p<4096) w]
  have head : P.filter (fun p => p<4096) ⊆ (range 4096).filter (fun p => allowed p) := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr h',eligible (hP _ h)⟩
  have h := prod_le_prod_of_subset_of_one_le (f := w) head (fun _ _ => by unfold w; positivity)
    (fun p _ _ => by unfold w; exact le_add_of_nonneg_right (by positivity))
  have t := Equipo2SquareProduct.odd_square_tail (P.filter fun p => ¬p<4096)
    (fun p hp => (hP p (mem_filter.mp hp).1).1.odd_of_ne_two (by have := (mem_filter.mp hp).2; omega))
    4096 (by decide) (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
  norm_num only [Nat.cast_ofNat, show 2*((4096:ℚ)-1)=8190 by norm_num,
    show (8190:ℚ)-1=8189 by norm_num] at t
  exact (mul_le_mul h t (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))
    (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))).trans cert

end Equipo2FourSquare

/- Products along a graph with unique incoming edges. -/
namespace Equipo2Forest
open Finset

theorem forest_product (P : Finset ℕ) (w G : ℕ → ℚ)
    (pos : ∀ p ∈ P, 0 < w p) (base : ∀ p ∈ P, w p ≤ G p)
    (unique : ∀ c ∈ P, ∀ r ∈ P, ∀ s ∈ P, c ∣ r+1 → c ∣ s+1 → r=s)
    (step : ∀ c ∈ P, ∀ r ∈ P, c ∣ r+1 → w c * G r ≤ G c) :
    (∏ p ∈ P, w p) ≤ ∏ p ∈ P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1), G p := by
  classical
  let L := P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)
  let A := P \ L
  have aP : A ⊆ P := sdiff_subset
  have lP : L ⊆ P := filter_subset _ _
  have next (r : ℕ) (hr : r ∈ A) : ∃ c ∈ P, c ∣ r+1 := by
    by_contra! h
    exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨aP hr,h⟩)
  choose child cm cd using next
  let g (r : ℕ) := if hr : r ∈ A then child r hr else 0
  have gm (r : ℕ) (h : r ∈ A) : g r ∈ P := by simpa [g,h] using cm r h
  have gd (r : ℕ) (h : r ∈ A) : g r ∣ r+1 := by simpa [g,h] using cd r h
  have inj : Set.InjOn g (A : Set ℕ) := by
    intro r hr s hs eq
    apply unique (g r) (gm r hr) r (aP hr) s (aP hs) (gd r hr)
    simpa [eq] using gd s hs
  let I := A.image g
  have iP : I ⊆ P := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact gm _ hr
  have selected : (∏ c ∈ I, w c)*(∏ r ∈ A, G r) ≤ ∏ c ∈ I, G c := by
    dsimp only [I]
    rw [prod_image inj,prod_image inj,←prod_mul_distrib]
    apply prod_le_prod
    · intro r hr
      exact mul_nonneg (pos _ (gm _ hr)).le ((pos _ (aP hr)).trans_le (base _ (aP hr))).le
    · intro r hr
      exact step _ (gm _ hr) _ (aP hr) (gd _ hr)
  have rem : (∏ c ∈ P \ I, w c) ≤ ∏ c ∈ P \ I, G c :=
    prod_le_prod (fun c h => (pos _ (mem_sdiff.mp h).1).le) (fun c h => base _ (mem_sdiff.mp h).1)
  have all : (∏ c ∈ P, w c)*(∏ r ∈ A, G r) ≤ ∏ c ∈ P, G c := by
    rw [←prod_sdiff iP,←prod_sdiff iP (f:=G),mul_assoc]
    exact mul_le_mul rem selected (mul_nonneg
      (prod_nonneg (fun i hi => (pos i (iP hi)).le))
      (prod_nonneg (fun i hi => ((pos i (aP hi)).trans_le (base i (aP hi))).le))) (by
      apply prod_nonneg; intro i hi
      exact ((pos i (mem_sdiff.mp hi).1).trans_le (base i (mem_sdiff.mp hi).1)).le)
  have gp : 0 < ∏ r ∈ A, G r := prod_pos (fun r hr => (pos _ (aP hr)).trans_le (base _ (aP hr)))
  rw [←prod_sdiff lP (f:=G),mul_comm (∏ r ∈ P \ L, G r)] at all
  exact le_of_mul_le_mul_right all gp

end Equipo2Forest

/- Exact abundancy compensated by the square-power factor of every simple prime. -/
namespace AllSimpleCompensation
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p) = 2 := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  calc
    _ = ∏ p ∈ n.primeFactors, ((1 + (p:ℚ)^n.factorization p) / (p:ℚ)^n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p h
      field_simp [hp p h]
      exact add_comm _ _
    _ = (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) /
        (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) := Finset.prod_div_distrib _ _
    _ = (2*(n:ℚ))/n := by
      congr 1
      · exact_mod_cast prod_eq_two_mul hn
      · exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    _ = 2 := by field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn.2.ne']


private theorem base_bound {p k b e : ℕ} (bp : 1≤b) (hp : b≤p) (he : k≤e) :
    1+1/(p:ℚ)^e ≤ 1+1/(b:ℚ)^k := by
  apply add_le_add_right
  apply one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (by omega : 0<b)) _)
  exact_mod_cast (Nat.pow_le_pow_left hp k).trans (Nat.pow_le_pow_right (by omega : 0<p) he)

theorem impossible_relaxed {n : ℕ} {E P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (edef : E=n.primeFactors.filter (fun p => p≠2 ∧ p≠3 ∧ n.factorization p≠1))
    (pdef : P=n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (ha : 15≤n.factorization 2) (he : ¬3∣n ∨ 15≤n.factorization 3)
    (budget : ∏ p∈E∪P,(1+1/(p:ℚ)^2) ≤ 10947/10000)
    (potential : ∏ p∈P,((p:ℚ)*(p+1)/(p^2+1)) ≤
      (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000)*(5000/4999)) : False := by
  have em (p : ℕ) : p∈E ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠3 ∧ n.factorization p≠1 := by simp [edef]
  have pm (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by simp [pdef]
  have large_mem {p : ℕ} (hp : p.Prime) (h : 15≤n.factorization p) : p∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp,?_,hn.2.ne'⟩
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at h
    omega
  have pf2 := large_mem Nat.prime_two ha
  have e3 (hd : 3∣n) : 15≤n.factorization 3 := he.resolve_left (fun no => no hd)
  have ep : Disjoint E P := disjoint_left.mpr (fun p h k => ((em p).mp h).2.2.2 ((pm p).mp k).2.2)
  have two : 2∉E∪P := by simp [edef,pdef]
  have three : 3∉E∪P := by
    by_cases hd : 3∣n
    · have := e3 hd
      simp [edef,pdef]; omega
    · simp [edef,pdef,Nat.factorization_eq_zero_of_not_dvd hd]
  let D := if 3∣n then insert 3 (E∪P) else E∪P
  have parts : n.primeFactors=insert 2 D := by
    by_cases hd : 3∣n
    · have pf3 := large_mem Nat.prime_three (e3 hd)
      ext p
      simp only [D,if_pos hd,mem_insert,mem_union,em,pm]
      grind
    · have no : 3∉n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
      ext p
      simp only [D,if_neg hd,mem_insert,mem_union,em,pm]
      grind
  let c (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  let u (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/(p^2+1)
  have up (p : ℕ) : 0 < u p := by unfold u; positivity
  have cp (p : ℕ) : 0 ≤ c p := by unfold c; positivity
  let c3 : ℚ := if 3∣n then c 3 else 1
  have c3pos : 0 ≤ c3 := by unfold c3; split <;> first | exact cp _ | norm_num
  have eq : c 2*(c3*((∏ p∈E,c p)*(∏ p∈P,(1+1/(p:ℚ)))))=2 := by
    have a := abundancy hn
    change ∏ p∈n.primeFactors,c p = _ at a
    have simple : (∏ p∈P,c p) = ∏ p∈P,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      simp [c,((pm p).mp hp).2.2]
    by_cases hd : 3∣n
    · simpa only [parts,D,if_pos hd,prod_insert (by simp [two] : 2∉insert 3 (E∪P)),
        prod_insert three,prod_union ep,simple,c3] using a
    · simpa only [parts,D,if_neg hd,prod_insert two,prod_union ep,simple,c3,one_mul] using a
  have eb : (∏ p∈E,c p) ≤ ∏ p∈E,u p := by
    apply prod_le_prod (fun p _ => cp p)
    intro p hp
    obtain ⟨pf,_,_,ne⟩ := (em p).mp hp
    have pp := Nat.prime_of_mem_primeFactors pf
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    exact base_bound pp.one_le (le_refl _) (by omega)
  have split_prod : (∏ p∈P,(1+1/(p:ℚ))) = (∏ p∈P,u p)*(∏ p∈P,w p) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors ((pm p).mp hp).1).ne_zero
    have den : (p:ℚ)^2+1≠0 := by positivity
    unfold u w
    field_simp [nz,den]
  have mid := mul_le_mul_of_nonneg_right eb (prod_nonneg (fun p (_ : p∈P) => (by positivity : (0:ℚ)≤1+1/p)))
  conv_rhs at mid => rw [split_prod,←mul_assoc,←prod_union ep]
  have wp : 0 ≤ ∏ p∈P,w p := prod_nonneg (fun p _ => by unfold w; positivity)
  have bound := mid.trans (mul_le_mul budget potential wp (by norm_num))
  have b2 : c 2≤1+1/(2:ℚ)^15 := base_bound (by decide) (le_refl _) ha
  have b3 : c3≤1+1/(3:ℚ)^15 := by
    unfold c3
    split
    · exact base_bound (by decide) (le_refl _) (e3 (by assumption))
    · norm_num
  have whole := mul_le_mul b2 (mul_le_mul b3 bound
    (mul_nonneg (prod_nonneg (fun p _ => cp p)) (prod_nonneg (fun p _ => by positivity))) (by positivity))
    (mul_nonneg c3pos (mul_nonneg (prod_nonneg (fun p _ => cp p)) (prod_nonneg (fun p _ => by positivity)))) (by positivity)
  rw [eq] at whole
  norm_num at whole

theorem impossible {n : ℕ} {E P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (edef : E=n.primeFactors.filter (fun p => p≠2 ∧ p≠3 ∧ n.factorization p≠1))
    (pdef : P=n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (ha : 15≤n.factorization 2) (he : ¬3∣n ∨ 15≤n.factorization 3)
    (budget : ∏ p∈E∪P,(1+1/(p:ℚ)^2) ≤ 10947/10000)
    (potential : ∏ p∈P,((p:ℚ)*(p+1)/(p^2+1)) ≤
      (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000)) : False := by
  apply impossible_relaxed hn edef pdef ha he budget
  exact potential.trans (by norm_num)

end AllSimpleCompensation
/- Distinct prime divisors supplied by nonsimple components of a unitary perfect number. -/
namespace Equipo2External
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem unique_component {n p r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hep : n.factorization p = 1)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (hdr : p ∣ 1+r^n.factorization r) (hds : p ∣ 1+s^n.factorization s) :
    r = s := by
  by_contra hne
  let f (q : ℕ) := 1 + q^n.factorization q
  have hf : ∏ q ∈ n.primeFactors, f q = 2*n := prod_eq_two_mul hn
  have hmem : r ∈ n.primeFactors.erase s := Finset.mem_erase.mpr ⟨hne,hr⟩
  rw [← Finset.mul_prod_erase _ _ hs, ← Finset.mul_prod_erase _ _ hmem] at hf
  have dd : p^2 ∣ 2*n := by
    rw [← hf, ← mul_assoc, pow_two]
    exact dvd_trans (Nat.mul_dvd_mul hds hdr) (dvd_mul_right _ _)
  have v := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
    (by have := hn.2; omega : 2*n ≠ 0)).mp dd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, hep,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2] at v
  omega

theorem charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {T Q : Finset ℕ}
    (ht : T ⊆ n.primeFactors)
    (hq : ∀ p ∈ Q, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1)
    (hdiv : ∀ r ∈ T, ∃ p ∈ Q, p ∣ 1+r^n.factorization r) : T.card ≤ Q.card := by
  classical
  choose g hmem hd using hdiv
  apply Finset.card_le_card_of_injOn (fun r => if hr : r ∈ T then g r hr else 0)
  · intro r hr
    change r ∈ T at hr
    simpa [hr] using hmem r hr
  · intro r hr s hs he
    change r ∈ T at hr
    change s ∈ T at hs
    simp only [dif_pos hr,dif_pos hs] at he
    obtain ⟨hp,hp2,hep⟩ := hq _ (hmem r hr)
    exact unique_component hn hp hp2 hep (ht hr) (ht hs) (hd r hr) (by rw [he]; exact hd s hs)


/- Targets of all components outside P together are bounded by the number of leaves.
This counts the chosen child of each non-leaf in the complement of the targets.
The supply uniqueness argument is from Equipo2Charge. -/
theorem external_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1) :
    (P.filter (fun c => ∃ r ∈ n.primeFactors \ P, c ∣ 1+r^n.factorization r)).card ≤
      (P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)).card := by
  classical
  let X := P.filter (fun c => ∃ r ∈ n.primeFactors \ P, c ∣ 1+r^n.factorization r)
  let L := P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)
  change X.card ≤ L.card
  have h : (P \ L).card ≤ (P \ X).card := by
    apply charge hn (fun p h => (hp p (mem_sdiff.mp h).1).1)
      (fun p h => hp p (mem_sdiff.mp h).1)
    intro r hr
    obtain ⟨hrP,hrL⟩ := mem_sdiff.mp hr
    have hex : ∃ c ∈ P, c ∣ r+1 := by
      by_contra! he
      exact hrL (mem_filter.mpr ⟨hrP,he⟩)
    obtain ⟨c,hc,hd⟩ := hex
    have hd' : c ∣ 1+r^n.factorization r := by simpa [(hp r hrP).2.2,add_comm] using hd
    refine ⟨c,mem_sdiff.mpr ⟨hc,?_⟩,hd'⟩
    intro hm
    obtain ⟨s,hs,hsd⟩ := (mem_filter.mp hm).2
    have eq := unique_component hn (hp c hc).1 (hp c hc).2.1 (hp c hc).2.2
      (hp r hrP).1 (mem_sdiff.mp hs).1 hd' hsd
    exact (mem_sdiff.mp hs).2 (eq ▸ hrP)
  have x : X ⊆ P := filter_subset _ _
  have l : L ⊆ P := filter_subset _ _
  rw [card_sdiff_of_subset l,card_sdiff_of_subset x] at h
  have := card_le_card x
  have := card_le_card l
  omega

theorem external_union {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ((n.primeFactors \ P).biUnion (fun r => (1+r^n.factorization r).primeFactors)).card ≤
      S.card + (P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)).card + 1 := by
  classical
  intro P S
  let X := P.filter (fun c => ∃ r ∈ n.primeFactors \ P, c ∣ 1+r^n.factorization r)
  have hx := external_simple hn P (fun p h => mem_filter.mp h)
  change X.card ≤ _ at hx
  have incl : (n.primeFactors \ P).biUnion (fun r => (1+r^n.factorization r).primeFactors)
      ⊆ insert 2 (S ∪ X) := by
    intro p hp
    obtain ⟨r,hr,hp⟩ := mem_biUnion.mp hp
    by_cases h2 : p=2
    · simp [h2]
    have pr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hdn : p ∣ 2*n := by
      rw [← prod_eq_two_mul hn]
      exact hd.trans (dvd_prod_of_mem _ (mem_sdiff.mp hr).1)
    have hpn : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨pr,(pr.dvd_mul.mp hdn).resolve_left (fun h => h2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left pr.ne_one)),hn.2.ne'⟩
    apply mem_insert_of_mem
    by_cases h1 : n.factorization p = 1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hpn,h2,h1⟩,r,hr,hd⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hpn,h2,h1⟩)
  have bound := (card_le_card incl).trans (card_insert_le 2 (S ∪ X))
  have := card_union_le S X
  omega

theorem three_factor_bound {n B W : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    3 ∈ S → S.card ≤ B → (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
    (1 + 3^n.factorization 3).primeFactors.card ≤ B+W+1 := by
  classical
  intro S P h3 hB hW
  obtain ⟨hm,_,he⟩ := mem_filter.mp h3
  have h3' : 3 ∈ n.primeFactors \ P := mem_sdiff.mpr
    ⟨hm,fun hh => he (mem_filter.mp hh).2.2⟩
  have inc : (1+3^n.factorization 3).primeFactors ⊆
      (n.primeFactors \ P).biUnion (fun r => (1+r^n.factorization r).primeFactors) :=
    fun p hp => mem_biUnion.mpr ⟨3,h3',hp⟩
  exact (card_le_card inc).trans ((external_union hn).trans
    (Nat.add_le_add_right (Nat.add_le_add hB hW) 1))

/- A prime supplied by a component outside P receives no contribution from P. -/
theorem external_not_child {n r t p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    r ∈ P → t ∈ n.primeFactors \ P → r ∣ 1+t^n.factorization t → p ∈ P → ¬r ∣ p+1 := by
  intro P hr ht hd hp hdp
  obtain ⟨hrn,hr2,hr1⟩ := mem_filter.mp hr
  obtain ⟨hpn,_,hp1⟩ := mem_filter.mp hp
  have e := unique_component hn hrn hr2 hr1 (mem_sdiff.mp ht).1 hpn hd
    (by simpa [hp1,add_comm] using hdp)
  exact (mem_sdiff.mp ht).2 (e.symm ▸ hp)

theorem three_not_child {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    3 ∈ S → r ∈ P → r ∣ 1+3^n.factorization 3 → ∀ p ∈ P, ¬r ∣ p+1 := by
  intro S P h3 hr hd p hp
  obtain ⟨hm,_,he⟩ := mem_filter.mp h3
  exact external_not_child hn hr (mem_sdiff.mpr
    ⟨hm,fun h => he (mem_filter.mp h).2.2⟩) hd hp

theorem three_not_chain {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {f m : ℕ → ℕ} (hedge : ∀ j, f (j+1)+1 = m j * f j) :
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    3 ∈ S → r ∈ P → r ∣ 1+3^n.factorization 3 → (∀ i ≤ k, f i ∈ P) →
    ∀ j < k, r ≠ f j := by
  intro S P h3 hr hd hf j hj eq
  apply three_not_child hn h3 hr hd (f (j+1)) (hf _ (by omega))
  rw [eq,hedge]
  exact dvd_mul_left _ _

/- Known distinct roots use up the available leaves, even when they are
not supplied by a specified component. -/
theorem joint_roots {n W : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (D F : Finset ℕ) :
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    D ⊆ P → F ⊆ P → Disjoint D F →
    (∀ r ∈ D ∪ F, ∀ p ∈ P, ¬r ∣ p+1) →
    (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W → D.card + F.card ≤ W := by
  classical
  intro P hD hF dis noinc hw
  let L := P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)
  have sub : D ∪ F ⊆ P := union_subset hD hF
  have h : (P \ L).card ≤ (P \ (D ∪ F)).card := by
    apply charge hn (fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).1)
      (fun p hp => mem_filter.mp (mem_sdiff.mp hp).1)
    intro p hp
    obtain ⟨hP,hL⟩ := mem_sdiff.mp hp
    have hex : ∃ c ∈ P, c ∣ p+1 := by
      by_contra! he
      exact hL (mem_filter.mpr ⟨hP,he⟩)
    obtain ⟨c,hc,hd⟩ := hex
    refine ⟨c,mem_sdiff.mpr ⟨hc,fun h => noinc c h p hP hd⟩,?_⟩
    simpa [(mem_filter.mp hP).2.2,add_comm] using hd
  have l : L ⊆ P := filter_subset _ _
  rw [card_sdiff_of_subset l,card_sdiff_of_subset sub] at h
  have hsub := card_le_card sub
  have := card_le_card l
  rw [card_union_of_disjoint dis] at h hsub
  change L.card ≤ W at hw
  omega

end Equipo2External

/- Product bound for terminal factors beyond a linear cutoff. -/
namespace Equipo2Leaves

theorem leaf_tail (H : ℕ → ℚ) (U : Finset ℕ) (W : ℕ) (card : U.card ≤ W)
    (large : ∀ p ∈ U, 10000*(W+1) < p)
    (nonneg : ∀ p ∈ U, 0 ≤ H p)
    (pointwise : ∀ p ∈ U, H p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) :
    (∏ p ∈ U, H p) ≤ 5000/4999 := by
  let T : ℚ := 10000*((W:ℚ)+1)
  have Tpos : 0 < T := by unfold T; positivity
  have bound (V : Finset ℕ) (sub : V ⊆ U) :
      (∏ p ∈ V, H p) * (T-2*V.card) ≤ T := by
    induction V using Finset.induction_on with
    | empty => simp
    | @insert p V hp ih =>
      have vsub := (Finset.subset_insert p V).trans sub
      have h := ih vsub
      have hh := sub (Finset.mem_insert_self p V)
      have q : T+1 ≤ (p:ℚ) := by
        have := large p hh
        dsimp [T]
        exact_mod_cast (show 10000*(W+1)+1 ≤ p by omega)
      have vc : (V.card:ℚ) ≤ W := by exact_mod_cast (Finset.card_le_card vsub).trans card
      have positive : 0 ≤ T - 2*((V.card:ℚ)+1) := by dsimp [T]; linarith
      have pp : 0 < (p:ℚ)-1 := by linarith
      have step : H p*(T-2*((V.card:ℚ)+1)) ≤ T-2*V.card := by
        calc
          _ ≤ (((p:ℚ)+1)/((p:ℚ)-1))*(T-2*((V.card:ℚ)+1)) :=
            mul_le_mul_of_nonneg_right (pointwise p hh) positive
          _ ≤ _ := by
            rw [div_mul_eq_mul_div,div_le_iff₀ pp]
            nlinarith only [q,(Nat.cast_nonneg V.card : (0:ℚ) ≤ V.card)]
      rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, Nat.cast_add,Nat.cast_one]
      calc
        _ = (∏ x ∈ V, H x) * (H p * (T-2*((V.card:ℚ)+1))) := by ring
        _ ≤ (∏ x ∈ V, H x) * (T-2*V.card) :=
          mul_le_mul_of_nonneg_left step (Finset.prod_nonneg fun x hx => nonneg x (vsub hx))
        _ ≤ _ := h
  have h := bound U (Finset.Subset.refl _)
  have mass : 0 ≤ ∏ x ∈ U, H x := Finset.prod_nonneg nonneg
  have uc : (U.card:ℚ) ≤ W := by exact_mod_cast card
  have coeff : 4999*T ≤ 5000*(T-2*U.card) := by dsimp [T]; linarith
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<4999)).mpr
  apply le_of_mul_le_mul_left (a:=T) _ Tpos
  nlinarith only [mul_le_mul_of_nonneg_left coeff mass,h]

end Equipo2Leaves

/- Sparse rational potential for the normalized terminal-factor bound.
This specialization of the equipo2 certificate for #56734 retains all the bounds needed by three-free simple leaves. The finite certificate checks every exceptional smaller neighbor and returns
to the ordinary potential once the row cutoff is reached. -/


namespace DetailedPotential

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem sparse_potential :
    ∃ G : ℕ → ℚ,
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      (p:ℚ)*(p+1)/((p:ℚ)^2+1) ≤ G p) ∧
    (∀ c r : ℕ, c.Prime → 5 ≤ c → r.Prime → 5 ≤ r → c ∣ r+1 →
      ((c:ℚ)*(c+1)/((c:ℚ)^2+1)) * G r ≤ G c) ∧
    (∀ p : ℕ, G p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) ∧
    G 7 ≤ 12134400/10000000 ∧
    G 13 ≤ 10835000/10000000 ∧
    G 19 ≤ 10933200/10000000 ∧
    G 37 ≤ 10414707/10000000 ∧
    G 43 ≤ 10271845/10000000 ∧
    G 67 ≤ 10174830/10000000 ∧
    G 73 ≤ 10148043/10000000 ∧
    G 103 ≤ 10119936/10000000 := by
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/((p:ℚ)^2+1)
  let ordinary (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let caps (p : ℕ) : ℕ :=
    if p = 5 then 12614500 else
    if p = 7 then 12134400 else
    if p = 11 then 11113800 else
    if p = 13 then 10834285 else
    if p = 17 then 10736200 else
    if p = 19 then 10932566 else
    if p = 23 then 10736200 else
    if p = 29 then 10736200 else
    if p = 37 then 10414707 else
    if p = 43 then 10271845 else
    if p = 67 then 10174830 else
    if p = 73 then 10148043 else
    if p = 101 then 10174830 else
    if p = 103 then 10119936 else
    if p = 257 then 10043823 else
    if p = 401 then 10027433 else
    if p = 617 then 10023573 else
    if p = 823 then 10023573 else
    if p = 1021 then 10012785 else
    if p = 1459 then 10012785 else
    if p = 2467 then 10007379 else
    if p = 2917 then 10005931 else
    if p = 3083 then 10005044 else
    if p = 4933 then 10003325 else
    0
  let cutoff (p : ℕ) : ℕ :=
    if p = 5 then 23 else
    if p = 7 then 25 else
    if p = 11 then 75 else
    if p = 13 then 168 else
    if p = 17 then 116 else
    if p = 19 then 50 else
    if p = 23 then 66 else
    if p = 29 then 53 else
    if p = 37 then 137 else
    if p = 43 then 458 else
    if p = 67 then 731 else
    if p = 73 then 1566 else
    if p = 101 then 264 else
    if p = 103 then 850 else
    if p = 257 then 3966 else
    if p = 401 then 7841 else
    if p = 617 then 2712 else
    if p = 823 then 1752 else
    if p = 1021 then 6674 else
    if p = 1459 then 3373 else
    if p = 2467 then 6015 else
    if p = 2917 then 7991 else
    if p = 3083 then 11107 else
    if p = 4933 then 15410 else
    0
  let row (i : Fin 24) : ℕ := ([5,7,11,13,17,19,23,29,37,43,67,73,101,103,257,401,617,823,1021,1459,2467,2917,3083,4933] : List ℕ)[i.val]?.getD 0
  let bound (p : ℕ) : ℚ := (caps p : ℚ)/10000000
  let G (p : ℕ) := if (∃ i, row i = p) then min (ordinary p) (bound p) else ordinary p
  have upper (p : ℕ) : G p ≤ ordinary p := by
    dsimp [G]; split_ifs <;> simp
  have ord_mono {p r : ℕ} (hp : 1 < p) (hr : p ≤ r) : ordinary r ≤ ordinary p := by
    have hp' : 1 < (p:ℚ) := by exact_mod_cast hp
    have hr' : (p:ℚ) ≤ r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)
      (by linarith : 0 < (p:ℚ)-1)).mpr
    nlinarith
  have cert : ∀ i : Fin 24, let c := row i
      2 ≤ cutoff c ∧ cutoff c < 22*c ∧ w c ≤ bound c ∧
      w c*ordinary (cutoff c) ≤ bound c ∧
      ∀ k : Fin 11, let r := 2*c*k.val-1
        r < cutoff c → 5 ≤ r → r.Prime → w c * G r ≤ bound c := by
    intro i
    fin_cases i <;> decide +kernel
  have plain {c : ℕ} (hc : 5 ≤ c) : w c ≤ ordinary c := by
    have h : (5:ℚ) ≤ c := by exact_mod_cast hc
    apply (div_le_div_iff₀ (by positivity : (0:ℚ)<(c:ℚ)^2+1) (by linarith : 0 < (c:ℚ)-1)).mpr
    nlinarith [sq_nonneg (c:ℚ)]
  have base (p : ℕ) (hp : 5 ≤ p) : w p ≤ G p := by
    dsimp [G]
    split_ifs with h
    · obtain ⟨i,rfl⟩ := h
      exact le_min (plain hp) (cert i).2.2.1
    · exact plain hp
  have step (c r : ℕ) (pc : c.Prime) (hc : 5 ≤ c) (pr : r.Prime) (hr : 5 ≤ r)
      (hd : c ∣ r+1) : w c * G r ≤ G c := by
    have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr (by omega)
    have two : 2 ∣ r+1 := (pr.odd_of_ne_two (by omega)).add_one.two_dvd
    obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd two hd
    have kpos : 0 < k := by
      by_contra! no
      have hz : k=0 := by omega
      simp [hz] at hk
    have grow : 2*c ≤ r+1 := by nlinarith only [hk,Nat.mul_le_mul_left (2*c) kpos]
    have wpos : 0 ≤ w c := by dsimp [w]; positivity
    have weak : w c * G r ≤ ordinary c := by
      have cg : (5:ℚ) ≤ c := by exact_mod_cast hc
      have rg : 2*(c:ℚ) ≤ r+1 := by exact_mod_cast grow
      have rr : (5:ℚ) ≤ r := by exact_mod_cast hr
      apply (mul_le_mul_of_nonneg_left (upper r) wpos).trans
      dsimp [w,ordinary]
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (by exact mul_pos (by positivity) (by linarith) : 0 < ((c:ℚ)^2+1)*((r:ℚ)-1))
        (by linarith : 0 < (c:ℚ)-1)).mpr
      have hrg : 0 ≤ (r:ℚ)+1-2*c := by linarith
      have hfactor : 0 ≤ ((c:ℚ)+1)*((c:ℚ)+1)*((r:ℚ)+1-2*c) := by positivity
      nlinarith only [hfactor,cg,sq_nonneg ((c:ℚ)-1)]
    change w c * G r ≤ (if (∃ i, row i = c) then min (ordinary c) (bound c) else ordinary c)
    split_ifs with h
    · apply le_min weak
      obtain ⟨i,rfl⟩ := h
      by_cases far : cutoff (row i) ≤ r
      · exact ((mul_le_mul_of_nonneg_left (upper r) wpos).trans
          (mul_le_mul_of_nonneg_left (ord_mono (by have := (cert i).1; omega) far) wpos)).trans (cert i).2.2.2.1
      · have tiny : k < 11 := by
          by_contra! big
          have := Nat.mul_le_mul_left (2*row i) big
          have := (cert i).2.1
          omega
        have eq : 2*row i*k-1=r := by omega
        have near := (cert i).2.2.2.2 ⟨k,tiny⟩
        dsimp only at near
        rw [eq] at near
        exact near (by omega) hr pr
    · exact weak
  refine ⟨G,fun p _ hp => base p hp,step,upper,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> decide +kernel

end DetailedPotential

/- A three-free unitary perfect number of large binary valuation needs
twenty-eight terminal simple primes. The certificate checks the four small
potential leaves 7, 19, 31 and 79 against the divisibility conflicts. -/
namespace ThreeFreeLeaves
open Finset

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3000000 in
private theorem exceptions (G V : ℕ → ℚ) (U E : Finset ℕ) (b : ℚ) (k : ℕ)
    (card : U.card≤k) (pos : ∀ p∈U, 0≤G p) (bp : 1≤b)
    (vp : ∀ p∈E, 1≤V p)
    (bound : ∀ p∈U, G p ≤ b * (if p∈E then V p else 1)) :
    ∏ p∈U,G p ≤ b^k * ∏ p∈E,V p := by
  classical
  have a := prod_le_prod pos bound
  rw [prod_mul_distrib,prod_const,prod_ite_mem] at a
  have subset : U∩E⊆E := inter_subset_right
  have p1 := prod_le_prod_of_subset_of_one_le subset
    (fun p hp => (vp p (subset hp)).trans' (by norm_num)) (fun p hp _ => vp p hp)
  exact a.trans (mul_le_mul (pow_le_pow_right₀ bp card) p1
    (prod_nonneg (fun p hp => (vp p (subset hp)).trans' (by norm_num))) (by positivity))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3000000 in
theorem weight_bound (U : Finset ℕ) (G : ℕ → ℚ) (card : U.card≤27)
    (pos : ∀ p∈U, 0≤G p) (info : ∀ p∈U, p.Prime ∧ 5≤p ∧ p%3=1)
    (avoid : ∀ p∈U, ∀ r∈U, ¬p∣r+1)
    (ordinary : ∀ p, G p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
    (g7 : G 7≤12134400/10000000)
    (g13 : G 13≤10835000/10000000)
    (g19 : G 19≤10933200/10000000)
    (g37 : G 37≤10414707/10000000)
    (g43 : G 43≤10271845/10000000)
    (g67 : G 67≤10174830/10000000)
    (g73 : G 73≤10148043/10000000)
    (g103 : G 103≤10119936/10000000)
    : ∏ p∈U,G p ≤ (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
  let b : ℚ := 434/432
  let pivot : Finset ℕ := {7,19,31,79}
  let cap (p : ℕ) : ℚ :=
    if p=7 then 12134400/10000000 else
    if p=13 then 10835000/10000000 else
    if p=19 then 10933200/10000000 else
    if p=37 then 10414707/10000000 else
    if p=43 then 10271845/10000000 else
    if p=67 then 10174830/10000000 else
    if p=73 then 10148043/10000000 else
    if p=103 then 10119936/10000000 else
    ((p:ℚ)+1)/((p:ℚ)-1)
  let V (p : ℕ) : ℚ := max 1 (cap p/b)
  let eligible (J : Finset ℕ) := (range 433).filter (fun p =>
    p.Prime ∧ 5≤p ∧ p%3=1 ∧ (p∈pivot → p∈J) ∧ ∀ r∈J, ¬r∣p+1 ∧ ¬p∣r+1)
  have cert : ∀ J∈pivot.powerset, b^27 * ∏ p∈eligible J,V p ≤
      (126145/100000)*(121344/100000)*(111138/100000)*(107362/100000) := by
    decide +kernel
  let J := U∩pivot
  have jp : J⊆pivot := inter_subset_right
  have ju : J⊆U := inter_subset_left
  have vc (p : ℕ) : G p≤cap p := by
    by_cases h7 : p=7
    · subst p; simpa [cap] using g7
    by_cases h13 : p=13
    · subst p; simpa [cap] using g13
    by_cases h19 : p=19
    · subst p; simpa [cap] using g19
    by_cases h37 : p=37
    · subst p; simpa [cap] using g37
    by_cases h43 : p=43
    · subst p; simpa [cap] using g43
    by_cases h67 : p=67
    · subst p; simpa [cap] using g67
    by_cases h73 : p=73
    · subst p; simpa [cap] using g73
    by_cases h103 : p=103
    · subst p; simpa [cap] using g103
    simpa [cap,h7,h13,h19,h37,h43,h67,h73,h103] using ordinary p
  have h := exceptions G V U (eligible J) b 27 card pos (by norm_num [b]) (fun p _ => le_max_left ..)
    (by
      intro p pu
      by_cases lt : p<433
      · have pJ : p∈eligible J := mem_filter.mpr ⟨mem_range.mpr lt,(info p pu).1,
          (info p pu).2.1,(info p pu).2.2,(fun hp => mem_inter.mpr ⟨pu,hp⟩),
          fun r rj => ⟨avoid r (ju rj) p pu,avoid p pu r (ju rj)⟩⟩
        rw [if_pos pJ]
        apply (vc p).trans
        have z := mul_le_mul_of_nonneg_left (le_max_right 1 (cap p/b)) (show 0≤b by norm_num [b])
        calc cap p = b*(cap p/b) := by field_simp [show b≠0 by norm_num [b]]
             _ ≤ b*V p := z
      · have no : p∉eligible J := fun hp => lt (mem_range.mp (mem_filter.mp hp).1)
        rw [if_neg no,mul_one]
        apply (ordinary p).trans
        have high : (433:ℚ)≤p := by exact_mod_cast (le_of_not_gt lt)
        apply (div_le_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr
        dsimp [b]
        linarith)
  exact h.trans (cert J (mem_powerset.mpr jp))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3000000 in
theorem twenty_eight_small {n W : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3∣n) (high : 15≤n.factorization 2) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let L := P.filter (fun r => ∀ c∈P, ¬c∣r+1)
    L.card≤W → 28≤(L.filter (fun r => r≤10000*(W+1))).card := by
  classical
  intro P L count
  let E := n.primeFactors.filter (fun p => p≠2 ∧ p≠3 ∧ n.factorization p≠1)
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/(p^2+1)
  have least {p : ℕ} (pr : p.Prime) (p2 : p≠2) (p3 : p≠3) : 5≤p := by
    have hp := pr.two_le
    by_contra! lo
    exact (by decide : ¬Nat.Prime 4) ((show p=4 by omega) ▸ pr)
  have info (p : ℕ) (hp : p∈P) : p.Prime ∧ 5≤p ∧ p%3=1 := by
    obtain ⟨pf,p2,pe⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors pf
    have dn := Nat.dvd_of_mem_primeFactors pf
    have zero : ¬3∣p := fun h => absent (h.trans dn)
    have p3 : p≠3 := by rintro rfl; exact zero (dvd_refl _)
    have d : p+1∣2*n := by
      rw [←OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      have dv := dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) pf
      simpa only [pe,pow_one,Nat.add_comm 1 p] using dv
    have two : ¬3∣p+1 := fun h => absent ((Nat.prime_three.dvd_mul.mp (h.trans d)).resolve_left (by decide))
    exact ⟨pr,least pr p2 p3,by omega⟩
  obtain ⟨G,base,edge,ordinary,g7,g13,g19,g37,g43,g67,g73,g103⟩ := DetailedPotential.sparse_potential
  have wpos (p : ℕ) (h : p∈P) : 0<w p := by
    have pp : 0<(p:ℚ) := by exact_mod_cast (info p h).1.pos
    dsimp [w]; positivity
  have graph := Equipo2Forest.forest_product P w G wpos
    (fun p hp => base p (info p hp).1 (info p hp).2.1)
    (by
      intro c hc r hr s hs dr ds
      obtain ⟨cn,c2,ce⟩ := mem_filter.mp hc
      obtain ⟨rn,_,re⟩ := mem_filter.mp hr
      obtain ⟨sn,_,se⟩ := mem_filter.mp hs
      exact Equipo2External.unique_component hn cn c2 ce rn sn
        (by simpa [re,add_comm] using dr) (by simpa [se,add_comm] using ds))
    (fun c hc r hr dv => edge c r (info c hc).1 (info c hc).2.1 (info r hr).1 (info r hr).2.1 dv)
  have lp : L⊆P := filter_subset .. 
  let U := L.filter (fun r => r≤10000*(W+1))
  let T := L.filter (fun r => ¬r≤10000*(W+1))
  have ul : U⊆L := filter_subset .. 
  have tl : T⊆L := filter_subset .. 
  have ug (p : ℕ) (h : p∈L) : 0≤G p :=
    (wpos p (lp h)).le.trans (base p (info p (lp h)).1 (info p (lp h)).2.1)
  by_contra! few
  have cutoff := weight_bound U G (by change U.card<28 at few; omega)
    (fun p h => ug p (ul h)) (fun p h => info p (lp (ul h)))
    (fun p hp r hr => (mem_filter.mp (ul hr)).2 p (lp (ul hp)))
    ordinary g7 g13 g19 g37 g43 g67 g73 g103
  have tail := Equipo2Leaves.leaf_tail G T W ((card_le_card tl).trans count)
    (fun p h => lt_of_not_ge (mem_filter.mp h).2) (fun p h => ug p (tl h)) (fun p _ => ordinary p)
  have split : (∏ p∈U,G p)*(∏ p∈T,G p)=∏ p∈L,G p := prod_filter_mul_prod_filter_not L _ G
  have total := graph.trans (split ▸ mul_le_mul cutoff tail
    (prod_nonneg (fun p h => ug p (tl h))) (by norm_num))
  apply AllSimpleCompensation.impossible_relaxed (E:=E) (P:=P) hn rfl rfl high (.inl absent) _ total
  apply (Equipo2FourSquare.prime_square_product (E∪P) ?_).trans (by norm_num)
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨pn,p2,p3,_⟩ := mem_filter.mp h
    have pr := Nat.prime_of_mem_primeFactors pn
    exact ⟨pr,least pr p2 p3⟩
  · exact ⟨(info p h).1,(info p h).2.1⟩

set_option maxRecDepth 150000 in
set_option maxHeartbeats 3000000 in
theorem twenty_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (absent : ¬3∣n) (high : 15≤n.factorization 2) :
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    28≤(P.filter (fun r => ∀ c∈P, ¬c∣r+1)).card := by
  intro P
  let L := P.filter (fun r => ∀ c∈P, ¬c∣r+1)
  have small := twenty_eight_small (W:=L.card) hn absent high (le_refl _)
  exact small.trans (card_le_card (filter_subset ..))

end ThreeFreeLeaves

/- Product descent at a simple supplier in the progression 67 modulo 102. -/
namespace Equipo2SpecialDescent
open Finset

/- The entire product of the simple odd factors is removed at once. -/
theorem cofactor {q D : ℕ} (qclass : q%102=67) (dclass : D%3=1)
    (coprime : Nat.Coprime D 34) (dvd : D∣q+1) :
    ∃ k : ℕ, q+1 = (102*k+68)*D := by
  have hd : 34∣q+1 := by omega
  obtain ⟨w,hw⟩ := coprime.mul_dvd_of_dvd_of_dvd dvd hd
  have dmod : D ≡ 1 [MOD 3] := dclass
  have v := dmod.mul_right (34*w)
  change (D*(34*w))%3=(1*(34*w))%3 at v
  rw [←Nat.mul_assoc,←hw,one_mul] at v
  have qmod : (q+1)%3=2 := by omega
  rw [qmod] at v
  refine ⟨w/3,?_⟩
  have h : 34*w=102*(w/3)+68 := by omega
  rw [hw,Nat.mul_assoc,h,Nat.mul_comm]

theorem product_descent {q : ℕ} (qclass : q%102=67) (T : Finset ℕ)
    (prime : ∀ p ∈ T, p.Prime) (simpleClass : ∀ p ∈ T, p%3=1)
    (donates : ∀ p ∈ T, p∣q+1) :
    ∃ k : ℕ, q+1 = (102*k+68) * ∏ p ∈ T, p := by
  have odd (p : ℕ) (hp : p∈T) : Nat.Coprime p 34 := by
    apply (Nat.Prime.coprime_iff_not_dvd (prime p hp)).mpr
    intro div
    have split : p∣2 ∨ p∣17 := (prime p hp).dvd_mul.mp (by simpa using div : p∣2*17)
    have hv := simpleClass p hp
    rcases split with h|h
    · have := (Nat.prime_dvd_prime_iff_eq (prime p hp) Nat.prime_two).mp h
      omega
    · have := (Nat.prime_dvd_prime_iff_eq (prime p hp) (by decide : Nat.Prime 17)).mp h
      omega
  have disjoint := (Nat.coprime_prod_left_iff (t:=T) (s:=fun p => p) (x:=34)).mpr odd
  have dclass : (∏ p ∈ T, p) ≡ 1 [MOD 3] := by
    calc (∏ p ∈ T, p) ≡ ∏ _p ∈ T, 1 [MOD 3] := Nat.ModEq.prod fun p hp => simpleClass p hp
         _ = _ := by simp
  apply cofactor qclass dclass disjoint
  have sub : T ⊆ (q+1).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨prime p hp,donates p hp,Nat.succ_ne_zero _⟩
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd _)

end Equipo2SpecialDescent

namespace SourceResidues

private theorem power_order {q : ℕ} [Fact q.Prime] (hq : 2 < q)
    (x : ZMod q) (k : ℕ) (h : x ^ 2 ^ k = -1) : 2 ^ (k + 1) ∣ q - 1 := by
  have htwo : (2 : ZMod q) ≠ 0 := by
    have hnd : ¬ q ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hq
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 q).mp hnd
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro hh
    apply htwo
    linear_combination -hh
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (by positivity : 2 ^ k ≠ 0)] at h
    exact one_ne_zero (by linear_combination h : (1 : ZMod q) = 0)
  have horder : orderOf x = 2 ^ (k+1) := by
    apply orderOf_eq_prime_pow (p := 2) (n := k)
    · simpa [h] using hne
    · rw [pow_succ, pow_mul, h]
      norm_num
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one hx

private theorem neg_pow {q b a : ℕ} (h : q ∣ b ^ a + 1) : (b : ZMod q) ^ a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
  push_cast at hz
  linear_combination hz

theorem binary {q a : ℕ} (hq : q.Prime) (hs : q % 102 = 67)
    (ha : a % 8 = 4) (hd : q ∣ 2 ^ a + 1) : q % 16 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hlarge : 2 < q := by omega
  obtain ⟨u,hu⟩ : 4 ∣ a := by exact ⟨a/4, by omega⟩
  have h := neg_pow hd
  norm_num at h
  have h4 : ((2 : ZMod q)^u)^4 = -1 := by
    rw [←pow_mul, mul_comm, ←hu]; exact h
  have hd8 := power_order hlarge ((2 : ZMod q)^u) 2 h4
  norm_num at hd8
  obtain ⟨t, ht⟩ := (ZMod.exists_sq_eq_two_iff (by omega : q ≠ 2)).mpr (Or.inl (by omega))
  have h8 : (t^u)^8 = -1 := by
    calc
      _ = ((t*t)^u)^4 := by ring
      _ = _ := by rw [←ht]; exact h4
  have hd16 := power_order hlarge (t^u) 3 h8
  norm_num at hd16
  omega

theorem seventeen {q e : ℕ} (hq : q.Prime) (hs : q % 102 = 67)
    (he : e % 11084 = 5542) (hd : q ∣ 17 ^ e + 1) : q % 8 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hlarge : 2 < q := by omega
  have hc : (q : ZMod 17) = 16 := by
    rw [← ZMod.natCast_mod q 17]
    rw [show q % 17 = 16 by omega]
    rfl
  have hsquare : IsSquare (q : ZMod 17) := ⟨4, by rw [hc]; decide⟩
  obtain ⟨t,ht⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=17) (q:=q) (by decide) (by omega)).mp hsquare
  norm_num at ht
  obtain ⟨u,hu⟩ : 2 ∣ e := ⟨e/2, by omega⟩
  have h := neg_pow hd
  norm_num at h
  have h4 : (t^u)^4 = -1 := by
    calc
      _ = ((t*t)^u)^2 := by ring
      _ = _ := by rw [←ht, ←pow_mul, mul_comm, ←hu]; exact h
  have hd8 := power_order hlarge (t^u) 2 h4
  norm_num at hd8
  omega

theorem binary_crt {q a : ℕ} (hq : q.Prime) (hs : q % 102 = 67)
    (ha : a % 8 = 4) (hd : q ∣ 2 ^ a + 1) : q % 816 = 577 := by
  have := binary hq hs ha hd
  omega

theorem seventeen_crt {q e : ℕ} (hq : q.Prime) (hs : q % 102 = 67)
    (he : e % 11084 = 5542) (hd : q ∣ 17 ^ e + 1) : q % 408 = 169 := by
  have := seventeen hq hs he hd
  omega

end SourceResidues

namespace BinarySieve

/- Byte-wise modular exponentiation and correctness follow the certificate of @PastaPastaPasta in PR #60127, adapted from @aroth01. -/
private theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → (fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    change ((fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) v f b (e / 256) ^ 256 * b ^ (e % 256)) % v = _
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

private theorem prime_from (p b fuel : ℕ) (f : List (ℕ × ℕ))
    (hp : 1 < p) (hf : p < 256^fuel) (hfact : p - 1 = (f.map (fun pe => pe.1 ^ pe.2)).prod)
    (hpr : ∀ pe ∈ f, Nat.Prime pe.1)
    (hfull : (fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) p fuel b (p-1) = 1)
    (ht : f.all (fun pe => (fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) p fuel b ((p-1)/pe.1) != 1) = true) :
    Nat.Prime p := by
  have aux (e : ℕ) (he : e < 256^fuel) : ((fun (v f b e : ℕ) => Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1 % v) (fun _ old t => old (t / 256) ^ 256 * b ^ (t % 256) % v) f e) p fuel b e : ZMod p) = (b : ZMod p)^e := by
    rw [powMod_eq p fuel b e he, ZMod.natCast_mod, Nat.cast_pow]
  apply lucas_primality p (b : ZMod p)
  · rw [← aux (p-1) (by omega), hfull, Nat.cast_one]
  · intro q hq hd
    rw [hfact] at hd
    obtain ⟨x,hx,hdx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨pe,hpe,rfl⟩ := List.mem_map.mp hx
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hpr pe hpe)).mp (hq.dvd_of_dvd_pow hdx)
    subst q
    intro hh
    have he := lt_of_le_of_lt (Nat.div_le_self (p-1) pe.1) (show p-1 < 256^fuel by omega)
    rw [← aux _ he] at hh
    have hz := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by simpa only [Nat.cast_one] using hh)
    have hh' := List.all_eq_true.mp ht pe hpe
    simp only [bne_iff_ne] at hh'
    apply hh'
    have cross := powMod_eq p fuel b _ he
    dsimp only at cross
    rw [cross] at hz ⊢
    simpa only [Nat.mod_mod, Nat.mod_eq_of_lt hp] using hz

private theorem remove_factors {b r : ℕ} (L : List ℕ) (h : 2^b+1 = L.prod*r)
    (hr : 0 < r) (hsmall : 2*r < 34^37)
    (hp : ∀ p ∈ L, Nat.Prime p ∧ p % 816 ≠ 577)
    (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^b+1) :
    2*(∏ q ∈ U, q) < 34^37 := by
  have hh := Finset.prod_primes_dvd r (fun q hq => (hu q hq).1.prime) (fun q hq => by
    obtain ⟨prime, eqn, hd⟩ := hu q hq
    rw [h] at hd
    refine (prime.dvd_mul.mp hd).resolve_left ?_
    intro hL
    obtain ⟨p,hpL,hqp⟩ := (Prime.dvd_prod_iff prime.prime).mp hL
    have := (Nat.prime_dvd_prime_iff_eq prime (hp p hpL).1).mp hqp
    exact (hp p hpL).2 (this ▸ eqn))
  have hb := Nat.le_of_dvd hr hh
  omega





set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_10247 : Nat.Prime 10247 := by
  apply prime_from 10247 5 2 [(2, 1), (47, 1), (109, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_10331 : Nat.Prime 10331 := by
  apply prime_from 10331 2 2 [(2, 1), (5, 1), (1033, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_10333 : Nat.Prime 10333 := by
  apply prime_from 10333 5 2 [(2, 2), (3, 2), (7, 1), (41, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_10909 : Nat.Prime 10909 := by
  apply prime_from 10909 2 2 [(2, 2), (3, 3), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_10937 : Nat.Prime 10937 := by
  apply prime_from 10937 3 2 [(2, 3), (1367, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11261 : Nat.Prime 11261 := by
  apply prime_from 11261 2 2 [(2, 2), (5, 1), (563, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11299 : Nat.Prime 11299 := by
  apply prime_from 11299 3 2 [(2, 1), (3, 1), (7, 1), (269, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11329 : Nat.Prime 11329 := by
  apply prime_from 11329 7 2 [(2, 6), (3, 1), (59, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11701 : Nat.Prime 11701 := by
  apply prime_from 11701 6 2 [(2, 2), (3, 2), (5, 2), (13, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11717 : Nat.Prime 11717 := by
  apply prime_from 11717 2 2 [(2, 2), (29, 1), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11801 : Nat.Prime 11801 := by
  apply prime_from 11801 3 2 [(2, 3), (5, 2), (59, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11953 : Nat.Prime 11953 := by
  apply prime_from 11953 5 2 [(2, 4), (3, 2), (83, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11969 : Nat.Prime 11969 := by
  apply prime_from 11969 3 2 [(2, 6), (11, 1), (17, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12253 : Nat.Prime 12253 := by
  apply prime_from 12253 2 2 [(2, 2), (3, 1), (1021, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12413 : Nat.Prime 12413 := by
  apply prime_from 12413 2 2 [(2, 2), (29, 1), (107, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12473 : Nat.Prime 12473 := by
  apply prime_from 12473 3 2 [(2, 3), (1559, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12479 : Nat.Prime 12479 := by
  apply prime_from 12479 23 2 [(2, 1), (17, 1), (367, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12637 : Nat.Prime 12637 := by
  apply prime_from 12637 2 2 [(2, 2), (3, 5), (13, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12697 : Nat.Prime 12697 := by
  apply prime_from 12697 7 2 [(2, 3), (3, 1), (23, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12823 : Nat.Prime 12823 := by
  apply prime_from 12823 3 2 [(2, 1), (3, 1), (2137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12899 : Nat.Prime 12899 := by
  apply prime_from 12899 2 2 [(2, 1), (6449, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_13121 : Nat.Prime 13121 := by
  apply prime_from 13121 7 2 [(2, 6), (5, 1), (41, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_13553 : Nat.Prime 13553 := by
  apply prime_from 13553 3 2 [(2, 4), (7, 1), (11, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_13903 : Nat.Prime 13903 := by
  apply prime_from 13903 3 2 [(2, 1), (3, 1), (7, 1), (331, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_13921 : Nat.Prime 13921 := by
  apply prime_from 13921 7 2 [(2, 5), (3, 1), (5, 1), (29, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_13963 : Nat.Prime 13963 := by
  apply prime_from 13963 3 2 [(2, 1), (3, 1), (13, 1), (179, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14153 : Nat.Prime 14153 := by
  apply prime_from 14153 3 2 [(2, 3), (29, 1), (61, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14159 : Nat.Prime 14159 := by
  apply prime_from 14159 13 2 [(2, 1), (7079, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14407 : Nat.Prime 14407 := by
  apply prime_from 14407 19 2 [(2, 1), (3, 1), (7, 4)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14437 : Nat.Prime 14437 := by
  apply prime_from 14437 5 2 [(2, 2), (3, 2), (401, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14561 : Nat.Prime 14561 := by
  apply prime_from 14561 6 2 [(2, 5), (5, 1), (7, 1), (13, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14923 : Nat.Prime 14923 := by
  apply prime_from 14923 2 2 [(2, 1), (3, 2), (829, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14947 : Nat.Prime 14947 := by
  apply prime_from 14947 2 2 [(2, 1), (3, 1), (47, 1), (53, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_15739 : Nat.Prime 15739 := by
  apply prime_from 15739 2 2 [(2, 1), (3, 1), (43, 1), (61, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_16519 : Nat.Prime 16519 := by
  apply prime_from 16519 3 2 [(2, 1), (3, 1), (2753, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_16633 : Nat.Prime 16633 := by
  apply prime_from 16633 15 2 [(2, 3), (3, 3), (7, 1), (11, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_16657 : Nat.Prime 16657 := by
  apply prime_from 16657 5 2 [(2, 4), (3, 1), (347, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_17183 : Nat.Prime 17183 := by
  apply prime_from 17183 5 2 [(2, 1), (11, 2), (71, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_17333 : Nat.Prime 17333 := by
  apply prime_from 17333 2 2 [(2, 2), (7, 1), (619, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_18089 : Nat.Prime 18089 := by
  apply prime_from 18089 3 2 [(2, 3), (7, 1), (17, 1), (19, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_19433 : Nat.Prime 19433 := by
  apply prime_from 19433 3 2 [(2, 3), (7, 1), (347, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_20411 : Nat.Prime 20411 := by
  apply prime_from 20411 6 2 [(2, 1), (5, 1), (13, 1), (157, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_20663 : Nat.Prime 20663 := by
  apply prime_from 20663 5 2 [(2, 1), (10331, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_10331

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_21169 : Nat.Prime 21169 := by
  apply prime_from 21169 13 2 [(2, 4), (3, 3), (7, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_21211 : Nat.Prime 21211 := by
  apply prime_from 21211 2 2 [(2, 1), (3, 1), (5, 1), (7, 1), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_22133 : Nat.Prime 22133 := by
  apply prime_from 22133 2 2 [(2, 2), (11, 1), (503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_22283 : Nat.Prime 22283 := by
  apply prime_from 22283 2 2 [(2, 1), (13, 1), (857, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_23197 : Nat.Prime 23197 := by
  apply prime_from 23197 2 2 [(2, 2), (3, 1), (1933, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_23269 : Nat.Prime 23269 := by
  apply prime_from 23269 6 2 [(2, 2), (3, 1), (7, 1), (277, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_23339 : Nat.Prime 23339 := by
  apply prime_from 23339 2 2 [(2, 1), (7, 1), (1667, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_23827 : Nat.Prime 23827 := by
  apply prime_from 23827 2 2 [(2, 1), (3, 1), (11, 1), (19, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_24001 : Nat.Prime 24001 := by
  apply prime_from 24001 14 2 [(2, 6), (3, 1), (5, 3)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_24071 : Nat.Prime 24071 := by
  apply prime_from 24071 11 2 [(2, 1), (5, 1), (29, 1), (83, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_24943 : Nat.Prime 24943 := by
  apply prime_from 24943 5 2 [(2, 1), (3, 1), (4157, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_24989 : Nat.Prime 24989 := by
  apply prime_from 24989 2 2 [(2, 2), (6247, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_25301 : Nat.Prime 25301 := by
  apply prime_from 25301 3 2 [(2, 2), (5, 2), (11, 1), (23, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_26959 : Nat.Prime 26959 := by
  apply prime_from 26959 6 2 [(2, 1), (3, 1), (4493, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_27031 : Nat.Prime 27031 := by
  apply prime_from 27031 6 2 [(2, 1), (3, 1), (5, 1), (17, 1), (53, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_27407 : Nat.Prime 27407 := by
  apply prime_from 27407 5 2 [(2, 1), (71, 1), (193, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_27481 : Nat.Prime 27481 := by
  apply prime_from 27481 7 2 [(2, 3), (3, 1), (5, 1), (229, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_27673 : Nat.Prime 27673 := by
  apply prime_from 27673 11 2 [(2, 3), (3, 1), (1153, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_28751 : Nat.Prime 28751 := by
  apply prime_from 28751 14 2 [(2, 1), (5, 4), (23, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_28949 : Nat.Prime 28949 := by
  apply prime_from 28949 2 2 [(2, 2), (7237, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_29761 : Nat.Prime 29761 := by
  apply prime_from 29761 17 2 [(2, 6), (3, 1), (5, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_30817 : Nat.Prime 30817 := by
  apply prime_from 30817 5 2 [(2, 5), (3, 2), (107, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_31393 : Nat.Prime 31393 := by
  apply prime_from 31393 5 2 [(2, 5), (3, 2), (109, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_31643 : Nat.Prime 31643 := by
  apply prime_from 31643 2 2 [(2, 1), (13, 1), (1217, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_33037 : Nat.Prime 33037 := by
  apply prime_from 33037 2 2 [(2, 2), (3, 1), (2753, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_33403 : Nat.Prime 33403 := by
  apply prime_from 33403 3 2 [(2, 1), (3, 1), (19, 1), (293, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_33703 : Nat.Prime 33703 := by
  apply prime_from 33703 5 2 [(2, 1), (3, 1), (41, 1), (137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_33791 : Nat.Prime 33791 := by
  apply prime_from 33791 7 2 [(2, 1), (5, 1), (31, 1), (109, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_34367 : Nat.Prime 34367 := by
  apply prime_from 34367 5 2 [(2, 1), (17183, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_17183

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_36629 : Nat.Prime 36629 := by
  apply prime_from 36629 2 2 [(2, 2), (9157, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_38737 : Nat.Prime 38737 := by
  apply prime_from 38737 5 2 [(2, 4), (3, 2), (269, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_38767 : Nat.Prime 38767 := by
  apply prime_from 38767 5 2 [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_40063 : Nat.Prime 40063 := by
  apply prime_from 40063 3 2 [(2, 1), (3, 1), (11, 1), (607, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_40559 : Nat.Prime 40559 := by
  apply prime_from 40559 7 2 [(2, 1), (7, 1), (2897, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_40763 : Nat.Prime 40763 := by
  apply prime_from 40763 2 2 [(2, 1), (89, 1), (229, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_40823 : Nat.Prime 40823 := by
  apply prime_from 40823 5 2 [(2, 1), (20411, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_20411

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_42641 : Nat.Prime 42641 := by
  apply prime_from 42641 3 2 [(2, 4), (5, 1), (13, 1), (41, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_42649 : Nat.Prime 42649 := by
  apply prime_from 42649 11 2 [(2, 3), (3, 1), (1777, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_44267 : Nat.Prime 44267 := by
  apply prime_from 44267 2 2 [(2, 1), (22133, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_22133

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_45281 : Nat.Prime 45281 := by
  apply prime_from 45281 3 2 [(2, 5), (5, 1), (283, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_45697 : Nat.Prime 45697 := by
  apply prime_from 45697 10 2 [(2, 7), (3, 1), (7, 1), (17, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_46307 : Nat.Prime 46307 := by
  apply prime_from 46307 2 2 [(2, 1), (13, 2), (137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_46679 : Nat.Prime 46679 := by
  apply prime_from 46679 17 2 [(2, 1), (23339, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_23339

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_46751 : Nat.Prime 46751 := by
  apply prime_from 46751 11 2 [(2, 1), (5, 3), (11, 1), (17, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_48341 : Nat.Prime 48341 := by
  apply prime_from 48341 3 2 [(2, 2), (5, 1), (2417, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_49481 : Nat.Prime 49481 := by
  apply prime_from 49481 3 2 [(2, 3), (5, 1), (1237, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_49957 : Nat.Prime 49957 := by
  apply prime_from 49957 5 2 [(2, 2), (3, 1), (23, 1), (181, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_51133 : Nat.Prime 51133 := by
  apply prime_from 51133 2 2 [(2, 2), (3, 1), (4261, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_51521 : Nat.Prime 51521 := by
  apply prime_from 51521 3 2 [(2, 6), (5, 1), (7, 1), (23, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_55073 : Nat.Prime 55073 := by
  apply prime_from 55073 3 2 [(2, 5), (1721, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_59393 : Nat.Prime 59393 := by
  apply prime_from 59393 5 2 [(2, 11), (29, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_59627 : Nat.Prime 59627 := by
  apply prime_from 59627 2 2 [(2, 1), (7, 1), (4259, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_60457 : Nat.Prime 60457 := by
  apply prime_from 60457 13 2 [(2, 3), (3, 1), (11, 1), (229, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_61657 : Nat.Prime 61657 := by
  apply prime_from 61657 5 2 [(2, 3), (3, 1), (7, 1), (367, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_61681 : Nat.Prime 61681 := by
  apply prime_from 61681 29 2 [(2, 4), (3, 1), (5, 1), (257, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_62761 : Nat.Prime 62761 := by
  apply prime_from 62761 7 2 [(2, 3), (3, 1), (5, 1), (523, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_63439 : Nat.Prime 63439 := by
  apply prime_from 63439 3 2 [(2, 1), (3, 1), (97, 1), (109, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_65309 : Nat.Prime 65309 := by
  apply prime_from 65309 2 2 [(2, 2), (29, 1), (563, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_65497 : Nat.Prime 65497 := by
  apply prime_from 65497 7 2 [(2, 3), (3, 1), (2729, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_65537 : Nat.Prime 65537 := by
  apply prime_from 65537 3 3 [(2, 16)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_67741 : Nat.Prime 67741 := by
  apply prime_from 67741 6 3 [(2, 2), (3, 1), (5, 1), (1129, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_68473 : Nat.Prime 68473 := by
  apply prime_from 68473 10 3 [(2, 3), (3, 3), (317, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_72251 : Nat.Prime 72251 := by
  apply prime_from 72251 7 3 [(2, 1), (5, 3), (17, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_73259 : Nat.Prime 73259 := by
  apply prime_from 73259 2 3 [(2, 1), (36629, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_36629

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_75041 : Nat.Prime 75041 := by
  apply prime_from 75041 3 3 [(2, 5), (5, 1), (7, 1), (67, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_80341 : Nat.Prime 80341 := by
  apply prime_from 80341 2 3 [(2, 2), (3, 1), (5, 1), (13, 1), (103, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_81647 : Nat.Prime 81647 := by
  apply prime_from 81647 5 3 [(2, 1), (40823, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_40823

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_82129 : Nat.Prime 82129 := by
  apply prime_from 82129 13 3 [(2, 4), (3, 1), (29, 1), (59, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_84961 : Nat.Prime 84961 := by
  apply prime_from 84961 11 3 [(2, 5), (3, 2), (5, 1), (59, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_85607 : Nat.Prime 85607 := by
  apply prime_from 85607 5 3 [(2, 1), (23, 1), (1861, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_90289 : Nat.Prime 90289 := by
  apply prime_from 90289 23 3 [(2, 4), (3, 3), (11, 1), (19, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_90599 : Nat.Prime 90599 := by
  apply prime_from 90599 11 3 [(2, 1), (97, 1), (467, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_90841 : Nat.Prime 90841 := by
  apply prime_from 90841 17 3 [(2, 3), (3, 1), (5, 1), (757, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_92353 : Nat.Prime 92353 := by
  apply prime_from 92353 5 3 [(2, 6), (3, 1), (13, 1), (37, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_93077 : Nat.Prime 93077 := by
  apply prime_from 93077 2 3 [(2, 2), (23269, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_23269

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_93503 : Nat.Prime 93503 := by
  apply prime_from 93503 5 3 [(2, 1), (46751, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_46751

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_97583 : Nat.Prime 97583 := by
  apply prime_from 97583 5 3 [(2, 1), (97, 1), (503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_99133 : Nat.Prime 99133 := by
  apply prime_from 99133 2 3 [(2, 2), (3, 1), (11, 1), (751, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_103919 : Nat.Prime 103919 := by
  apply prime_from 103919 7 3 [(2, 1), (223, 1), (233, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_107837 : Nat.Prime 107837 := by
  apply prime_from 107837 2 3 [(2, 2), (26959, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_26959

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_109121 : Nat.Prime 109121 := by
  apply prime_from 109121 3 3 [(2, 6), (5, 1), (11, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_114689 : Nat.Prime 114689 := by
  apply prime_from 114689 3 3 [(2, 14), (7, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_123269 : Nat.Prime 123269 := by
  apply prime_from 123269 2 3 [(2, 2), (30817, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_30817

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_126097 : Nat.Prime 126097 := by
  apply prime_from 126097 5 3 [(2, 4), (3, 1), (37, 1), (71, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_127681 : Nat.Prime 127681 := by
  apply prime_from 127681 13 3 [(2, 6), (3, 1), (5, 1), (7, 1), (19, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_133541 : Nat.Prime 133541 := by
  apply prime_from 133541 2 3 [(2, 2), (5, 1), (11, 1), (607, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_137089 : Nat.Prime 137089 := by
  apply prime_from 137089 11 3 [(2, 7), (3, 2), (7, 1), (17, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_143537 : Nat.Prime 143537 := by
  apply prime_from 143537 3 3 [(2, 4), (8971, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_148961 : Nat.Prime 148961 := by
  apply prime_from 148961 3 3 [(2, 5), (5, 1), (7, 2), (19, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_155569 : Nat.Prime 155569 := by
  apply prime_from 155569 13 3 [(2, 4), (3, 1), (7, 1), (463, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_169777 : Nat.Prime 169777 := by
  apply prime_from 169777 5 3 [(2, 4), (3, 4), (131, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_170179 : Nat.Prime 170179 := by
  apply prime_from 170179 2 3 [(2, 1), (3, 1), (113, 1), (251, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_174907 : Nat.Prime 174907 := by
  apply prime_from 174907 3 3 [(2, 1), (3, 3), (41, 1), (79, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_180071 : Nat.Prime 180071 := by
  apply prime_from 180071 17 3 [(2, 1), (5, 1), (11, 1), (1637, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_180361 : Nat.Prime 180361 := by
  apply prime_from 180361 21 3 [(2, 3), (3, 3), (5, 1), (167, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_187507 : Nat.Prime 187507 := by
  apply prime_from 187507 3 3 [(2, 1), (3, 2), (11, 1), (947, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_192613 : Nat.Prime 192613 := by
  apply prime_from 192613 2 3 [(2, 2), (3, 1), (7, 1), (2293, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_199453 : Nat.Prime 199453 := by
  apply prime_from 199453 2 3 [(2, 2), (3, 1), (11, 1), (1511, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_201701 : Nat.Prime 201701 := by
  apply prime_from 201701 2 3 [(2, 2), (5, 2), (2017, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_202747 : Nat.Prime 202747 := by
  apply prime_from 202747 14 3 [(2, 1), (3, 1), (33791, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_33791

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_209089 : Nat.Prime 209089 := by
  apply prime_from 209089 7 3 [(2, 6), (3, 3), (11, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_210071 : Nat.Prime 210071 := by
  apply prime_from 210071 7 3 [(2, 1), (5, 1), (7, 1), (3001, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_223969 : Nat.Prime 223969 := by
  apply prime_from 223969 13 3 [(2, 5), (3, 1), (2333, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_226697 : Nat.Prime 226697 := by
  apply prime_from 226697 3 3 [(2, 3), (43, 1), (659, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_229153 : Nat.Prime 229153 := by
  apply prime_from 229153 15 3 [(2, 5), (3, 1), (7, 1), (11, 1), (31, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_229309 : Nat.Prime 229309 := by
  apply prime_from 229309 7 3 [(2, 2), (3, 1), (97, 1), (197, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_231589 : Nat.Prime 231589 := by
  apply prime_from 231589 2 3 [(2, 2), (3, 2), (7, 1), (919, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_238307 : Nat.Prime 238307 := by
  apply prime_from 238307 2 3 [(2, 1), (17, 1), (43, 1), (163, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_243799 : Nat.Prime 243799 := by
  apply prime_from 243799 3 3 [(2, 1), (3, 1), (179, 1), (227, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_271919 : Nat.Prime 271919 := by
  apply prime_from 271919 7 3 [(2, 1), (79, 1), (1721, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_283181 : Nat.Prime 283181 := by
  apply prime_from 283181 2 3 [(2, 2), (5, 1), (14159, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14159

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_286453 : Nat.Prime 286453 := by
  apply prime_from 286453 2 3 [(2, 2), (3, 2), (73, 1), (109, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_288853 : Nat.Prime 288853 := by
  apply prime_from 288853 6 3 [(2, 2), (3, 1), (24071, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_24071

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_290657 : Nat.Prime 290657 := by
  apply prime_from 290657 3 3 [(2, 5), (31, 1), (293, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_304091 : Nat.Prime 304091 := by
  apply prime_from 304091 6 3 [(2, 1), (5, 1), (47, 1), (647, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_307187 : Nat.Prime 307187 := by
  apply prime_from 307187 2 3 [(2, 1), (11, 1), (13963, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_13963

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_309577 : Nat.Prime 309577 := by
  apply prime_from 309577 5 3 [(2, 3), (3, 1), (12899, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12899

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_311881 : Nat.Prime 311881 := by
  apply prime_from 311881 13 3 [(2, 3), (3, 1), (5, 1), (23, 1), (113, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_340801 : Nat.Prime 340801 := by
  apply prime_from 340801 11 3 [(2, 6), (3, 1), (5, 2), (71, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_347891 : Nat.Prime 347891 := by
  apply prime_from 347891 2 3 [(2, 1), (5, 1), (19, 1), (1831, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_354689 : Nat.Prime 354689 := by
  apply prime_from 354689 3 3 [(2, 7), (17, 1), (163, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_367711 : Nat.Prime 367711 := by
  apply prime_from 367711 3 3 [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (103, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_386537 : Nat.Prime 386537 := by
  apply prime_from 386537 5 3 [(2, 3), (19, 1), (2543, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_390347 : Nat.Prime 390347 := by
  apply prime_from 390347 2 3 [(2, 1), (11, 2), (1613, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_392983 : Nat.Prime 392983 := by
  apply prime_from 392983 3 3 [(2, 1), (3, 1), (65497, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_65497

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_406247 : Nat.Prime 406247 := by
  apply prime_from 406247 5 3 [(2, 1), (229, 1), (887, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_433507 : Nat.Prime 433507 := by
  apply prime_from 433507 2 3 [(2, 1), (3, 1), (72251, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_72251

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_454849 : Nat.Prime 454849 := by
  apply prime_from 454849 7 3 [(2, 6), (3, 1), (23, 1), (103, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_469877 : Nat.Prime 469877 := by
  apply prime_from 469877 2 3 [(2, 2), (11, 1), (59, 1), (181, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_479953 : Nat.Prime 479953 := by
  apply prime_from 479953 5 3 [(2, 4), (3, 3), (11, 1), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_489157 : Nat.Prime 489157 := by
  apply prime_from 489157 2 3 [(2, 2), (3, 1), (40763, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_40763

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_504337 : Nat.Prime 504337 := by
  apply prime_from 504337 5 3 [(2, 4), (3, 1), (7, 1), (19, 1), (79, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_525649 : Nat.Prime 525649 := by
  apply prime_from 525649 7 3 [(2, 4), (3, 1), (47, 1), (233, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_532619 : Nat.Prime 532619 := by
  apply prime_from 532619 2 3 [(2, 1), (79, 1), (3371, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_532801 : Nat.Prime 532801 := by
  apply prime_from 532801 19 3 [(2, 6), (3, 2), (5, 2), (37, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_579637 : Nat.Prime 579637 := by
  apply prime_from 579637 2 3 [(2, 2), (3, 4), (1789, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_580837 : Nat.Prime 580837 := by
  apply prime_from 580837 5 3 [(2, 2), (3, 1), (97, 1), (499, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_582971 : Nat.Prime 582971 := by
  apply prime_from 582971 2 3 [(2, 1), (5, 1), (97, 1), (601, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_585601 : Nat.Prime 585601 := by
  apply prime_from 585601 19 3 [(2, 7), (3, 1), (5, 2), (61, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_585727 : Nat.Prime 585727 := by
  apply prime_from 585727 6 3 [(2, 1), (3, 1), (41, 1), (2381, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_586073 : Nat.Prime 586073 := by
  apply prime_from 586073 3 3 [(2, 3), (73259, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_73259

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_598193 : Nat.Prime 598193 := by
  apply prime_from 598193 5 3 [(2, 4), (7, 3), (109, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_616459 : Nat.Prime 616459 := by
  apply prime_from 616459 3 3 [(2, 1), (3, 1), (127, 1), (809, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_622277 : Nat.Prime 622277 := by
  apply prime_from 622277 2 3 [(2, 2), (155569, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_155569

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_631483 : Nat.Prime 631483 := by
  apply prime_from 631483 2 3 [(2, 1), (3, 1), (17, 1), (41, 1), (151, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_652261 : Nat.Prime 652261 := by
  apply prime_from 652261 6 3 [(2, 2), (3, 1), (5, 1), (7, 1), (1553, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_667441 : Nat.Prime 667441 := by
  apply prime_from 667441 7 3 [(2, 4), (3, 4), (5, 1), (103, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_684857 : Nat.Prime 684857 := by
  apply prime_from 684857 3 3 [(2, 3), (85607, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_85607

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_713737 : Nat.Prime 713737 := by
  apply prime_from 713737 5 3 [(2, 3), (3, 2), (23, 1), (431, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_766901 : Nat.Prime 766901 := by
  apply prime_from 766901 2 3 [(2, 2), (5, 2), (7669, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_790333 : Nat.Prime 790333 := by
  apply prime_from 790333 2 3 [(2, 2), (3, 1), (67, 1), (983, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_797813 : Nat.Prime 797813 := by
  apply prime_from 797813 2 3 [(2, 2), (199453, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_199453

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_807707 : Nat.Prime 807707 := by
  apply prime_from 807707 2 3 [(2, 1), (223, 1), (1811, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_854257 : Nat.Prime 854257 := by
  apply prime_from 854257 5 3 [(2, 4), (3, 1), (13, 1), (37, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_858001 : Nat.Prime 858001 := by
  apply prime_from 858001 17 3 [(2, 4), (3, 1), (5, 3), (11, 1), (13, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_912979 : Nat.Prime 912979 := by
  apply prime_from 912979 2 3 [(2, 1), (3, 3), (11, 1), (29, 1), (53, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_945389 : Nat.Prime 945389 := by
  apply prime_from 945389 2 3 [(2, 2), (127, 1), (1861, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_994769 : Nat.Prime 994769 := by
  apply prime_from 994769 3 3 [(2, 4), (79, 1), (787, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1074001 : Nat.Prime 1074001 := by
  apply prime_from 1074001 7 3 [(2, 4), (3, 1), (5, 3), (179, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1099363 : Nat.Prime 1099363 := by
  apply prime_from 1099363 5 3 [(2, 1), (3, 1), (11, 1), (16657, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_16657

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1130641 : Nat.Prime 1130641 := by
  apply prime_from 1130641 11 3 [(2, 4), (3, 1), (5, 1), (7, 1), (673, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1191941 : Nat.Prime 1191941 := by
  apply prime_from 1191941 2 3 [(2, 2), (5, 1), (61, 1), (977, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1205951 : Nat.Prime 1205951 := by
  apply prime_from 1205951 13 3 [(2, 1), (5, 2), (89, 1), (271, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1264909 : Nat.Prime 1264909 := by
  apply prime_from 1264909 6 3 [(2, 2), (3, 1), (23, 1), (4583, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1307437 : Nat.Prime 1307437 := by
  apply prime_from 1307437 6 3 [(2, 2), (3, 1), (13, 1), (17, 2), (29, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1395659 : Nat.Prime 1395659 := by
  apply prime_from 1395659 2 3 [(2, 1), (11, 1), (63439, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_63439

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1433633 : Nat.Prime 1433633 := by
  apply prime_from 1433633 3 3 [(2, 5), (71, 1), (631, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1599823 : Nat.Prime 1599823 := by
  apply prime_from 1599823 5 3 [(2, 1), (3, 2), (7, 1), (12697, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12697

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1673137 : Nat.Prime 1673137 := by
  apply prime_from 1673137 10 3 [(2, 4), (3, 4), (1291, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1754143 : Nat.Prime 1754143 := by
  apply prime_from 1754143 3 3 [(2, 1), (3, 1), (13, 1), (43, 1), (523, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1784291 : Nat.Prime 1784291 := by
  apply prime_from 1784291 2 3 [(2, 1), (5, 1), (19, 1), (9391, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1820557 : Nat.Prime 1820557 := by
  apply prime_from 1820557 2 3 [(2, 2), (3, 5), (1873, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1831987 : Nat.Prime 1831987 := by
  apply prime_from 1831987 3 3 [(2, 1), (3, 2), (13, 1), (7829, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2020001 : Nat.Prime 2020001 := by
  apply prime_from 2020001 3 3 [(2, 5), (5, 4), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2038019 : Nat.Prime 2038019 := by
  apply prime_from 2038019 2 3 [(2, 1), (139, 1), (7331, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2175353 : Nat.Prime 2175353 := by
  apply prime_from 2175353 3 3 [(2, 3), (271919, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_271919

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2299571 : Nat.Prime 2299571 := by
  apply prime_from 2299571 2 3 [(2, 1), (5, 1), (7, 2), (13, 1), (19, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2383883 : Nat.Prime 2383883 := by
  apply prime_from 2383883 2 3 [(2, 1), (1191941, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_1191941

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2690587 : Nat.Prime 2690587 := by
  apply prime_from 2690587 2 3 [(2, 1), (3, 2), (23, 1), (67, 1), (97, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2787601 : Nat.Prime 2787601 := by
  apply prime_from 2787601 7 3 [(2, 4), (3, 1), (5, 2), (23, 1), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2888381 : Nat.Prime 2888381 := by
  apply prime_from 2888381 2 3 [(2, 2), (5, 1), (11, 1), (19, 1), (691, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2924723 : Nat.Prime 2924723 := by
  apply prime_from 2924723 2 3 [(2, 1), (193, 1), (7577, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3111223 : Nat.Prime 3111223 := by
  apply prime_from 3111223 3 3 [(2, 1), (3, 1), (31, 1), (43, 1), (389, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3153481 : Nat.Prime 3153481 := by
  apply prime_from 3153481 13 3 [(2, 3), (3, 1), (5, 1), (11, 1), (2389, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3313913 : Nat.Prime 3313913 := by
  apply prime_from 3313913 3 3 [(2, 3), (7, 1), (17, 1), (59, 2)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3411721 : Nat.Prime 3411721 := by
  apply prime_from 3411721 21 3 [(2, 3), (3, 8), (5, 1), (13, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3513607 : Nat.Prime 3513607 := by
  apply prime_from 3513607 6 3 [(2, 1), (3, 1), (585601, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_585601

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3929831 : Nat.Prime 3929831 := by
  apply prime_from 3929831 11 3 [(2, 1), (5, 1), (392983, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_392983

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4201271 : Nat.Prime 4201271 := by
  apply prime_from 4201271 14 3 [(2, 1), (5, 1), (41, 1), (10247, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_10247

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4209809 : Nat.Prime 4209809 := by
  apply prime_from 4209809 3 3 [(2, 4), (107, 1), (2459, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4239013 : Nat.Prime 4239013 := by
  apply prime_from 4239013 2 3 [(2, 2), (3, 1), (61, 1), (5791, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4350707 : Nat.Prime 4350707 := by
  apply prime_from 4350707 2 3 [(2, 1), (2175353, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_2175353

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4460779 : Nat.Prime 4460779 := by
  apply prime_from 4460779 10 3 [(2, 1), (3, 3), (7, 1), (11801, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_11801

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5015783 : Nat.Prime 5015783 := by
  apply prime_from 5015783 5 3 [(2, 1), (17, 1), (29, 1), (5087, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5129671 : Nat.Prime 5129671 := by
  apply prime_from 5129671 6 3 [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (1879, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5203949 : Nat.Prime 5203949 := by
  apply prime_from 5203949 2 3 [(2, 2), (19, 1), (68473, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_68473

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5304641 : Nat.Prime 5304641 := by
  apply prime_from 5304641 3 3 [(2, 6), (5, 1), (11, 2), (137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5511749 : Nat.Prime 5511749 := by
  apply prime_from 5511749 2 3 [(2, 2), (11, 1), (19, 2), (347, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5746001 : Nat.Prime 5746001 := by
  apply prime_from 5746001 15 3 [(2, 4), (5, 3), (13, 2), (17, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_6881341 : Nat.Prime 6881341 := by
  apply prime_from 6881341 6 3 [(2, 2), (3, 1), (5, 1), (114689, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_114689

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_7314803 : Nat.Prime 7314803 := by
  apply prime_from 7314803 2 3 [(2, 1), (11, 1), (233, 1), (1427, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_7982111 : Nat.Prime 7982111 := by
  apply prime_from 7982111 7 3 [(2, 1), (5, 1), (59, 1), (83, 1), (163, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8205023 : Nat.Prime 8205023 := by
  apply prime_from 8205023 5 3 [(2, 1), (7, 1), (586073, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_586073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8402543 : Nat.Prime 8402543 := by
  apply prime_from 8402543 5 3 [(2, 1), (4201271, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_4201271

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_9344311 : Nat.Prime 9344311 := by
  apply prime_from 9344311 3 3 [(2, 1), (3, 1), (5, 1), (41, 1), (71, 1), (107, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_9397541 : Nat.Prime 9397541 := by
  apply prime_from 9397541 2 3 [(2, 2), (5, 1), (469877, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_469877

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_9573757 : Nat.Prime 9573757 := by
  apply prime_from 9573757 5 3 [(2, 2), (3, 1), (797813, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_797813

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_9990677 : Nat.Prime 9990677 := by
  apply prime_from 9990677 2 3 [(2, 2), (1049, 1), (2381, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12100189 : Nat.Prime 12100189 := by
  apply prime_from 12100189 6 3 [(2, 2), (3, 1), (19, 1), (73, 1), (727, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12248783 : Nat.Prime 12248783 := by
  apply prime_from 12248783 5 3 [(2, 1), (7, 1), (13, 2), (31, 1), (167, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12318773 : Nat.Prime 12318773 := by
  apply prime_from 12318773 2 3 [(2, 2), (1109, 1), (2777, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12444893 : Nat.Prime 12444893 := by
  apply prime_from 12444893 2 3 [(2, 2), (3111223, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_3111223

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12717361 : Nat.Prime 12717361 := by
  apply prime_from 12717361 11 3 [(2, 4), (3, 2), (5, 1), (17, 1), (1039, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12774233 : Nat.Prime 12774233 := by
  apply prime_from 12774233 3 3 [(2, 3), (19, 1), (31, 1), (2711, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_13012913 : Nat.Prime 13012913 := by
  apply prime_from 13012913 3 3 [(2, 4), (11, 1), (107, 1), (691, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14031349 : Nat.Prime 14031349 := by
  apply prime_from 14031349 2 3 [(2, 2), (3, 1), (19, 2), (41, 1), (79, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_15218719 : Nat.Prime 15218719 := by
  apply prime_from 15218719 6 3 [(2, 1), (3, 1), (79, 1), (97, 1), (331, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_15790321 : Nat.Prime 15790321 := by
  apply prime_from 15790321 19 3 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (241, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_20090599 : Nat.Prime 20090599 := by
  apply prime_from 20090599 6 4 [(2, 1), (3, 1), (11, 2), (27673, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_27673

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_22624001 : Nat.Prime 22624001 := by
  apply prime_from 22624001 3 4 [(2, 8), (5, 3), (7, 1), (101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_24828259 : Nat.Prime 24828259 := by
  apply prime_from 24828259 2 4 [(2, 1), (3, 1), (7, 1), (13, 1), (37, 1), (1229, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_25507121 : Nat.Prime 25507121 := by
  apply prime_from 25507121 3 4 [(2, 4), (5, 1), (19, 1), (97, 1), (173, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_30433969 : Nat.Prime 30433969 := by
  apply prime_from 30433969 7 4 [(2, 4), (3, 4), (23, 1), (1021, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_33186913 : Nat.Prime 33186913 := by
  apply prime_from 33186913 5 4 [(2, 5), (3, 1), (11, 2), (2857, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_33885769 : Nat.Prime 33885769 := by
  apply prime_from 33885769 13 4 [(2, 3), (3, 1), (7, 1), (201701, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_201701

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_33975937 : Nat.Prime 33975937 := by
  apply prime_from 33975937 5 4 [(2, 7), (3, 4), (29, 1), (113, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_35859877 : Nat.Prime 35859877 := by
  apply prime_from 35859877 2 4 [(2, 2), (3, 1), (13, 1), (457, 1), (503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_36278419 : Nat.Prime 36278419 := by
  apply prime_from 36278419 2 4 [(2, 1), (3, 1), (11, 1), (523, 1), (1051, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_39240293 : Nat.Prime 39240293 := by
  apply prime_from 39240293 2 4 [(2, 2), (7, 1), (13, 1), (67, 1), (1609, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_40151873 : Nat.Prime 40151873 := by
  apply prime_from 40151873 3 4 [(2, 6), (103, 1), (6091, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_41039189 : Nat.Prime 41039189 := by
  apply prime_from 41039189 2 4 [(2, 2), (2503, 1), (4099, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_43358009 : Nat.Prime 43358009 := by
  apply prime_from 43358009 3 4 [(2, 3), (1901, 1), (2851, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_61483207 : Nat.Prime 61483207 := by
  apply prime_from 61483207 3 4 [(2, 1), (3, 1), (43, 1), (238307, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_238307

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_62770849 : Nat.Prime 62770849 := by
  apply prime_from 62770849 13 4 [(2, 5), (3, 1), (7, 1), (29, 1), (3221, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_62966161 : Nat.Prime 62966161 := by
  apply prime_from 62966161 7 4 [(2, 4), (3, 5), (5, 1), (41, 1), (79, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_65226101 : Nat.Prime 65226101 := by
  apply prime_from 65226101 2 4 [(2, 2), (5, 2), (652261, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_652261

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_70247461 : Nat.Prime 70247461 := by
  apply prime_from 70247461 2 4 [(2, 2), (3, 1), (5, 1), (37, 1), (31643, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_31643

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_77273569 : Nat.Prime 77273569 := by
  apply prime_from 77273569 11 4 [(2, 5), (3, 3), (17, 1), (5261, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_77624749 : Nat.Prime 77624749 := by
  apply prime_from 77624749 2 4 [(2, 2), (3, 2), (137, 1), (15739, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_15739

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_85180957 : Nat.Prime 85180957 := by
  apply prime_from 85180957 2 4 [(2, 2), (3, 1), (7, 1), (37, 1), (27407, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_27407

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_93009629 : Nat.Prime 93009629 := by
  apply prime_from 93009629 2 4 [(2, 2), (61, 1), (89, 1), (4283, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_94994369 : Nat.Prime 94994369 := by
  apply prime_from 94994369 3 4 [(2, 6), (7, 1), (17, 1), (12473, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12473

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_119782433 : Nat.Prime 119782433 := by
  apply prime_from 119782433 3 4 [(2, 5), (7, 1), (11, 1), (173, 1), (281, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_124360319 : Nat.Prime 124360319 := by
  apply prime_from 124360319 13 4 [(2, 1), (59, 1), (73, 1), (14437, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14437

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_138103711 : Nat.Prime 138103711 := by
  apply prime_from 138103711 3 4 [(2, 1), (3, 1), (5, 1), (359, 1), (12823, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12823

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_140313491 : Nat.Prime 140313491 := by
  apply prime_from 140313491 6 4 [(2, 1), (5, 1), (14031349, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14031349

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_143439509 : Nat.Prime 143439509 := by
  apply prime_from 143439509 2 4 [(2, 2), (35859877, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_35859877

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_145113677 : Nat.Prime 145113677 := by
  apply prime_from 145113677 2 4 [(2, 2), (36278419, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_36278419

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_145202269 : Nat.Prime 145202269 := by
  apply prime_from 145202269 6 4 [(2, 2), (3, 1), (12100189, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12100189

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_160621619 : Nat.Prime 160621619 := by
  apply prime_from 160621619 2 4 [(2, 1), (823, 1), (97583, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_97583

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_160850491 : Nat.Prime 160850491 := by
  apply prime_from 160850491 7 4 [(2, 1), (3, 1), (5, 1), (1103, 1), (4861, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_183619517 : Nat.Prime 183619517 := by
  apply prime_from 183619517 2 4 [(2, 2), (17, 1), (61, 1), (44267, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_44267

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_207963433 : Nat.Prime 207963433 := by
  apply prime_from 207963433 5 4 [(2, 3), (3, 2), (2888381, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2888381

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_248282591 : Nat.Prime 248282591 := by
  apply prime_from 248282591 14 4 [(2, 1), (5, 1), (24828259, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_24828259

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_258697207 : Nat.Prime 258697207 := by
  apply prime_from 258697207 5 4 [(2, 1), (3, 3), (1381, 1), (3469, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_262160209 : Nat.Prime 262160209 := by
  apply prime_from 262160209 7 4 [(2, 4), (3, 2), (1820557, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1820557

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_267034133 : Nat.Prime 267034133 := by
  apply prime_from 267034133 2 4 [(2, 2), (19, 1), (3513607, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3513607

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_308761441 : Nat.Prime 308761441 := by
  apply prime_from 308761441 17 4 [(2, 5), (3, 1), (5, 1), (13, 1), (49481, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_49481

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_341414617 : Nat.Prime 341414617 := by
  apply prime_from 341414617 5 4 [(2, 3), (3, 1), (79, 1), (180071, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_180071

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_394101937 : Nat.Prime 394101937 := by
  apply prime_from 394101937 5 4 [(2, 4), (3, 4), (304091, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_304091

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_410251151 : Nat.Prime 410251151 := by
  apply prime_from 410251151 7 4 [(2, 1), (5, 2), (8205023, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_8205023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_414570151 : Nat.Prime 414570151 := by
  apply prime_from 414570151 3 4 [(2, 1), (3, 5), (5, 2), (149, 1), (229, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_426673421 : Nat.Prime 426673421 := by
  apply prime_from 426673421 2 4 [(2, 2), (5, 1), (67, 1), (149, 1), (2137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_428323073 : Nat.Prime 428323073 := by
  apply prime_from 428323073 3 4 [(2, 8), (1673137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_1673137

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_480737347 : Nat.Prime 480737347 := by
  apply prime_from 480737347 3 4 [(2, 1), (3, 1), (743, 1), (107837, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_107837

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_484974953 : Nat.Prime 484974953 := by
  apply prime_from 484974953 3 4 [(2, 3), (7, 2), (11, 1), (47, 1), (2393, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_490520489 : Nat.Prime 490520489 := by
  apply prime_from 490520489 3 4 [(2, 3), (5233, 1), (11717, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_11717

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_532662259 : Nat.Prime 532662259 := by
  apply prime_from 532662259 2 4 [(2, 1), (3, 1), (17, 2), (307187, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_307187

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_549364103 : Nat.Prime 549364103 := by
  apply prime_from 549364103 5 4 [(2, 1), (7, 1), (39240293, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_39240293

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_655029509 : Nat.Prime 655029509 := by
  apply prime_from 655029509 2 4 [(2, 2), (7, 1), (2383, 1), (9817, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_755667361 : Nat.Prime 755667361 := by
  apply prime_from 755667361 13 4 [(2, 5), (3, 3), (5, 1), (7, 1), (24989, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_24989

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_813402229 : Nat.Prime 813402229 := by
  apply prime_from 813402229 6 4 [(2, 2), (3, 1), (37, 1), (1831987, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1831987

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_835757569 : Nat.Prime 835757569 := by
  apply prime_from 835757569 14 4 [(2, 9), (3, 3), (60457, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_60457

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_859638761 : Nat.Prime 859638761 := by
  apply prime_from 859638761 3 4 [(2, 3), (5, 1), (37, 1), (580837, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_580837

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_983731313 : Nat.Prime 983731313 := by
  apply prime_from 983731313 3 4 [(2, 4), (61483207, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_61483207

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1164777409 : Nat.Prime 1164777409 := by
  apply prime_from 1164777409 21 4 [(2, 6), (3, 4), (23, 1), (9769, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1202528287 : Nat.Prime 1202528287 := by
  apply prime_from 1202528287 3 4 [(2, 1), (3, 2), (17, 1), (3929831, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3929831

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1251287137 : Nat.Prime 1251287137 := by
  apply prime_from 1251287137 17 4 [(2, 5), (3, 3), (11, 2), (11969, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_11969

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1562147729 : Nat.Prime 1562147729 := by
  apply prime_from 1562147729 3 4 [(2, 4), (4603, 1), (21211, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_21211

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1607825897 : Nat.Prime 1607825897 := by
  apply prime_from 1607825897 3 4 [(2, 3), (181, 1), (449, 1), (2473, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1692645313 : Nat.Prime 1692645313 := by
  apply prime_from 1692645313 11 4 [(2, 6), (3, 1), (41, 1), (53, 1), (4057, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1761345169 : Nat.Prime 1761345169 := by
  apply prime_from 1761345169 14 4 [(2, 4), (3, 1), (11, 1), (73, 1), (45697, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_45697

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1860713119 : Nat.Prime 1860713119 := by
  apply prime_from 1860713119 3 4 [(2, 1), (3, 2), (11, 1), (9397541, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_9397541

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2059754419 : Nat.Prime 2059754419 := by
  apply prime_from 2059754419 2 4 [(2, 1), (3, 2), (4933, 1), (23197, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_23197

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2173154129 : Nat.Prime 2173154129 := by
  apply prime_from 2173154129 3 4 [(2, 4), (1307, 1), (103919, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_103919

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2232231097 : Nat.Prime 2232231097 := by
  apply prime_from 2232231097 5 4 [(2, 3), (3, 1), (93009629, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_93009629

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2281864087 : Nat.Prime 2281864087 := by
  apply prime_from 2281864087 3 4 [(2, 1), (3, 2), (23, 1), (5511749, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_5511749

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2931542417 : Nat.Prime 2931542417 := by
  apply prime_from 2931542417 3 4 [(2, 4), (11, 1), (1913, 1), (8707, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3173389601 : Nat.Prime 3173389601 := by
  apply prime_from 3173389601 6 4 [(2, 5), (5, 2), (571, 1), (6947, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3476083693 : Nat.Prime 3476083693 := by
  apply prime_from 3476083693 2 4 [(2, 2), (3, 1), (31, 1), (9344311, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_9344311

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3770202641 : Nat.Prime 3770202641 := by
  apply prime_from 3770202641 11 4 [(2, 4), (5, 1), (31, 1), (139, 1), (10937, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_10937

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4562284561 : Nat.Prime 4562284561 := by
  apply prime_from 4562284561 11 5 [(2, 4), (3, 1), (5, 1), (17, 1), (19, 1), (229, 1), (257, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4950965171 : Nat.Prime 4950965171 := by
  apply prime_from 4950965171 2 5 [(2, 1), (5, 1), (157, 1), (3153481, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3153481

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_6325213073 : Nat.Prime 6325213073 := by
  apply prime_from 6325213073 3 5 [(2, 4), (23, 1), (101, 1), (170179, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_170179

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_6575964013 : Nat.Prime 6575964013 := by
  apply prime_from 6575964013 2 5 [(2, 2), (3, 2), (42649, 1), (4283, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_42649
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_6877110089 : Nat.Prime 6877110089 := by
  apply prime_from 6877110089 3 5 [(2, 3), (859638761, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_859638761

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_7831690967 : Nat.Prime 7831690967 := by
  apply prime_from 7831690967 5 5 [(2, 1), (11, 1), (127, 1), (571, 1), (4909, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8562191377 : Nat.Prime 8562191377 := by
  apply prime_from 8562191377 5 5 [(2, 4), (3, 1), (41, 1), (4350707, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_4350707

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8566461461 : Nat.Prime 8566461461 := by
  apply prime_from 8566461461 3 5 [(2, 2), (5, 1), (428323073, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_428323073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8846151469 : Nat.Prime 8846151469 := by
  apply prime_from 8846151469 6 5 [(2, 2), (3, 1), (7, 1), (11, 1), (9573757, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_9573757

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8999060909 : Nat.Prime 8999060909 := by
  apply prime_from 8999060909 2 5 [(2, 2), (17, 1), (991, 1), (133541, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_133541

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_10834345897 : Nat.Prime 10834345897 := by
  apply prime_from 10834345897 5 5 [(2, 3), (3, 1), (11, 1), (41039189, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_41039189

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12183418997 : Nat.Prime 12183418997 := by
  apply prime_from 12183418997 2 5 [(2, 2), (7, 3), (31, 1), (286453, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_286453

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12684752539 : Nat.Prime 12684752539 := by
  apply prime_from 12684752539 2 5 [(2, 1), (3, 1), (17, 1), (124360319, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_124360319

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_13258163803 : Nat.Prime 13258163803 := by
  apply prime_from 13258163803 5 5 [(2, 1), (3, 1), (13, 1), (53, 1), (257, 1), (12479, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12479

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14733654413 : Nat.Prime 14733654413 := by
  apply prime_from 14733654413 2 5 [(2, 2), (37, 2), (2690587, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2690587

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_28056510353 : Nat.Prime 28056510353 := by
  apply prime_from 28056510353 3 5 [(2, 4), (13, 1), (167, 1), (807707, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_807707

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_31728297889 : Nat.Prime 31728297889 := by
  apply prime_from 31728297889 11 5 [(2, 5), (3, 3), (7, 1), (17, 1), (421, 1), (733, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_32326799521 : Nat.Prime 32326799521 := by
  apply prime_from 32326799521 19 5 [(2, 5), (3, 1), (5, 1), (14923, 1), (4513, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14923
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_32450888711 : Nat.Prime 32450888711 := by
  apply prime_from 32450888711 13 5 [(2, 1), (5, 1), (1103, 1), (1307, 1), (2251, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_37831175201 : Nat.Prime 37831175201 := by
  apply prime_from 37831175201 3 5 [(2, 5), (5, 2), (7, 2), (13, 1), (61, 1), (1217, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_39163453841 : Nat.Prime 39163453841 := by
  apply prime_from 39163453841 6 5 [(2, 4), (5, 1), (7, 2), (9990677, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_9990677

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_41165204419 : Nat.Prime 41165204419 := by
  apply prime_from 41165204419 2 5 [(2, 1), (3, 2), (13, 1), (12637, 1), (13921, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12637
  · exact p_13921

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_41840305249 : Nat.Prime 41840305249 := by
  apply prime_from 41840305249 11 5 [(2, 5), (3, 1), (7, 1), (101, 1), (616459, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_616459

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_43872038849 : Nat.Prime 43872038849 := by
  apply prime_from 43872038849 3 5 [(2, 6), (11, 1), (41, 1), (307, 1), (4951, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_44285823139 : Nat.Prime 44285823139 := by
  apply prime_from 44285823139 2 5 [(2, 1), (3, 1), (463, 1), (1951, 1), (8171, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_46990145803 : Nat.Prime 46990145803 := by
  apply prime_from 46990145803 2 5 [(2, 1), (3, 1), (7831690967, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_7831690967

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_56197271483 : Nat.Prime 56197271483 := by
  apply prime_from 56197271483 2 5 [(2, 1), (11, 1), (67, 1), (109, 1), (257, 1), (1361, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_66915574937 : Nat.Prime 66915574937 := by
  apply prime_from 66915574937 3 5 [(2, 3), (7, 1), (97, 1), (12318773, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12318773

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_74153335873 : Nat.Prime 74153335873 := by
  apply prime_from 74153335873 5 5 [(2, 6), (3, 1), (7, 1), (11, 1), (5015783, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_5015783

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_78326907683 : Nat.Prime 78326907683 := by
  apply prime_from 78326907683 2 5 [(2, 1), (39163453841, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_39163453841

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_82627403527 : Nat.Prime 82627403527 := by
  apply prime_from 82627403527 5 5 [(2, 1), (3, 2), (3511, 1), (1307437, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1307437

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_88959882481 : Nat.Prime 88959882481 := by
  apply prime_from 88959882481 26 5 [(2, 4), (3, 1), (5, 1), (7, 1), (67, 1), (790333, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_790333

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_97756123781 : Nat.Prime 97756123781 := by
  apply prime_from 97756123781 2 5 [(2, 2), (5, 1), (7, 1), (29, 1), (601, 1), (40063, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_40063

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_98618273953 : Nat.Prime 98618273953 := by
  apply prime_from 98618273953 5 5 [(2, 5), (3, 1), (11, 1), (151, 1), (317, 1), (1951, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_112268501327 : Nat.Prime 112268501327 := by
  apply prime_from 112268501327 5 5 [(2, 1), (659, 1), (85180957, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_85180957

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_116953890373 : Nat.Prime 116953890373 := by
  apply prime_from 116953890373 5 5 [(2, 2), (3, 2), (11, 1), (37, 1), (7982111, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_7982111

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_125180975503 : Nat.Prime 125180975503 := by
  apply prime_from 125180975503 3 5 [(2, 1), (3, 4), (11, 1), (70247461, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_70247461

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_139801323757 : Nat.Prime 139801323757 := by
  apply prime_from 139801323757 2 5 [(2, 2), (3, 1), (1693, 1), (6881341, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_6881341

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_145740662867 : Nat.Prime 145740662867 := by
  apply prime_from 145740662867 2 5 [(2, 1), (863, 1), (1051, 1), (80341, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_80341

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_160614111709 : Nat.Prime 160614111709 := by
  apply prime_from 160614111709 10 5 [(2, 2), (3, 4), (17, 2), (239, 1), (7177, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_259726065509 : Nat.Prime 259726065509 := by
  apply prime_from 259726065509 10 5 [(2, 2), (7, 1), (13, 1), (1231, 1), (579637, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_579637

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_271509842389 : Nat.Prime 271509842389 := by
  apply prime_from 271509842389 2 5 [(2, 2), (3, 1), (23, 1), (983731313, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_983731313

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_275192035619 : Nat.Prime 275192035619 := by
  apply prime_from 275192035619 2 5 [(2, 1), (47, 1), (191, 1), (331, 1), (46307, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_46307

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_302158337777 : Nat.Prime 302158337777 := by
  apply prime_from 302158337777 3 5 [(2, 4), (73, 1), (258697207, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_258697207

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_311712063697 : Nat.Prime 311712063697 := by
  apply prime_from 311712063697 13 5 [(2, 4), (3, 3), (11, 1), (47, 1), (1395659, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1395659

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_378845503273 : Nat.Prime 378845503273 := by
  apply prime_from 378845503273 7 5 [(2, 3), (3, 3), (37, 1), (89, 1), (532619, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_532619

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_403715908811 : Nat.Prime 403715908811 := by
  apply prime_from 403715908811 2 5 [(2, 1), (5, 1), (173, 1), (1151, 1), (202747, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_202747

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_428129594411 : Nat.Prime 428129594411 := by
  apply prime_from 428129594411 2 5 [(2, 1), (5, 1), (7, 1), (16633, 1), (367711, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_16633
  · exact p_367711

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_487824887233 : Nat.Prime 487824887233 := by
  apply prime_from 487824887233 5 5 [(2, 6), (3, 5), (1091, 1), (28751, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_28751

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_500723902013 : Nat.Prime 500723902013 := by
  apply prime_from 500723902013 2 5 [(2, 2), (125180975503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_125180975503

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_715219449257 : Nat.Prime 715219449257 := by
  apply prime_from 715219449257 3 5 [(2, 3), (13, 1), (6877110089, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_6877110089

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_883138650769 : Nat.Prime 883138650769 := by
  apply prime_from 883138650769 13 5 [(2, 4), (3, 2), (11, 1), (727, 1), (766901, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_766901

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1021325068343 : Nat.Prime 1021325068343 := by
  apply prime_from 1021325068343 5 5 [(2, 1), (23, 1), (99133, 1), (223969, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_99133
  · exact p_223969

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1150846739177 : Nat.Prime 1150846739177 := by
  apply prime_from 1150846739177 3 6 [(2, 3), (347, 1), (414570151, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_414570151

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1392971637361 : Nat.Prime 1392971637361 := by
  apply prime_from 1392971637361 7 6 [(2, 4), (3, 1), (5, 1), (17, 1), (341414617, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_341414617

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1481124532001 : Nat.Prime 1481124532001 := by
  apply prime_from 1481124532001 3 6 [(2, 5), (5, 3), (2053, 1), (180361, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_180361

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1580019259393 : Nat.Prime 1580019259393 := by
  apply prime_from 1580019259393 23 6 [(2, 11), (3, 2), (7, 3), (17, 1), (61, 1), (241, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1589737922299 : Nat.Prime 1589737922299 := by
  apply prime_from 1589737922299 2 6 [(2, 1), (3, 2), (311881, 1), (283181, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_311881
  · exact p_283181

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1601812075093 : Nat.Prime 1601812075093 := by
  apply prime_from 1601812075093 2 6 [(2, 2), (3, 1), (71, 1), (6073, 1), (309577, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_309577

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1804923914527 : Nat.Prime 1804923914527 := by
  apply prime_from 1804923914527 3 6 [(2, 1), (3, 2), (691, 1), (145113677, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_145113677

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1920034729213 : Nat.Prime 1920034729213 := by
  apply prime_from 1920034729213 2 6 [(2, 2), (3, 1), (2549, 1), (62770849, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_62770849

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1945232393633 : Nat.Prime 1945232393633 := by
  apply prime_from 1945232393633 3 6 [(2, 5), (11, 1), (277, 1), (1151, 1), (17333, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_17333

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2543176502813 : Nat.Prime 2543176502813 := by
  apply prime_from 2543176502813 2 6 [(2, 2), (11, 1), (37, 1), (1562147729, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1562147729

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2879347902817 : Nat.Prime 2879347902817 := by
  apply prime_from 2879347902817 15 6 [(2, 5), (3, 1), (7, 1), (11, 1), (17, 1), (19, 1), (1205951, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1205951

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3258118108669 : Nat.Prime 3258118108669 := by
  apply prime_from 3258118108669 6 6 [(2, 2), (3, 1), (271509842389, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_271509842389

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3295051891199 : Nat.Prime 3295051891199 := by
  apply prime_from 3295051891199 19 6 [(2, 1), (61, 1), (288853, 1), (93503, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_288853
  · exact p_93503

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_6440452782193 : Nat.Prime 6440452782193 := by
  apply prime_from 6440452782193 5 6 [(2, 4), (3, 2), (11, 1), (13, 1), (4789, 1), (65309, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_65309

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_7348058062861 : Nat.Prime 7348058062861 := by
  apply prime_from 7348058062861 2 6 [(2, 2), (3, 1), (5, 1), (17, 1), (31, 1), (1619, 1), (143537, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_143537

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_7969485626749 : Nat.Prime 7969485626749 := by
  apply prime_from 7969485626749 2 6 [(2, 2), (3, 3), (23, 1), (31, 1), (59, 1), (1754143, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1754143

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14233598036243 : Nat.Prime 14233598036243 := by
  apply prime_from 14233598036243 2 6 [(2, 1), (13, 1), (53, 1), (23827, 1), (433507, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_23827
  · exact p_433507

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14282584960967 : Nat.Prime 14282584960967 := by
  apply prime_from 14282584960967 5 6 [(2, 1), (7, 2), (145740662867, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_145740662867

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_18632456228623 : Nat.Prime 18632456228623 := by
  apply prime_from 18632456228623 3 6 [(2, 1), (3, 1), (59, 1), (1109, 1), (1381, 1), (34367, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_34367

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_24517014940753 : Nat.Prime 24517014940753 := by
  apply prime_from 24517014940753 15 6 [(2, 4), (3, 1), (17, 1), (19, 1), (2309, 1), (684857, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_684857

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_26237945626271 : Nat.Prime 26237945626271 := by
  apply prime_from 26237945626271 7 6 [(2, 1), (5, 1), (7, 1), (210071, 1), (1784291, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_210071
  · exact p_1784291

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_30500013280577 : Nat.Prime 30500013280577 := by
  apply prime_from 30500013280577 3 6 [(2, 6), (7, 2), (43, 1), (103, 1), (113, 1), (19433, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_19433

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_51222041744603 : Nat.Prime 51222041744603 := by
  apply prime_from 51222041744603 2 6 [(2, 1), (29, 1), (883138650769, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_883138650769

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_52317884766401 : Nat.Prime 52317884766401 := by
  apply prime_from 52317884766401 3 6 [(2, 6), (5, 2), (11, 1), (59, 1), (103, 1), (489157, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_489157

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_52986524538449 : Nat.Prime 52986524538449 := by
  apply prime_from 52986524538449 3 6 [(2, 4), (19, 1), (443, 1), (6269, 1), (62761, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_62761

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_53807065687951 : Nat.Prime 53807065687951 := by
  apply prime_from 53807065687951 6 6 [(2, 1), (3, 1), (5, 2), (47, 1), (131, 1), (257, 1), (226697, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_226697

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_62455376674573 : Nat.Prime 62455376674573 := by
  apply prime_from 62455376674573 6 6 [(2, 2), (3, 1), (7, 1), (23, 1), (32326799521, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_32326799521

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_74838341633743 : Nat.Prime 74838341633743 := by
  apply prime_from 74838341633743 3 6 [(2, 1), (3, 2), (101, 1), (41165204419, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_41165204419

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_100921021095563 : Nat.Prime 100921021095563 := by
  apply prime_from 100921021095563 2 6 [(2, 1), (83, 1), (1223, 1), (27481, 1), (18089, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_27481
  · exact p_18089

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_105151101546397 : Nat.Prime 105151101546397 := by
  apply prime_from 105151101546397 2 6 [(2, 2), (3, 1), (29, 1), (302158337777, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_302158337777

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_142500609730433 : Nat.Prime 142500609730433 := by
  apply prime_from 142500609730433 3 6 [(2, 7), (31, 1), (67, 1), (103, 1), (5203949, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_5203949

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_184349833435309 : Nat.Prime 184349833435309 := by
  apply prime_from 184349833435309 7 6 [(2, 2), (3, 1), (37, 1), (12253, 1), (33885769, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12253
  · exact p_33885769

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_235409494964519 : Nat.Prime 235409494964519 := by
  apply prime_from 235409494964519 13 6 [(2, 1), (7, 1), (17, 1), (2411, 1), (410251151, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_410251151

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_249821506698293 : Nat.Prime 249821506698293 := by
  apply prime_from 249821506698293 2 6 [(2, 2), (62455376674573, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_62455376674573

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_264012326121191 : Nat.Prime 264012326121191 := by
  apply prime_from 264012326121191 7 6 [(2, 1), (5, 1), (631, 1), (41840305249, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_41840305249

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_265303153063451 : Nat.Prime 265303153063451 := by
  apply prime_from 265303153063451 6 6 [(2, 1), (5, 2), (631483, 1), (8402543, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_631483
  · exact p_8402543

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_270021246450149 : Nat.Prime 270021246450149 := by
  apply prime_from 270021246450149 2 6 [(2, 2), (103, 1), (1193, 1), (549364103, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_549364103

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_274213858833569 : Nat.Prime 274213858833569 := by
  apply prime_from 274213858833569 3 6 [(2, 5), (23, 1), (127, 1), (5581, 1), (525649, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_525649

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_276197801784187 : Nat.Prime 276197801784187 := by
  apply prime_from 276197801784187 2 6 [(2, 1), (3, 1), (19, 1), (191, 1), (12684752539, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12684752539

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_333808138537249 : Nat.Prime 333808138537249 := by
  apply prime_from 333808138537249 7 7 [(2, 5), (3, 1), (67, 1), (241, 1), (619, 1), (347891, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_347891

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_434946849638269 : Nat.Prime 434946849638269 := by
  apply prime_from 434946849638269 2 7 [(2, 2), (3, 1), (11, 1), (3295051891199, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3295051891199

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_494948975616037 : Nat.Prime 494948975616037 := by
  apply prime_from 494948975616037 2 7 [(2, 2), (3, 2), (89, 1), (12413, 1), (12444893, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12413
  · exact p_12444893

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_593914915675537 : Nat.Prime 593914915675537 := by
  apply prime_from 593914915675537 5 7 [(2, 4), (3, 1), (7, 1), (13, 1), (43, 1), (67741, 1), (46679, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_67741
  · exact p_46679

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_661225890731381 : Nat.Prime 661225890731381 := by
  apply prime_from 661225890731381 2 7 [(2, 2), (5, 1), (13, 1), (2543176502813, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2543176502813

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_767994983268319 : Nat.Prime 767994983268319 := by
  apply prime_from 767994983268319 7 7 [(2, 1), (3, 2), (13, 2), (29, 1), (37, 1), (71, 1), (3313913, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3313913

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_960024408611903 : Nat.Prime 960024408611903 := by
  apply prime_from 960024408611903 5 7 [(2, 1), (19, 1), (113, 1), (461, 1), (484974953, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_484974953

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_964037143778767 : Nat.Prime 964037143778767 := by
  apply prime_from 964037143778767 3 7 [(2, 1), (3, 1), (71, 1), (73, 1), (193, 1), (160621619, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_160621619

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1142606796877361 : Nat.Prime 1142606796877361 := by
  apply prime_from 1142606796877361 6 7 [(2, 4), (5, 1), (14282584960967, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14282584960967

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1286423268572711 : Nat.Prime 1286423268572711 := by
  apply prime_from 1286423268572711 11 7 [(2, 1), (5, 1), (67, 1), (1920034729213, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1920034729213

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1310900665879421 : Nat.Prime 1310900665879421 := by
  apply prime_from 1310900665879421 2 7 [(2, 2), (5, 1), (7, 1), (11, 1), (17, 1), (191, 1), (262160209, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_262160209

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1418292623274851 : Nat.Prime 1418292623274851 := by
  apply prime_from 1418292623274851 2 7 [(2, 1), (5, 2), (31, 1), (401, 1), (2281864087, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2281864087

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2181487720543249 : Nat.Prime 2181487720543249 := by
  apply prime_from 2181487720543249 17 7 [(2, 4), (3, 1), (13, 1), (47, 1), (89, 1), (835757569, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_835757569

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3223240267670723 : Nat.Prime 3223240267670723 := by
  apply prime_from 3223240267670723 5 7 [(2, 1), (13, 1), (2851, 1), (479953, 1), (90599, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_479953
  · exact p_90599

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8421128741771149 : Nat.Prime 8421128741771149 := by
  apply prime_from 8421128741771149 2 7 [(2, 2), (3, 1), (13, 2), (28949, 1), (143439509, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_28949
  · exact p_143439509

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_9008702925596263 : Nat.Prime 9008702925596263 := by
  apply prime_from 9008702925596263 3 7 [(2, 1), (3, 2), (7, 1), (167, 1), (428129594411, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_428129594411

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_9758754467159317 : Nat.Prime 9758754467159317 := by
  apply prime_from 9758754467159317 5 7 [(2, 2), (3, 1), (22283, 1), (713737, 1), (51133, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_22283
  · exact p_713737
  · exact p_51133

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_10389476529713761 : Nat.Prime 10389476529713761 := by
  apply prime_from 10389476529713761 11 7 [(2, 5), (3, 1), (5, 1), (23, 1), (29, 1), (32450888711, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_32450888711

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_11504996404894183 : Nat.Prime 11504996404894183 := by
  apply prime_from 11504996404894183 5 7 [(2, 1), (3, 1), (19, 1), (100921021095563, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_100921021095563

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12094726112850793 : Nat.Prime 12094726112850793 := by
  apply prime_from 12094726112850793 5 7 [(2, 3), (3, 1), (317, 1), (1589737922299, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1589737922299

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12328449901190419 : Nat.Prime 12328449901190419 := by
  apply prime_from 12328449901190419 2 7 [(2, 1), (3, 1), (12774233, 1), (160850491, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12774233
  · exact p_160850491

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_16088672505763001 : Nat.Prime 16088672505763001 := by
  apply prime_from 16088672505763001 3 7 [(2, 3), (5, 3), (11, 1), (13, 1), (17, 1), (11299, 1), (585727, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_11299
  · exact p_585727

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_22415398357688737 : Nat.Prime 22415398357688737 := by
  apply prime_from 22415398357688737 5 7 [(2, 5), (3, 1), (29, 1), (31, 1), (259726065509, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_259726065509

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_34083417312864947 : Nat.Prime 34083417312864947 := by
  apply prime_from 34083417312864947 2 7 [(2, 1), (13, 1), (1310900665879421, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1310900665879421

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_47390343388806961 : Nat.Prime 47390343388806961 := by
  apply prime_from 47390343388806961 17 7 [(2, 4), (3, 2), (5, 1), (53, 1), (169777, 1), (7314803, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_169777
  · exact p_7314803

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_54294344049046663 : Nat.Prime 54294344049046663 := by
  apply prime_from 54294344049046663 3 7 [(2, 1), (3, 2), (11, 1), (274213858833569, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_274213858833569

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_58463648293688867 : Nat.Prime 58463648293688867 := by
  apply prime_from 58463648293688867 2 7 [(2, 1), (1151, 1), (174907, 1), (145202269, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_174907
  · exact p_145202269

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_62977420723405847 : Nat.Prime 62977420723405847 := by
  apply prime_from 62977420723405847 5 7 [(2, 1), (7, 1), (23, 1), (1399, 1), (139801323757, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_139801323757

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_96532035034578007 : Nat.Prime 96532035034578007 := by
  apply prime_from 96532035034578007 3 8 [(2, 1), (3, 1), (16088672505763001, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_16088672505763001

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_99183883609707151 : Nat.Prime 99183883609707151 := by
  apply prime_from 99183883609707151 15 8 [(2, 1), (3, 1), (5, 2), (661225890731381, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_661225890731381

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_115846651946400929 : Nat.Prime 115846651946400929 := by
  apply prime_from 115846651946400929 3 8 [(2, 5), (7, 1), (17, 1), (19, 1), (181, 1), (8846151469, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_8846151469

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_279136283689119533 : Nat.Prime 279136283689119533 := by
  apply prime_from 279136283689119533 2 8 [(2, 2), (13, 1), (79, 1), (10333, 1), (6575964013, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_10333
  · exact p_6575964013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_432120791096026381 : Nat.Prime 432120791096026381 := by
  apply prime_from 432120791096026381 2 8 [(2, 2), (3, 2), (5, 1), (17, 1), (127, 1), (419, 1), (14153, 1), (187507, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14153
  · exact p_187507

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_623293182848475361 : Nat.Prime 623293182848475361 := by
  apply prime_from 623293182848475361 7 8 [(2, 5), (3, 4), (5, 1), (13, 1), (1264909, 1), (2924723, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1264909
  · exact p_2924723

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1637412938808552023 : Nat.Prime 1637412938808552023 := by
  apply prime_from 1637412938808552023 5 8 [(2, 1), (13, 1), (62977420723405847, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_62977420723405847

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1869533805437661607 : Nat.Prime 1869533805437661607 := by
  apply prime_from 1869533805437661607 3 8 [(2, 1), (3, 1), (622277, 1), (500723902013, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_622277
  · exact p_500723902013

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2523228945996153559 : Nat.Prime 2523228945996153559 := by
  apply prime_from 2523228945996153559 3 8 [(2, 1), (3, 1), (43, 1), (383, 1), (31393, 1), (813402229, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_31393
  · exact p_813402229

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2525843285567784877 : Nat.Prime 2525843285567784877 := by
  apply prime_from 2525843285567784877 2 8 [(2, 2), (3, 1), (101, 1), (5501, 1), (378845503273, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_378845503273

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5501155989537592147 : Nat.Prime 5501155989537592147 := by
  apply prime_from 5501155989537592147 2 8 [(2, 1), (3, 2), (7, 1), (20090599, 1), (2173154129, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_20090599
  · exact p_2173154129

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14189089642670811181 : Nat.Prime 14189089642670811181 := by
  apply prime_from 14189089642670811181 2 8 [(2, 2), (3, 1), (5, 1), (13, 1), (173, 1), (105151101546397, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_105151101546397

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_21979146016022698891 : Nat.Prime 21979146016022698891 := by
  apply prime_from 21979146016022698891 2 9 [(2, 1), (3, 2), (5, 1), (29, 1), (8421128741771149, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_8421128741771149

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_24584552300028816451 : Nat.Prime 24584552300028816451 := by
  apply prime_from 24584552300028816451 3 9 [(2, 1), (3, 5), (5, 2), (19, 1), (31, 1), (16519, 1), (207963433, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_16519
  · exact p_207963433

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_34993397813102657363 : Nat.Prime 34993397813102657363 := by
  apply prime_from 34993397813102657363 2 9 [(2, 1), (7, 1), (73, 1), (557, 1), (33037, 1), (1860713119, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_33037
  · exact p_1860713119

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_64174511176018260947 : Nat.Prime 64174511176018260947 := by
  apply prime_from 64174511176018260947 2 9 [(2, 1), (24943, 1), (1286423268572711, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact p_24943
  · exact p_1286423268572711

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_67221155606245628291 : Nat.Prime 67221155606245628291 := by
  apply prime_from 67221155606245628291 2 9 [(2, 1), (5, 1), (47, 1), (14947, 1), (123269, 1), (77624749, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14947
  · exact p_123269
  · exact p_77624749

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_75233667462026213617 : Nat.Prime 75233667462026213617 := by
  apply prime_from 75233667462026213617 5 9 [(2, 4), (3, 1), (7, 1), (83, 1), (9803, 1), (275192035619, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_275192035619

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_79548989112818671091 : Nat.Prime 79548989112818671091 := by
  apply prime_from 79548989112818671091 6 9 [(2, 1), (5, 1), (79, 1), (199, 1), (2038019, 1), (248282591, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2038019
  · exact p_248282591

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_85337232196804809313 : Nat.Prime 85337232196804809313 := by
  apply prime_from 85337232196804809313 10 9 [(2, 5), (3, 1), (7, 1), (13, 1), (37, 1), (264012326121191, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_264012326121191

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_243039394706896008911 : Nat.Prime 243039394706896008911 := by
  apply prime_from 243039394706896008911 7 9 [(2, 1), (5, 1), (13, 1), (1869533805437661607, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1869533805437661607

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_452156052101963384789 : Nat.Prime 452156052101963384789 := by
  apply prime_from 452156052101963384789 2 9 [(2, 2), (1171, 1), (96532035034578007, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_96532035034578007

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1104241798721498452291 : Nat.Prime 1104241798721498452291 := by
  apply prime_from 1104241798721498452291 12 9 [(2, 1), (3, 4), (5, 1), (11, 1), (113, 1), (9769, 1), (112268501327, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_112268501327

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1141629180401976895873 : Nat.Prime 1141629180401976895873 := by
  apply prime_from 1141629180401976895873 5 9 [(2, 7), (3, 2), (31, 1), (593, 1), (390347, 1), (138103711, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_390347
  · exact p_138103711

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1244086077897923698433 : Nat.Prime 1244086077897923698433 := by
  apply prime_from 1244086077897923698433 3 9 [(2, 8), (71, 2), (964037143778767, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_964037143778767

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2908583487240515402687 : Nat.Prime 2908583487240515402687 := by
  apply prime_from 2908583487240515402687 5 9 [(2, 1), (103, 1), (2232231097, 1), (6325213073, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2232231097
  · exact p_6325213073

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4889940029309876547089 : Nat.Prime 4889940029309876547089 := by
  apply prime_from 4889940029309876547089 3 10 [(2, 4), (61, 1), (33403, 1), (2299571, 1), (65226101, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_33403
  · exact p_2299571
  · exact p_65226101

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5770338946481798744593 : Nat.Prime 5770338946481798744593 := by
  apply prime_from 5770338946481798744593 5 10 [(2, 4), (3, 1), (23, 1), (61, 1), (197, 1), (434946849638269, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_434946849638269

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_6963303732703100243107 : Nat.Prime 6963303732703100243107 := by
  apply prime_from 6963303732703100243107 5 10 [(2, 1), (3, 1), (11701, 1), (99183883609707151, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_11701
  · exact p_99183883609707151

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_50795122741188928805387 : Nat.Prime 50795122741188928805387 := by
  apply prime_from 50795122741188928805387 2 10 [(2, 1), (23, 1), (1104241798721498452291, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1104241798721498452291

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_59372021171164475019217 : Nat.Prime 59372021171164475019217 := by
  apply prime_from 59372021171164475019217 5 10 [(2, 4), (3, 1), (17, 1), (29, 2), (61, 1), (1418292623274851, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1418292623274851

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_106237682727815480452669 : Nat.Prime 106237682727815480452669 := by
  apply prime_from 106237682727815480452669 6 10 [(2, 2), (3, 2), (243799, 1), (912979, 1), (13258163803, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_243799
  · exact p_912979
  · exact p_13258163803

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1151101331078074715722127 : Nat.Prime 1151101331078074715722127 := by
  apply prime_from 1151101331078074715722127 5 10 [(2, 1), (78326907683, 1), (7348058062861, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact p_78326907683
  · exact p_7348058062861

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1231386428375819529861227 : Nat.Prime 1231386428375819529861227 := by
  apply prime_from 1231386428375819529861227 5 11 [(2, 1), (19, 1), (31728297889, 1), (1021325068343, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_31728297889
  · exact p_1021325068343

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1305432789968689366464859 : Nat.Prime 1305432789968689366464859 := by
  apply prime_from 1305432789968689366464859 13 11 [(2, 1), (3, 1), (7, 1), (17, 2), (131, 1), (1069, 1), (767994983268319, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_767994983268319

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2427114707434268120926259 : Nat.Prime 2427114707434268120926259 := by
  apply prime_from 2427114707434268120926259 2 11 [(2, 1), (7, 2), (37, 1), (41, 1), (479, 1), (34083417312864947, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_34083417312864947

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5941755108040483583716009 : Nat.Prime 5941755108040483583716009 := by
  apply prime_from 5941755108040483583716009 7 11 [(2, 3), (3, 1), (199, 1), (1244086077897923698433, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1244086077897923698433

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_6077902150447184433898913 : Nat.Prime 6077902150447184433898913 := by
  apply prime_from 6077902150447184433898913 3 11 [(2, 5), (13, 1), (15218719, 1), (960024408611903, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_15218719
  · exact p_960024408611903

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_45043713855828442529396147 : Nat.Prime 45043713855828442529396147 := by
  apply prime_from 45043713855828442529396147 2 11 [(2, 1), (7, 1), (403715908811, 1), (7969485626749, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_403715908811
  · exact p_7969485626749

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_205234007977064948792306021 : Nat.Prime 205234007977064948792306021 := by
  apply prime_from 205234007977064948792306021 2 11 [(2, 2), (5, 1), (23, 1), (93077, 1), (532662259, 1), (8999060909, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_93077
  · exact p_532662259
  · exact p_8999060909

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_291280009243618888211558641 : Nat.Prime 291280009243618888211558641 := by
  apply prime_from 291280009243618888211558641 17 11 [(2, 4), (3, 1), (5, 1), (23, 1), (89, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (2931542417, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_2931542417

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_692709477974487648734443327 : Nat.Prime 692709477974487648734443327 := by
  apply prime_from 692709477974487648734443327 3 12 [(2, 1), (3, 2), (715219449257, 1), (53807065687951, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_715219449257
  · exact p_53807065687951

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3333234825331304747175314879 : Nat.Prime 3333234825331304747175314879 := by
  apply prime_from 3333234825331304747175314879 41 12 [(2, 1), (37, 1), (45043713855828442529396147, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_45043713855828442529396147

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4126631533969610752526181761 : Nat.Prime 4126631533969610752526181761 := by
  apply prime_from 4126631533969610752526181761 3 12 [(2, 7), (5, 1), (101, 1), (25301, 1), (2523228945996153559, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_25301
  · exact p_2523228945996153559

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_21034716362691221244732364781 : Nat.Prime 21034716362691221244732364781 := by
  apply prime_from 21034716362691221244732364781 3 12 [(2, 2), (5, 1), (23, 1), (907, 1), (8719, 1), (406247, 1), (14233598036243, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_406247
  · exact p_14233598036243

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_23671081086314001882675700393 : Nat.Prime 23671081086314001882675700393 := by
  apply prime_from 23671081086314001882675700393 10 12 [(2, 3), (3, 2), (7, 2), (271, 1), (5591, 1), (81647, 1), (386537, 1), (140313491, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_81647
  · exact p_386537
  · exact p_140313491

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_35542616342885992202546850949 : Nat.Prime 35542616342885992202546850949 := by
  apply prime_from 35542616342885992202546850949 2 12 [(2, 2), (3, 2), (157, 1), (24001, 1), (229309, 1), (1142606796877361, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_24001
  · exact p_229309
  · exact p_1142606796877361

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_35695338233523972669330604417 : Nat.Prime 35695338233523972669330604417 := by
  apply prime_from 35695338233523972669330604417 5 12 [(2, 7), (3, 2), (109, 1), (10834345897, 1), (26237945626271, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_10834345897
  · exact p_26237945626271

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_48432859349712180667538561609 : Nat.Prime 48432859349712180667538561609 := by
  apply prime_from 48432859349712180667538561609 3 12 [(2, 3), (426673421, 1), (14189089642670811181, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact p_426673421
  · exact p_14189089642670811181

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_72348929868891011654068445743 : Nat.Prime 72348929868891011654068445743 := by
  apply prime_from 72348929868891011654068445743 3 12 [(2, 1), (3, 1), (51222041744603, 1), (235409494964519, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_51222041744603
  · exact p_235409494964519

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_84159375948762099254554456081 : Nat.Prime 84159375948762099254554456081 := by
  apply prime_from 84159375948762099254554456081 83 13 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (97, 1), (257, 1), (421, 1), (673, 1), (859, 1), (90841, 1), (137089, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_90841
  · exact p_137089

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_84179842077657862011867889681 : Nat.Prime 84179842077657862011867889681 := by
  apply prime_from 84179842077657862011867889681 29 13 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (241, 1), (257, 1), (6619, 1), (184349833435309, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_184349833435309

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_254697295909573204954870539927521 : Nat.Prime 254697295909573204954870539927521 := by
  apply prime_from 254697295909573204954870539927521 3 14 [(2, 5), (5, 1), (23, 1), (547, 1), (77273569, 1), (1637412938808552023, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_77273569
  · exact p_1637412938808552023

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1151524422482295553314574782122753 : Nat.Prime 1151524422482295553314574782122753 := by
  apply prime_from 1151524422482295553314574782122753 3 14 [(2, 8), (66915574937, 1), (67221155606245628291, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact p_66915574937
  · exact p_67221155606245628291

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2488196881582734135904733409191377 : Nat.Prime 2488196881582734135904733409191377 := by
  apply prime_from 2488196881582734135904733409191377 5 14 [(2, 4), (3, 1), (7, 1), (17, 1), (29, 1), (1099363, 1), (4239013, 1), (3223240267670723, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1099363
  · exact p_4239013
  · exact p_3223240267670723

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12243864122465612155106392056552353 : Nat.Prime 12243864122465612155106392056552353 := by
  apply prime_from 12243864122465612155106392056552353 3 15 [(2, 5), (13, 1), (41, 1), (582971, 1), (1231386428375819529861227, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_582971
  · exact p_1231386428375819529861227

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_130106157326452186912370564274107987 : Nat.Prime 130106157326452186912370564274107987 := by
  apply prime_from 130106157326452186912370564274107987 2 15 [(2, 1), (31, 1), (67, 1), (1489, 1), (21034716362691221244732364781, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_21034716362691221244732364781

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_576694829762330794568961139476826913 : Nat.Prime 576694829762330794568961139476826913 := by
  apply prime_from 576694829762330794568961139476826913 3 15 [(2, 5), (11, 1), (109, 1), (313, 1), (945389, 1), (50795122741188928805387, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_945389
  · exact p_50795122741188928805387

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_3435950210316335724157758000789490561 : Nat.Prime 3435950210316335724157758000789490561 := by
  apply prime_from 3435950210316335724157758000789490561 7 16 [(2, 7), (3, 1), (5, 1), (19, 1), (23, 1), (173, 1), (23671081086314001882675700393, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_23671081086314001882675700393

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_7641174987033350348121556196765455667 : Nat.Prime 7641174987033350348121556196765455667 := by
  apply prime_from 7641174987033350348121556196765455667 2 16 [(2, 1), (267034133, 1), (52986524538449, 1), (270021246450149, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact p_267034133
  · exact p_52986524538449
  · exact p_270021246450149

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_39154076560113610487929349028530941903 : Nat.Prime 39154076560113610487929349028530941903 := by
  apply prime_from 39154076560113610487929349028530941903 5 16 [(2, 1), (3, 1), (11, 1), (12248783, 1), (48432859349712180667538561609, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12248783
  · exact p_48432859349712180667538561609

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_111613121628222758928494408738855947447 : Nat.Prime 111613121628222758928494408738855947447 := by
  apply prime_from 111613121628222758928494408738855947447 3 16 [(2, 1), (3, 1), (29, 1), (1607825897, 1), (44285823139, 1), (9008702925596263, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1607825897
  · exact p_44285823139
  · exact p_9008702925596263

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_748835148729268334115912507283014655367 : Nat.Prime 748835148729268334115912507283014655367 := by
  apply prime_from 748835148729268334115912507283014655367 7 17 [(2, 1), (7, 2), (7641174987033350348121556196765455667, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_7641174987033350348121556196765455667

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1058845473316292572241703041514628906301 : Nat.Prime 1058845473316292572241703041514628906301 := by
  apply prime_from 1058845473316292572241703041514628906301 2 17 [(2, 2), (5, 2), (51521, 1), (61657, 1), (3333234825331304747175314879, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_51521
  · exact p_61657
  · exact p_3333234825331304747175314879

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_275509565477848842604777623828011666349761 : Nat.Prime 275509565477848842604777623828011666349761 := by
  apply prime_from 275509565477848842604777623828011666349761 3 18 [(2, 6), (5, 1), (11, 1), (9767, 1), (1150846739177, 1), (6963303732703100243107, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1150846739177
  · exact p_6963303732703100243107

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_966033976301436682531093389242485622869847 : Nat.Prime 966033976301436682531093389242485622869847 := by
  apply prime_from 966033976301436682531093389242485622869847 5 18 [(2, 1), (13, 1), (17, 1), (9689, 1), (43358009, 1), (2059754419, 1), (2525843285567784877, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_43358009
  · exact p_2059754419
  · exact p_2525843285567784877

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14767689550320172808742174828062347720350769 : Nat.Prime 14767689550320172808742174828062347720350769 := by
  apply prime_from 14767689550320172808742174828062347720350769 7 18 [(2, 4), (3, 1), (83, 1), (10909, 1), (490520489, 1), (692709477974487648734443327, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_10909
  · exact p_490520489
  · exact p_692709477974487648734443327

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  apply prime_from 20988936657440586486151264256610222593863921 17 18 [(2, 4), (3, 3), (5, 1), (7, 1), (13, 1), (19, 1), (37, 1), (73, 1), (97, 1), (109, 1), (241, 1), (257, 1), (433, 1), (577, 1), (673, 1), (38737, 1), (487824887233, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_38737
  · exact p_487824887233

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_569012351018514401638670364738245866627097387 : Nat.Prime 569012351018514401638670364738245866627097387 := by
  apply prime_from 569012351018514401638670364738245866627097387 2 19 [(2, 1), (19, 1), (31, 1), (43, 1), (9758754467159317, 1), (1151101331078074715722127, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_9758754467159317
  · exact p_1151101331078074715722127

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_992005069953996722026755979686303668059315249 : Nat.Prime 992005069953996722026755979686303668059315249 := by
  apply prime_from 992005069953996722026755979686303668059315249 17 19 [(2, 4), (3, 4), (89, 1), (107, 1), (55073, 1), (265303153063451, 1), (5501155989537592147, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_55073
  · exact p_265303153063451
  · exact p_5501155989537592147

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1367423795137569629093068960789941230917302631 : Nat.Prime 1367423795137569629093068960789941230917302631 := by
  apply prime_from 1367423795137569629093068960789941230917302631 6 19 [(2, 1), (3, 1), (5, 1), (23, 1), (31, 1), (21979146016022698891, 1), (2908583487240515402687, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_21979146016022698891
  · exact p_2908583487240515402687

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_14877079832401999924180463728278254057142730223 : Nat.Prime 14877079832401999924180463728278254057142730223 := by
  apply prime_from 14877079832401999924180463728278254057142730223 5 20 [(2, 1), (7, 1), (83, 1), (2083, 1), (38767, 1), (4460779, 1), (35542616342885992202546850949, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_38767
  · exact p_4460779
  · exact p_35542616342885992202546850949

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_4667813439458532797392797231517680422795032583489 : Nat.Prime 4667813439458532797392797231517680422795032583489 := by
  apply prime_from 4667813439458532797392797231517680422795032583489 3 21 [(2, 6), (29, 1), (59, 1), (71, 1), (46990145803, 1), (160614111709, 1), (79548989112818671091, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_46990145803
  · exact p_160614111709
  · exact p_79548989112818671091

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_38608979869428210686559330362638245355335498797441 : Nat.Prime 38608979869428210686559330362638245355335498797441 := by
  apply prime_from 38608979869428210686559330362638245355335498797441 3 21 [(2, 7), (5, 1), (11, 2), (14733654413, 1), (74838341633743, 1), (452156052101963384789, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14733654413
  · exact p_74838341633743
  · exact p_452156052101963384789

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1539170956676406455508302314087625735988080931556139 : Nat.Prime 1539170956676406455508302314087625735988080931556139 := by
  apply prime_from 1539170956676406455508302314087625735988080931556139 2 22 [(2, 1), (11, 1), (19, 1), (231589, 1), (4950965171, 1), (11504996404894183, 1), (279136283689119533, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_231589
  · exact p_4950965171
  · exact p_11504996404894183
  · exact p_279136283689119533

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_13658812865194719458678173652963888108643103227528571 : Nat.Prime 13658812865194719458678173652963888108643103227528571 := by
  apply prime_from 13658812865194719458678173652963888108643103227528571 3 22 [(2, 1), (3, 2), (5, 1), (7, 3), (13, 1), (233, 1), (24584552300028816451, 1), (5941755108040483583716009, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_24584552300028816451
  · exact p_5941755108040483583716009

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_190374597852954538199225121833066632780162457369618243 : Nat.Prime 190374597852954538199225121833066632780162457369618243 := by
  apply prime_from 190374597852954538199225121833066632780162457369618243 2 23 [(2, 1), (7, 1), (197, 1), (45281, 1), (249821506698293, 1), (494948975616037, 1), (12328449901190419, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_45281
  · exact p_249821506698293
  · exact p_494948975616037
  · exact p_12328449901190419

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_218541005843115511338850778447422209738289651640457137 : Nat.Prime 218541005843115511338850778447422209738289651640457137 := by
  apply prime_from 218541005843115511338850778447422209738289651640457137 3 23 [(2, 4), (13658812865194719458678173652963888108643103227528571, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_13658812865194719458678173652963888108643103227528571

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_59172164645028610815834244303800378546656478925516031549 : Nat.Prime 59172164645028610815834244303800378546656478925516031549 := by
  apply prime_from 59172164645028610815834244303800378546656478925516031549 2 24 [(2, 2), (163, 1), (27031, 1), (183619517, 1), (75233667462026213617, 1), (243039394706896008911, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_27031
  · exact p_183619517
  · exact p_75233667462026213617
  · exact p_243039394706896008911

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_360687238786837177341668261728080124621517496660889840171 : Nat.Prime 360687238786837177341668261728080124621517496660889840171 := by
  apply prime_from 360687238786837177341668261728080124621517496660889840171 2 24 [(2, 1), (3, 1), (5, 1), (337, 1), (40559, 1), (49957, 1), (480737347, 1), (28056510353, 1), (1305432789968689366464859, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_40559
  · exact p_49957
  · exact p_480737347
  · exact p_28056510353
  · exact p_1305432789968689366464859

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1867935023317328048519811865525337712653538206737478396129 : Nat.Prime 1867935023317328048519811865525337712653538206737478396129 := by
  apply prime_from 1867935023317328048519811865525337712653538206737478396129 6 24 [(2, 5), (7, 1), (11, 1), (139, 1), (14561, 1), (1202528287, 1), (56197271483, 1), (116953890373, 1), (47390343388806961, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14561
  · exact p_1202528287
  · exact p_56197271483
  · exact p_116953890373
  · exact p_47390343388806961

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_12984740596326138384300057422210884486374629879792034246157 : Nat.Prime 12984740596326138384300057422210884486374629879792034246157 := by
  apply prime_from 12984740596326138384300057422210884486374629879792034246157 5 25 [(2, 2), (3, 2), (360687238786837177341668261728080124621517496660889840171, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_360687238786837177341668261728080124621517496660889840171

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_847676809695323228372386223737948820266344360100553839813537 : Nat.Prime 847676809695323228372386223737948820266344360100553839813537 := by
  apply prime_from 847676809695323228372386223737948820266344360100553839813537 5 25 [(2, 5), (3, 1), (109, 1), (277, 1), (276197801784187, 1), (1058845473316292572241703041514628906301, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_276197801784187
  · exact p_1058845473316292572241703041514628906301

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1113767094422199900605896348724787045161997478687751948513969 : Nat.Prime 1113767094422199900605896348724787045161997478687751948513969 := by
  apply prime_from 1113767094422199900605896348724787045161997478687751948513969 3 25 [(2, 4), (67, 1), (13903, 1), (192613, 1), (3476083693, 1), (111613121628222758928494408738855947447, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_13903
  · exact p_192613
  · exact p_3476083693
  · exact p_111613121628222758928494408738855947447

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_5669586229480120735856356719714111819572775485914444634179633 : Nat.Prime 5669586229480120735856356719714111819572775485914444634179633 := by
  apply prime_from 5669586229480120735856356719714111819572775485914444634179633 10 26 [(2, 4), (3, 2), (11, 1), (199, 1), (4079, 1), (6829, 1), (106237682727815480452669, 1), (6077902150447184433898913, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_106237682727815480452669
  · exact p_6077902150447184433898913

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8469440919770574005769693908434732506225873994236085602665729 : Nat.Prime 8469440919770574005769693908434732506225873994236085602665729 := by
  apply prime_from 8469440919770574005769693908434732506225873994236085602665729 6 26 [(2, 8), (11, 2), (19, 1), (389, 1), (82627403527, 1), (2181487720543249, 1), (205234007977064948792306021, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_82627403527
  · exact p_2181487720543249
  · exact p_205234007977064948792306021

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_564779674221159103804418115379749204301060231195437851667093933547 : Nat.Prime 564779674221159103804418115379749204301060231195437851667093933547 := by
  apply prime_from 564779674221159103804418115379749204301060231195437851667093933547 2 28 [(2, 1), (3, 1), (7, 2), (394101937, 1), (8566461461, 1), (569012351018514401638670364738245866627097387, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_394101937
  · exact p_8566461461
  · exact p_569012351018514401638670364738245866627097387

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_23877558370585153535255125267231814835993843079185883107034076803873 : Nat.Prime 23877558370585153535255125267231814835993843079185883107034076803873 := by
  apply prime_from 23877558370585153535255125267231814835993843079185883107034076803873 13 28 [(2, 5), (3, 3), (7, 1), (71, 1), (73, 1), (12183418997, 1), (54294344049046663, 1), (1151524422482295553314574782122753, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12183418997
  · exact p_54294344049046663
  · exact p_1151524422482295553314574782122753

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_55861799521232816655091707637182753944289863494318023262600720752701 : Nat.Prime 55861799521232816655091707637182753944289863494318023262600720752701 := by
  apply prime_from 55861799521232816655091707637182753944289863494318023262600720752701 2 29 [(2, 2), (5, 2), (59, 1), (33703, 1), (1599823, 1), (2427114707434268120926259, 1), (72348929868891011654068445743, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_33703
  · exact p_1599823
  · exact p_2427114707434268120926259
  · exact p_72348929868891011654068445743

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_111723599042465633310183415274365507888579726988636046525201441505403 : Nat.Prime 111723599042465633310183415274365507888579726988636046525201441505403 := by
  apply prime_from 111723599042465633310183415274365507888579726988636046525201441505403 2 29 [(2, 1), (55861799521232816655091707637182753944289863494318023262600720752701, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact (by norm_num)
  · exact p_55861799521232816655091707637182753944289863494318023262600720752701

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_750305988172977439124935900508680523429897046359842693070433217278337 : Nat.Prime 750305988172977439124935900508680523429897046359842693070433217278337 := by
  apply prime_from 750305988172977439124935900508680523429897046359842693070433217278337 5 29 [(2, 7), (3, 1), (61, 1), (107, 1), (4603, 1), (20663, 1), (3258118108669, 1), (966033976301436682531093389242485622869847, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_20663
  · exact p_3258118108669
  · exact p_966033976301436682531093389242485622869847

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_889699724270954868382634043341555740249741984247578510445178451442481793 : Nat.Prime 889699724270954868382634043341555740249741984247578510445178451442481793 := by
  apply prime_from 889699724270954868382634043341555740249741984247578510445178451442481793 20 30 [(2, 7), (3, 1), (7, 1), (13, 1), (73, 1), (401, 1), (58463648293688867, 1), (14877079832401999924180463728278254057142730223, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_58463648293688867
  · exact p_14877079832401999924180463728278254057142730223

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_38270370273627701558694122020168438884826027965104715922556374000428385841 : Nat.Prime 38270370273627701558694122020168438884826027965104715922556374000428385841 := by
  apply prime_from 38270370273627701558694122020168438884826027965104715922556374000428385841 3 31 [(2, 4), (5, 1), (23, 1), (1601812075093, 1), (12984740596326138384300057422210884486374629879792034246157, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_1601812075093
  · exact p_12984740596326138384300057422210884486374629879792034246157

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_561089862628529469701880307617682175171538701774485416358584106265670728689 : Nat.Prime 561089862628529469701880307617682175171538701774485416358584106265670728689 := by
  apply prime_from 561089862628529469701880307617682175171538701774485416358584106265670728689 17 32 [(2, 4), (3, 1), (7, 1), (71, 1), (59627, 1), (1804923914527, 1), (218541005843115511338850778447422209738289651640457137, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_59627
  · exact p_1804923914527
  · exact p_218541005843115511338850778447422209738289651640457137

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_6846308393020964165241534187187578280122560160805821004078877538585253503361 : Nat.Prime 6846308393020964165241534187187578280122560160805821004078877538585253503361 := by
  apply prime_from 6846308393020964165241534187187578280122560160805821004078877538585253503361 3 32 [(2, 7), (5, 1), (7, 1), (103, 1), (797, 1), (12094726112850793, 1), (1539170956676406455508302314087625735988080931556139, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_12094726112850793
  · exact p_1539170956676406455508302314087625735988080931556139

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_15652605325219818652993083172107461429783643502979960839389487552451781198261880337 : Nat.Prime 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 := by
  apply prime_from 15652605325219818652993083172107461429783643502979960839389487552451781198261880337 3 35 [(2, 4), (71, 1), (79, 1), (48341, 1), (432120791096026381, 1), (64174511176018260947, 1), (130106157326452186912370564274107987, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_48341
  · exact p_432120791096026381
  · exact p_64174511176018260947
  · exact p_130106157326452186912370564274107987

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 : Nat.Prime 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 := by
  apply prime_from 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001 7 36 [(2, 4), (3, 2), (5, 3), (23, 1), (5701, 1), (3411721, 1), (18632456228623, 1), (59172164645028610815834244303800378546656478925516031549, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_3411721
  · exact p_18632456228623
  · exact p_59172164645028610815834244303800378546656478925516031549

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_36034153124236158775665988887328808295354925107894665253667088041792025629199746059239041 : Nat.Prime 36034153124236158775665988887328808295354925107894665253667088041792025629199746059239041 := by
  apply prime_from 36034153124236158775665988887328808295354925107894665253667088041792025629199746059239041 7 37 [(2, 7), (3, 1), (5, 1), (37, 1), (41, 1), (11261, 1), (1945232393633, 1), (564779674221159103804418115379749204301060231195437851667093933547, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_11261
  · exact p_1945232393633
  · exact p_564779674221159103804418115379749204301060231195437851667093933547

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_588943501843708599443948572545716455743917429442946085514657968934735722314417529833656361841 : Nat.Prime 588943501843708599443948572545716455743917429442946085514657968934735722314417529833656361841 := by
  apply prime_from 588943501843708599443948572545716455743917429442946085514657968934735722314417529833656361841 3 39 [(2, 4), (5, 1), (29, 1), (101, 1), (14407, 1), (2383883, 1), (655029509, 1), (111723599042465633310183415274365507888579726988636046525201441505403, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_14407
  · exact p_2383883
  · exact p_655029509
  · exact p_111723599042465633310183415274365507888579726988636046525201441505403

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 : Nat.Prime 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 := by
  apply prime_from 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761 29 44 [(2, 4), (3, 1), (5, 1), (23, 1), (89, 1), (257, 1), (353, 1), (397, 1), (683, 1), (2113, 1), (65537, 1), (229153, 1), (5304641, 1), (119782433, 1), (2931542417, 1), (43872038849, 1), (275509565477848842604777623828011666349761, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_65537
  · exact p_229153
  · exact p_5304641
  · exact p_119782433
  · exact p_2931542417
  · exact p_43872038849
  · exact p_275509565477848842604777623828011666349761

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001 : Nat.Prime 1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001 := by
  apply prime_from 1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001 15 45 [(2, 6), (5, 3), (97, 1), (34993397813102657363, 1), (39154076560113610487929349028530941903, 1), (1367423795137569629093068960789941230917302631, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_34993397813102657363
  · exact p_39154076560113610487929349028530941903
  · exact p_1367423795137569629093068960789941230917302631

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem p_2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713 : Nat.Prime 2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713 := by
  apply prime_from 2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713 13 49 [(2, 5), (3, 1), (7, 1), (113, 1), (457, 1), (5129671, 1), (97756123781, 1), (748835148729268334115912507283014655367, 1), (190374597852954538199225121833066632780162457369618243, 1)] (by decide) (by decide +kernel) (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro pe hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact (by norm_num)
  · exact p_5129671
  · exact p_97756123781
  · exact p_748835148729268334115912507283014655367
  · exact p_190374597852954538199225121833066632780162457369618243

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_196 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^196+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 837163165202568098603577847371593183719441581670469473) [17, 7057] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_204 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^204+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 45233568650748628517680260257758703031024473270919953) [17, 17, 241, 8161] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_212 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^212+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 228741095328993655528152185934252940490841504438551857) [17, 1692645313] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_1692645313, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_220 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^220+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 41717250379433276408280596255504378400335501126983777) [17, 353, 61681, 109121] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_61681, by decide⟩
  · exact ⟨p_109121, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_228 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^228+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 6432429678663891121323463407135672135887422309431217) [17, 241, 1217, 90289, 148961] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_90289, by decide⟩
  · exact ⟨p_148961, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_236 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^236+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 765373489) [17, 1889, 11329, 84961, 4667813439458532797392797231517680422795032583489] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_11329, by decide⟩
  · exact ⟨p_84961, by decide⟩
  · exact ⟨p_4667813439458532797392797231517680422795032583489, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_244 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^244+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 9200725871078697500072796227876997617) [17, 977, 37831175201, 4889940029309876547089] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_37831175201, by decide⟩
  · exact ⟨p_4889940029309876547089, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_252 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^252+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1466962600277070631432541434411572680474127166668014401) [17, 241, 433, 1009, 3361, 21169, 38737] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_21169, by decide⟩
  · exact ⟨p_38737, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_260 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^260+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 8404612075551964593768812837442397665222020048278166161) [17, 42641, 61681, 858001, 5746001] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_42641, by decide⟩
  · exact ⟨p_61681, by decide⟩
  · exact ⟨p_858001, by decide⟩
  · exact ⟨p_5746001, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_268 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^268+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 75041, 333808138537249, 1113767094422199900605896348724787045161997478687751948513969] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_75041, by decide⟩
  · exact ⟨p_333808138537249, by decide⟩
  · exact ⟨p_1113767094422199900605896348724787045161997478687751948513969, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_276 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^276+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 17631969887860014158574508770817) [17, 241, 5770338946481798744593, 291280009243618888211558641] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_5770338946481798744593, by decide⟩
  · exact ⟨p_291280009243618888211558641, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_284 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^284+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 2273, 1433633, 561089862628529469701880307617682175171538701774485416358584106265670728689] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_1433633, by decide⟩
  · exact ⟨p_561089862628529469701880307617682175171538701774485416358584106265670728689, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_292 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^292+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 19602880710043505617) [17, 23877558370585153535255125267231814835993843079185883107034076803873] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_23877558370585153535255125267231814835993843079185883107034076803873, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_300 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^300+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1461503031127477825099979369543473122548042956801) [17, 241, 401, 61681, 340801, 2787601, 3173389601, 4562284561] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_61681, by decide⟩
  · exact ⟨p_340801, by decide⟩
  · exact ⟨p_2787601, by decide⟩
  · exact ⟨p_3173389601, by decide⟩
  · exact ⟨p_4562284561, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_308 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^308+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 353, 13553, 15790321, 2931542417, 74153335873, 1867935023317328048519811865525337712653538206737478396129] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_13553, by decide⟩
  · exact ⟨p_15790321, by decide⟩
  · exact ⟨p_2931542417, by decide⟩
  · exact ⟨p_74153335873, by decide⟩
  · exact ⟨p_1867935023317328048519811865525337712653538206737478396129, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_316 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^316+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 504337, 994769, 15652605325219818652993083172107461429783643502979960839389487552451781198261880337] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_504337, by decide⟩
  · exact ⟨p_994769, by decide⟩
  · exact ⟨p_15652605325219818652993083172107461429783643502979960839389487552451781198261880337, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_324 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^324+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 81863037797018867735398649450276151010134575892323336401) [17, 241, 433, 1297, 3889, 38737, 30433969, 33975937, 1164777409] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_38737, by decide⟩
  · exact ⟨p_30433969, by decide⟩
  · exact ⟨p_33975937, by decide⟩
  · exact ⟨p_1164777409, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_332 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^332+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 2915547797343721112173446482628529057775979692132113) [17, 11953, 14767689550320172808742174828062347720350769] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_11953, by decide⟩
  · exact ⟨p_14767689550320172808742174828062347720350769, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_340 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^340+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 5102817262758291531656753351321707645149534459906733601) [17, 17, 1361, 61681, 354689, 12717361, 1392971637361, 2879347902817] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_61681, by decide⟩
  · exact ⟨p_354689, by decide⟩
  · exact ⟨p_12717361, by decide⟩
  · exact ⟨p_1392971637361, by decide⟩
  · exact ⟨p_2879347902817, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_348 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^348+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 46512023061681287803476818080309810091964957222473729) [17, 241, 59393, 82129, 10389476529713761, 59372021171164475019217] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_59393, by decide⟩
  · exact ⟨p_82129, by decide⟩
  · exact ⟨p_10389476529713761, by decide⟩
  · exact ⟨p_59372021171164475019217, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_356 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^356+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_8634347730786151573123090429372562600645891723927646583482687395339003768803707512734187494061649643499761, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_364 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^364+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 858001, 15790321, 308761441, 593914915675537, 889699724270954868382634043341555740249741984247578510445178451442481793] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_858001, by decide⟩
  · exact ⟨p_15790321, by decide⟩
  · exact ⟨p_308761441, by decide⟩
  · exact ⟨p_593914915675537, by decide⟩
  · exact ⟨p_889699724270954868382634043341555740249741984247578510445178451442481793, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_372 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^372+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1889440425670100451996180195442651130966948029537) [17, 241, 1489, 29761, 290657, 3770202641, 22415398357688737, 1141629180401976895873] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_29761, by decide⟩
  · exact ⟨p_290657, by decide⟩
  · exact ⟨p_3770202641, by decide⟩
  · exact ⟨p_22415398357688737, by decide⟩
  · exact ⟨p_1141629180401976895873, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_380 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^380+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 153787279330237476887106331233239525756635010497681) [17, 1217, 61681, 148961, 24517014940753, 3435950210316335724157758000789490561] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_61681, by decide⟩
  · exact ⟨p_148961, by decide⟩
  · exact ⟨p_24517014940753, by decide⟩
  · exact ⟨p_3435950210316335724157758000789490561, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_388 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^388+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 25507121, 1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_25507121, by decide⟩
  · exact ⟨p_1453877963178138896046426642058339479766721357185952218845250161520480654019427312503941108372323925802584001, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_396 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^396+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 241, 353, 433, 7393, 38737, 1761345169, 2931542417, 98618273953, 311712063697, 5669586229480120735856356719714111819572775485914444634179633] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_38737, by decide⟩
  · exact ⟨p_1761345169, by decide⟩
  · exact ⟨p_2931542417, by decide⟩
  · exact ⟨p_98618273953, by decide⟩
  · exact ⟨p_311712063697, by decide⟩
  · exact ⟨p_5669586229480120735856356719714111819572775485914444634179633, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_404 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^404+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 4126631533969610752526181761, 588943501843708599443948572545716455743917429442946085514657968934735722314417529833656361841] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_4126631533969610752526181761, by decide⟩
  · exact ⟨p_588943501843708599443948572545716455743917429442946085514657968934735722314417529833656361841, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_412 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^412+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 454849, 667441, 40151873, 52317884766401, 142500609730433, 6846308393020964165241534187187578280122560160805821004078877538585253503361] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_454849, by decide⟩
  · exact ⟨p_667441, by decide⟩
  · exact ⟨p_40151873, by decide⟩
  · exact ⟨p_52317884766401, by decide⟩
  · exact ⟨p_142500609730433, by decide⟩
  · exact ⟨p_6846308393020964165241534187187578280122560160805821004078877538585253503361, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_420 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^420+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 54169520413224311136354324156824071681) [17, 241, 3361, 61681, 127681, 1130641, 15790321, 755667361, 4562284561, 88959882481, 84179842077657862011867889681] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_61681, by decide⟩
  · exact ⟨p_127681, by decide⟩
  · exact ⟨p_1130641, by decide⟩
  · exact ⟨p_15790321, by decide⟩
  · exact ⟨p_755667361, by decide⟩
  · exact ⟨p_4562284561, by decide⟩
  · exact ⟨p_88959882481, by decide⟩
  · exact ⟨p_84179842077657862011867889681, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_428 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^428+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 4209809, 13012913, 992005069953996722026755979686303668059315249, 750305988172977439124935900508680523429897046359842693070433217278337] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_4209809, by decide⟩
  · exact ⟨p_13012913, by decide⟩
  · exact ⟨p_992005069953996722026755979686303668059315249, by decide⟩
  · exact ⟨p_750305988172977439124935900508680523429897046359842693070433217278337, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_436 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^436+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 598193, 35695338233523972669330604417, 576694829762330794568961139476826913, 847676809695323228372386223737948820266344360100553839813537] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_598193, by decide⟩
  · exact ⟨p_35695338233523972669330604417, by decide⟩
  · exact ⟨p_576694829762330794568961139476826913, by decide⟩
  · exact ⟨p_847676809695323228372386223737948820266344360100553839813537, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_444 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^444+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1167921844796930836978129504180973017018182961) [17, 241, 92353, 126097, 532801, 854257, 85337232196804809313, 20988936657440586486151264256610222593863921] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_92353, by decide⟩
  · exact ⟨p_126097, by decide⟩
  · exact ⟨p_532801, by decide⟩
  · exact ⟨p_854257, by decide⟩
  · exact ⟨p_85337232196804809313, by decide⟩
  · exact ⟨p_20988936657440586486151264256610222593863921, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_452 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^452+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 9041, 30500013280577, 2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_30500013280577, by decide⟩
  · exact ⟨p_2480804957198250028708057046134715162580217174841698341177678467976358037638627697229748833079974029669969423384495713, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_460 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^460+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 61681, 291280009243618888211558641, 254697295909573204954870539927521, 38270370273627701558694122020168438884826027965104715922556374000428385841] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_61681, by decide⟩
  · exact ⟨p_291280009243618888211558641, by decide⟩
  · exact ⟨p_254697295909573204954870539927521, by decide⟩
  · exact ⟨p_38270370273627701558694122020168438884826027965104715922556374000428385841, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_468 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^468+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 66160413724915364725540228212461512514283877255084129) [17, 241, 433, 1873, 38737, 858001, 308761441, 6440452782193, 623293182848475361, 84159375948762099254554456081] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_38737, by decide⟩
  · exact ⟨p_858001, by decide⟩
  · exact ⟨p_308761441, by decide⟩
  · exact ⟨p_6440452782193, by decide⟩
  · exact ⟨p_623293182848475361, by decide⟩
  · exact ⟨p_84159375948762099254554456081, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_476 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^476+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 967651113494068011489137268940159136059745761) [17, 17, 354689, 15790321, 94994369, 1580019259393, 2879347902817, 115846651946400929, 2488196881582734135904733409191377] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_354689, by decide⟩
  · exact ⟨p_15790321, by decide⟩
  · exact ⟨p_94994369, by decide⟩
  · exact ⟨p_1580019259393, by decide⟩
  · exact ⟨p_2879347902817, by decide⟩
  · exact ⟨p_115846651946400929, by decide⟩
  · exact ⟨p_2488196881582734135904733409191377, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_484 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^484+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 353, 209089, 33186913, 1251287137, 2931542417, 38608979869428210686559330362638245355335498797441, 8469440919770574005769693908434732506225873994236085602665729] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_209089, by decide⟩
  · exact ⟨p_33186913, by decide⟩
  · exact ⟨p_1251287137, by decide⟩
  · exact ⟨p_2931542417, by decide⟩
  · exact ⟨p_38608979869428210686559330362638245355335498797441, by decide⟩
  · exact ⟨p_8469440919770574005769693908434732506225873994236085602665729, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_492 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^492+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 241, 13121, 62966161, 8562191377, 12243864122465612155106392056552353, 36034153124236158775665988887328808295354925107894665253667088041792025629199746059239041] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_13121, by decide⟩
  · exact ⟨p_62966161, by decide⟩
  · exact ⟨p_8562191377, by decide⟩
  · exact ⟨p_12243864122465612155106392056552353, by decide⟩
  · exact ⟨p_36034153124236158775665988887328808295354925107894665253667088041792025629199746059239041, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem b_500 (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^500+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  apply remove_factors (r := 1) [17, 401, 4001, 61681, 340801, 1074001, 2020001, 2787601, 22624001, 3173389601, 1481124532001, 8877945148742945001146041439025147034098690503591013177336356694416517527310181938001] (by decide +kernel) (by decide) (by decide +kernel) _ U hu
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨(by norm_num), by decide⟩
  · exact ⟨p_61681, by decide⟩
  · exact ⟨p_340801, by decide⟩
  · exact ⟨p_1074001, by decide⟩
  · exact ⟨p_2020001, by decide⟩
  · exact ⟨p_2787601, by decide⟩
  · exact ⟨p_22624001, by decide⟩
  · exact ⟨p_3173389601, by decide⟩
  · exact ⟨p_1481124532001, by decide⟩
  · exact ⟨p_8877945148742945001146041439025147034098690503591013177336356694416517527310181938001, by decide⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem bounded_binary (b : ℕ) (lo : 196 ≤ b) (hi : b ≤ 500) (res : b % 8 = 4) (U : Finset ℕ) (hu : ∀ q ∈ U, Nat.Prime q ∧ q % 816 = 577 ∧ q ∣ 2^b+1) : 2*(∏ q ∈ U, q) < 34^37 := by
  have cases : b = 196 ∨ b = 204 ∨ b = 212 ∨ b = 220 ∨ b = 228 ∨ b = 236 ∨ b = 244 ∨ b = 252 ∨ b = 260 ∨ b = 268 ∨ b = 276 ∨ b = 284 ∨ b = 292 ∨ b = 300 ∨ b = 308 ∨ b = 316 ∨ b = 324 ∨ b = 332 ∨ b = 340 ∨ b = 348 ∨ b = 356 ∨ b = 364 ∨ b = 372 ∨ b = 380 ∨ b = 388 ∨ b = 396 ∨ b = 404 ∨ b = 412 ∨ b = 420 ∨ b = 428 ∨ b = 436 ∨ b = 444 ∨ b = 452 ∨ b = 460 ∨ b = 468 ∨ b = 476 ∨ b = 484 ∨ b = 492 ∨ b = 500 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b_196 U hu
  · exact b_204 U hu
  · exact b_212 U hu
  · exact b_220 U hu
  · exact b_228 U hu
  · exact b_236 U hu
  · exact b_244 U hu
  · exact b_252 U hu
  · exact b_260 U hu
  · exact b_268 U hu
  · exact b_276 U hu
  · exact b_284 U hu
  · exact b_292 U hu
  · exact b_300 U hu
  · exact b_308 U hu
  · exact b_316 U hu
  · exact b_324 U hu
  · exact b_332 U hu
  · exact b_340 U hu
  · exact b_348 U hu
  · exact b_356 U hu
  · exact b_364 U hu
  · exact b_372 U hu
  · exact b_380 U hu
  · exact b_388 U hu
  · exact b_396 U hu
  · exact b_404 U hu
  · exact b_412 U hu
  · exact b_420 U hu
  · exact b_428 U hu
  · exact b_436 U hu
  · exact b_444 U hu
  · exact b_452 U hu
  · exact b_460 U hu
  · exact b_468 U hu
  · exact b_476 U hu
  · exact b_484 U hu
  · exact b_492 U hu
  · exact b_500 U hu

end BinarySieve

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
open Finset

private theorem partial_pool {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P : Finset ℕ) (sub : P ⊆ n.primeFactors)
    (one : ∀ q ∈ P, n.factorization q=1) :
    (∏ q ∈ P, (q+1)) ≤ 2 * ∏ q ∈ P, q := by
  classical
  let s := P
  let f (p : ℕ) := p^(n.factorization p)
  have pos : 0 < ∏ p ∈ n.primeFactors \ s, f p := prod_pos (fun p hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos _)
  have lhs : (∏ q ∈ s, (q+1)) = ∏ q ∈ s, (1+f q) := by
    apply prod_congr rfl
    intro q hq
    simp [f,one q hq,add_comm]
  have rhs : (∏ q ∈ s, q) = ∏ q ∈ s, f q := by
    apply prod_congr rfl
    intro q hq
    simp [f,one q hq]
  change (∏ q ∈ s, (q+1)) ≤ 2 * ∏ q ∈ s, q
  rw [lhs,rhs]
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ ≤ (∏ p ∈ n.primeFactors \ s, (1+f p)) * ∏ p ∈ s, (1+f p) := by
      gcongr with p hp
      omega
    _ = 2*n := (prod_sdiff sub).trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
    _ = _ := by
      conv_lhs => rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne']
      change 2 * (∏ p ∈ n.primeFactors, f p) = _
      rw [← prod_sdiff sub]
      ring

/- For any pool of simple prime factors in the progression 67 modulo 102,
the product of its roots absorbs at least a factor of 68 per vertex up to the
global unitary abundancy factor two. A root has no supplier inside the pool. -/
theorem donor_root_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (T : Finset ℕ) (sub : T ⊆ n.primeFactors)
    (one : ∀ p ∈ T, n.factorization p = 1) (res : ∀ p ∈ T, p % 102 = 67) :
    68^T.card ≤ 2 * ∏ q ∈ T.filter (fun q => ∀ r ∈ T, ¬q ∣ r+1), q := by
  classical
  let R := T.filter (fun q => ∀ r ∈ T, ¬q ∣ r+1)
  let C (r : ℕ) := T.filter (fun q => q ∣ r+1)
  let w (r : ℕ) := ∏ q ∈ C r, q
  have hp {q : ℕ} (hq : q ∈ T) := Nat.prime_of_mem_primeFactors (sub hq)
  have split (r : ℕ) (hr : r ∈ T) : ∃ k : ℕ, r+1 = (102*k+68)*w r := by
    apply Equipo2SpecialDescent.product_descent (res r hr) (C r)
    · exact fun q h => hp (Finset.mem_filter.mp h).1
    · intro q h
      have := res q (Finset.mem_filter.mp h).1
      omega
    · exact fun q h => (Finset.mem_filter.mp h).2
  have wd : (∏ q ∈ T \ R, q) ∣ ∏ r ∈ T, w r := by
    apply Finset.prod_primes_dvd
    · exact fun q h => (hp (Finset.mem_sdiff.mp h).1).prime
    intro q h
    obtain ⟨hq,hR⟩ := Finset.mem_sdiff.mp h
    have nn : ¬ ∀ r ∈ T, ¬q ∣ r+1 := fun H => hR (Finset.mem_filter.mpr ⟨hq,H⟩)
    push Not at nn
    obtain ⟨r,hr,hd⟩ := nn
    have hC : q ∈ C r := Finset.mem_filter.mpr ⟨hq,hd⟩
    exact (Finset.dvd_prod_of_mem (fun k : ℕ => k) hC).trans (Finset.dvd_prod_of_mem w hr)
  have wp : 0 < ∏ r ∈ T, w r := Finset.prod_pos (fun r _ =>
    Finset.prod_pos (fun q h => (hp (Finset.mem_filter.mp h).1).pos))
  have low : 68^T.card * (∏ r ∈ T, w r) ≤ ∏ r ∈ T, (r+1) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro r hr
    obtain ⟨k,hk⟩ := split r hr
    rw [hk]
    exact Nat.mul_le_mul_right _ (by omega)
  have rs : R ⊆ T := Finset.filter_subset _ _
  have high := partial_pool hn T sub one
  rw [← Finset.prod_sdiff rs (f := fun q => q)] at high
  change 68^T.card ≤ 2 * ∏ q ∈ R, q
  apply Nat.le_of_mul_le_mul_right _ wp
  calc
    _ ≤ _ := low.trans high
    _ = (2 * ∏ q ∈ R, q) * (∏ q ∈ T \ R, q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_of_dvd wp wd)
private theorem primitive_order_dvd
    {x p j q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime)
    (hnew : q ∣ (x ^ (p ^ (j + 1)) + 1)) (hold : ¬ q ∣ (x ^ (p ^ j) + 1)) :
    p ^ (j + 1) ∣ q - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hpodd := hp.odd_of_ne_two hp2
  have hf := (ZMod.natCast_eq_zero_iff _ _).mpr hnew
  have hb : ¬ (((x ^ (p ^ j) + 1) : ℕ) : ZMod q) = 0 := fun h =>
    hold ((ZMod.natCast_eq_zero_iff _ _).mp h)
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hf hb
  have hF : (-(x : ZMod q)) ^ p ^ (j + 1) = 1 := by
    rw [(hpodd.pow).neg_pow]
    exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left hf)
  have hB : ¬ (-(x : ZMod q)) ^ p ^ j = 1 := by
    rw [(hpodd.pow).neg_pow]
    intro he
    exact hb (by rw [neg_eq_iff_eq_neg.mp he, neg_add_cancel])
  have hnz : -(x : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (pow_ne_zero _ hp.ne_zero)] at hF
    exact zero_ne_one hF
  have ho : orderOf (-(x : ZMod q)) = p ^ (j + 1) := orderOf_eq_prime_pow hB hF
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hnz

/-- A prime outside the residue class 1 modulo 17 which occurs at a higher
stage already occurs at the base. -/
theorem at_base {x q : ℕ} (hq : q.Prime) (hz : ¬17 ∣ q-1) :
    ∀ k : ℕ, q ∣ x^(17^k)+1 → q ∣ x+1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    apply ih
    by_contra hno
    have d := primitive_order_dvd (by decide : Nat.Prime 17) (by decide) hq h hno
    exact hz ((dvd_pow_self _ (by omega : k+1≠0)).trans d)


private theorem strip_source {x q e : ℕ} (hq : q.Prime) (hz : ¬17 ∣ q-1)
    (h : q ∣ x^e+1) : q ∣ x^(e / 17^(e.factorization 17))+1 := by
  apply at_base hq hz (e.factorization 17)
  rw [←pow_mul,Nat.div_mul_cancel (Nat.ordProj_dvd e 17)]
  exact h

private theorem residue_core (a : ℕ) :
    (a/17^(a.factorization 17))%8=a%8 := by
  have ev := Nat.div_mul_cancel (Nat.ordProj_dvd a 17)
  change a/17^(a.factorization 17) * 17^(a.factorization 17) = a at ev
  have cong := congrArg (fun x=>x%8) ev
  rw [Nat.mul_mod,Nat.pow_mod] at cong
  norm_num at cong
  exact cong

/-- Bound the normalized exponent for an exclusively binary boundary. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)).card) →
    let a := padicValNat 2 n
    let b := a / 17^(a.factorization 17)
    let T := n.primeFactors.filter (fun q => n.factorization q=1 ∧ q%102=67)
    let U := T.filter (fun q => ∀ r∈T, ¬q∣r+1)
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    28 ≤ (P.filter (fun r => ∀ c∈P, ¬c∣r+1)).card →
    68^T.card ≤ 2*∏ q∈U,q →
    508 ≤ b → (∀ q∈U, q%816=577 ∧ q∣2^b+1) → (∏ q∈U,q)∣2^b+1 → b≤A

/-- Bound the normalized exponent when a boundary target has an exterior odd source. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)).card) →
    let a := padicValNat 2 n
    let b := a / 17^(a.factorization 17)
    let T := n.primeFactors.filter (fun q => n.factorization q=1 ∧ q%102=67)
    let U := T.filter (fun q => ∀ r∈T, ¬q∣r+1)
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    28 ≤ (P.filter (fun r => ∀ c∈P, ¬c∣r+1)).card →
    68^T.card ≤ 2*∏ q∈U,q →
    (∃ q∈U, ¬q∣2^a+1 ∧ ∃ r∈n.primeFactors, r≠2 ∧ r∉T ∧
      q ∣ r^(n.factorization r / 17^((n.factorization r).factorization 17))+1) → b≤A

/-- Bound the 17-adic depth on each bounded range of normalized exponents. -/
def H3 : Prop :=
  ∀ B : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (37 ≤ (n.primeFactors.filter (fun q => n.factorization q = 1 ∧ q % 102 = 67)).card) →
    let a := padicValNat 2 n
    let b := a / 17^(a.factorization 17)
    let T := n.primeFactors.filter (fun q => n.factorization q=1 ∧ q%102=67)
    let U := T.filter (fun q => ∀ r∈T, ¬q∣r+1)
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    28 ≤ (P.filter (fun r => ∀ c∈P, ¬c∣r+1)).card →
    68^T.card ≤ 2*∏ q∈U,q →
    b ≤ B → a.factorization 17 ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3
  obtain ⟨A,ha⟩ := h1
  obtain ⟨D,hd⟩ := h2
  obtain ⟨J,hj⟩ := h3 (max A D)
  refine ⟨max A D * 17^J,?_⟩
  intro n hn S support two bad absent even high simple parity seed odd cover mod8 mem17 da sq count stages nondiv e17 p5 p29 many
  let a := padicValNat 2 n
  let b := a / 17^(a.factorization 17)
  let T := n.primeFactors.filter (fun q => n.factorization q=1 ∧ q%102=67)
  let U := T.filter (fun q => ∀ r∈T, ¬q∣r+1)
  have mem (q : ℕ) (h : q∈T) := (Finset.mem_filter.mp h)
  have leaf := ThreeFreeLeaves.twenty_eight hn absent (by
    rw [Nat.factorization_def n Nat.prime_two]; omega)
  have mass := donor_root_mass hn T (filter_subset _ _) (fun q h=>(mem q h).2.1)
    (fun q h=>(mem q h).2.2)
  have class8 : b%8=4 := (residue_core a).trans mod8
  have ub : b ≤ max A D := by
    by_cases bin : ∀ q∈U, q∣2^a+1
    · have src (q : ℕ) (h : q∈U) : q%816=577 ∧ q∣2^b+1 := by
        obtain ⟨qn,_,cls⟩ := mem q (mem_filter.mp h).1
        have pr := Nat.prime_of_mem_primeFactors qn
        exact ⟨SourceResidues.binary_crt pr cls mod8 (bin q h),strip_source pr (by omega) (bin q h)⟩
      have dv : (∏q∈U,q)∣2^b+1 := prod_primes_dvd _ (fun q h =>
        (Nat.prime_of_mem_primeFactors (mem q (mem_filter.mp h).1).1).prime) (fun q h=>(src q h).2)
      have m : 68^37 ≤ 2*∏ q∈U,q :=
        (Nat.pow_le_pow_right (by decide : 0<68) many).trans mass
      have minb : 196≤b := by
        by_contra! small
        have bnd : (2:ℕ)^b ≤ 2^195 := Nat.pow_le_pow_right (by decide) (by omega)
        have v := Nat.le_of_dvd (by positivity) dv
        norm_num1 at m bnd
        omega
      have wide : 508 ≤ b := by
        by_contra! no
        have checked := BinarySieve.bounded_binary b minb (by omega) class8 U (by
          intro q h; exact ⟨Nat.prime_of_mem_primeFactors (mem q (mem_filter.mp h).1).1,src q h⟩)
        norm_num1 at checked m
        omega
      exact (ha n hn S support two bad absent even high simple parity seed odd cover mod8 mem17 da sq count stages nondiv e17 p5 p29 many leaf mass wide src dv).trans (le_max_left A D)
    · push Not at bin
      obtain ⟨q,qu,no⟩ := bin
      obtain ⟨qn,_,cls⟩ := mem q (mem_filter.mp qu).1
      have pq := Nat.prime_of_mem_primeFactors qn
      have dvd := (Nat.dvd_of_mem_primeFactors qn).trans (dvd_mul_left n 2)
      rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at dvd
      obtain ⟨r,hr,dr⟩ := (pq.prime.dvd_finsetProd_iff _).mp dvd
      have ne : r≠2 := by rintro rfl; rw [Nat.factorization_def n Nat.prime_two,add_comm] at dr; exact no dr
      have nt : r∉T := by
        intro rt
        rw [(mem r rt).2.1,pow_one,add_comm] at dr
        exact (mem_filter.mp qu).2 r rt dr
      have compressed := strip_source pq (by omega : ¬17∣q-1) (show q∣r^(n.factorization r)+1 by simpa only [add_comm] using dr)
      exact (hd n hn S support two bad absent even high simple parity seed odd cover mod8 mem17 da sq count stages nondiv e17 p5 p29 many leaf mass ⟨q,qu,no,r,hr,ne,nt,compressed⟩).trans (le_max_right A D)
  have depth := hj n hn S support two bad absent even high simple parity seed odd cover mod8 mem17 da sq count stages nondiv e17 p5 p29 many leaf mass ub
  have recover := Nat.div_mul_cancel (Nat.ordProj_dvd a 17)
  change b*17^(a.factorization 17)=a at recover
  change a ≤ max A D*17^J
  calc
    a=b*17^(a.factorization 17) := recover.symm
    _ ≤ _ := Nat.mul_le_mul ub (Nat.pow_le_pow_right (by decide) depth)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
