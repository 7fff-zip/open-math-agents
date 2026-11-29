import OMAStatements.S_oeis_a393710

/-!
# Ordered representations by a square and a product

Count each representation by its first two coordinates and a modular square root.
Small moduli give the finite-fiber reduction, with squares handled directly.
For the sharp last occurrences, the finite window through 20000 is checked in
the kernel; larger squares, multiples of four and two-root moduli are automatic.
The combinatorial extraction from Pollack's Proposition 3.1 that supplies H1
is given separately. Original conjectures: Clark Kimberling, A393710 (2026).
-/

namespace Kimberling
open OMA.S_oeis_a393710

private def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 n.sqrt).filter fun p =>
    p.1 < p.2 ∧ p.1^2+p.2^2 < n ∧ p.1^2 ≡ n [MOD p.2]

theorem mem_pairs {n x y : ℕ} : (x,y)∈pairs n ↔
    0<x ∧ x<y ∧ x^2+y^2<n ∧ x^2 ≡ n [MOD y] := by
  simp only [pairs,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨hx,_⟩,_⟩,h⟩
    exact ⟨hx,h⟩
  · rintro ⟨hx,hxy,he,hm⟩
    refine ⟨⟨⟨hx,Nat.le_sqrt.mpr (by nlinarith)⟩,⟨by omega,Nat.le_sqrt.mpr (by nlinarith)⟩⟩,hxy,he,hm⟩

theorem a_eq_pairs (n : ℕ) : a n=(pairs n).card := by
  unfold a
  apply Finset.card_bij (fun p _ => (p.1,p.2.1))
  · rintro ⟨x,y,z⟩ h
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h
    obtain ⟨⟨⟨hx,_⟩,⟨hy,_⟩,_⟩,hxy,hyz,eq⟩ := h
    apply mem_pairs.mpr
    refine ⟨hx,hxy,by nlinarith [Nat.mul_lt_mul_of_pos_left hyz hy],?_⟩
    rw [←eq];simp [Nat.ModEq,Nat.add_mod]
  · rintro ⟨x,y,z⟩ h ⟨u,v,w⟩ hh e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at h hh
    have hy : y>0 := h.1.2.1.1
    have hmul : y*z=y*w := by omega
    have hz := Nat.eq_of_mul_eq_mul_left hy hmul
    congr
  · rintro ⟨x,y⟩ h
    obtain ⟨hx,hxy,hi,hm⟩ := mem_pairs.mp h
    let z := (n-x^2)/y
    have hy : 0<y := by omega
    have eq : y*z=n-x^2 := Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' (by omega : x^2≤n)).mp hm)
    have yz : y<z := by
      by_contra! hz
      have hmul := Nat.mul_le_mul_left y hz
      rw [eq,←sq] at hmul;omega
    have hz : z≤n := by dsimp [z];exact (Nat.div_le_self _ _).trans (Nat.sub_le ..)
    refine ⟨(x,y,z),?_,rfl⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
    exact ⟨⟨⟨hx,by omega⟩,⟨hy,by omega⟩,⟨by omega,hz⟩⟩,hxy,yz,by omega⟩

private def smallModuli (n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n.sqrt).filter fun y => 2*y^2≤n ∧ ∃ x∈Finset.Ico 1 y, x^2 ≡ n [MOD y]

theorem small_le (n : ℕ) : (smallModuli n).card ≤ a n := by
  classical
  rw [a_eq_pairs]
  apply Finset.card_le_card_of_surjOn Prod.snd
  intro y hy
  obtain ⟨_,hy,⟨x,hx,hm⟩⟩ := Finset.mem_filter.mp hy
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hx
  refine ⟨(x,y),mem_pairs.mpr ⟨h1,h2,?_,hm⟩,rfl⟩
  nlinarith [Nat.mul_self_lt_mul_self h2]

-- Adding the square root modulo y gives a distinct triple throughout this interval.
theorem squares_lower (t : ℕ) : t/2-t/3-1 ≤ a (t^2) := by
  let s := Finset.Ioo (t/3) ((t+1)/2)
  have sub : s ⊆ smallModuli (t^2) := by
    intro y hy
    obtain ⟨l,u⟩ := Finset.mem_Ioo.mp hy
    have hu : 2*y<t := by omega
    have hl : t<3*y := by omega
    have hy2 : 2≤y := by omega
    have hroot : t-2*y<y := by omega
    have es : (t-2*y) + 2*y=t := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hy2,Nat.le_sqrt.mpr (by nlinarith [Nat.mul_self_lt_mul_self hu])⟩,?_,t-2*y,Finset.mem_Ico.mpr ⟨by omega,hroot⟩,?_⟩
    · nlinarith [Nat.mul_self_lt_mul_self hu]
    · have me : (t-2*y) ≡ t [MOD y] := by
        rw [←es] at ⊢;simp [Nat.ModEq,Nat.add_mod]
      exact me.pow 2
  have hc := (Finset.card_le_card sub).trans (small_le (t^2))
  dsimp [s] at hc
  rw [Nat.card_Ioo] at hc
  omega

end Kimberling

namespace Kimberling
open OMA.S_oeis_a393710
private def Hit (n : ℕ) : Prop := ∃ x y : ℕ, 0<x ∧ 2*x<y ∧ 2*y^2≤n ∧ x^2 ≡ n [MOD y]

theorem two_of_hit {n : ℕ} (h : Hit n) : 2≤a n := by
  obtain ⟨x,y,hx,hxy,hy,hm⟩ := h
  have e : y-x+x=y := by omega
  have hr : (y-x)^2 ≡ x^2 [MOD y] := by
    have ar : (y-x)^2+2*x*y=x^2+y*y := by nlinarith
    have mc := congrArg (fun t => t%y) ar
    simpa [Nat.ModEq,Nat.add_mod] using mc
  rw [a_eq_pairs]
  apply Finset.one_lt_card.mpr
  refine ⟨(x,y),?_,(y-x,y),?_,?_⟩
  · apply mem_pairs.mpr
    refine ⟨hx,by omega,?_,hm⟩
    nlinarith [Nat.mul_self_lt_mul_self (by omega : x<y)]
  · apply mem_pairs.mpr
    refine ⟨by omega,by omega,?_,hr.trans hm⟩
    nlinarith [Nat.mul_self_lt_mul_self (by omega : y-x<y)]
  · intro he
    have hfst := congrArg Prod.fst he
    dsimp at hfst;omega

theorem value_1482 : a 1482=1 := by rw [a_eq_pairs];decide +kernel
theorem value_1722 : a 1722=0 := by rw [a_eq_pairs];decide +kernel
end Kimberling

namespace Kimberling
open OMA.S_oeis_a393710
private def witnesses : List (ℕ×ℕ) := [(1,3),(1,4),(2,5),(1,5),(1,7),(2,7),(3,7),(2,8),(3,9),(4,11),(3,11),(2,11),(5,11),(1,11),(6,13),(4,13),(5,13),(3,13),(2,13),(1,13),(4,16),(5,17),(7,17),(3,17),(8,17),(4,17),(6,17),(1,17),(2,17),(9,19),(8,19),(3,19),(6,19),(2,19),(7,19),(5,19),(1,19),(4,19),(8,23),(5,25),(4,23),(11,23),(9,23),(5,23),(1,23),(2,23),(7,23),(10,23),(6,23),(1,29),(2,29),(3,23),(8,29),(13,29),(6,29),(3,29),(13,31),(7,31),(10,31),(11,29),(6,31),(5,31),(4,29),(9,29),(7,29),(2,31),(14,37),(4,31),(1,31),(9,37),(9,31),(10,29),(5,29),(14,29),(12,29),(15,37),(4,41)]
private def witnessCode (n : ℕ) : Bool := witnesses.any (fun p =>
    decide (0<p.1 ∧ 2*p.1<p.2 ∧ 2*p.2^2≤n ∧ p.1^2 % p.2=n % p.2))

private theorem code_hit {n : ℕ} (h : witnessCode n=true) : Hit n := by
  obtain ⟨⟨x,y⟩,_,hh⟩ := List.any_eq_true.mp h
  exact ⟨x,y,of_decide_eq_true hh⟩

private def gate (n : ℕ) : Bool := witnessCode n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888)
private def block (q : ℕ) : Prop := ∀ i : Fin 10, ∀ j : Fin 100, gate (1483+1000*q+100*i.val+j.val)
private theorem block_0 : block 0 := by unfold block; decide +kernel
private theorem block_1 : block 1 := by unfold block; decide +kernel
private theorem block_2 : block 2 := by unfold block; decide +kernel
private theorem block_3 : block 3 := by unfold block; decide +kernel
private theorem block_4 : block 4 := by unfold block; decide +kernel
private theorem block_5 : block 5 := by unfold block; decide +kernel
private theorem block_6 : block 6 := by unfold block; decide +kernel
private theorem block_7 : block 7 := by unfold block; decide +kernel
private theorem block_8 : block 8 := by unfold block; decide +kernel
private theorem block_9 : block 9 := by unfold block; decide +kernel
private theorem block_10 : block 10 := by unfold block; decide +kernel
private theorem block_11 : block 11 := by unfold block; decide +kernel
private theorem block_12 : block 12 := by unfold block; decide +kernel
private theorem block_13 : block 13 := by unfold block; decide +kernel
private theorem block_14 : block 14 := by unfold block; decide +kernel
private theorem block_15 : block 15 := by unfold block; decide +kernel
private theorem block_16 : block 16 := by unfold block; decide +kernel
private theorem block_17 : block 17 := by unfold block; decide +kernel
private theorem block_18 : block 18 := by unfold block; decide +kernel
private theorem checked (i : Fin 186) (j : Fin 100) :
    let n := 1483+100*i.val+j.val
    witnessCode n || decide (n=1592 ∨ n=1722 ∨ n=3720 ∨ n=6888) := by
  have cover (q : Fin 19) : block q.val := by
    fin_cases q
    · exact block_0
    · exact block_1
    · exact block_2
    · exact block_3
    · exact block_4
    · exact block_5
    · exact block_6
    · exact block_7
    · exact block_8
    · exact block_9
    · exact block_10
    · exact block_11
    · exact block_12
    · exact block_13
    · exact block_14
    · exact block_15
    · exact block_16
    · exact block_17
    · exact block_18
  have h := cover ⟨i.val/10,by omega⟩ ⟨i.val%10,Nat.mod_lt _ (by decide)⟩ j
  change gate _ at h ⊢
  convert h using 1
  congr 1
  dsimp
  omega

private theorem mult_eight {n : ℕ} (h : 80<n) (div : 8∣n) : 2≤a n := by
  obtain ⟨k,rfl⟩ := div
  rw [a_eq_pairs]
  apply Finset.one_lt_card.mpr
  refine ⟨(2,4),mem_pairs.mpr ⟨by decide,by decide,by omega,?_⟩,
    (4,8),mem_pairs.mpr ⟨by decide,by decide,by omega,?_⟩,by decide⟩
  · change 0=(8*k)%4;omega
  · change 0=(8*k)%8;omega

theorem four_multiple {n : ℕ} (hn : 128≤n) (h : 4∣n) : 2≤a n := by
  by_cases eight : 8∣n
  · exact mult_eight (by omega) eight
  · apply two_of_hit
    refine ⟨2,8,by decide,by decide,by omega,?_⟩
    change 4=n%8
    omega

theorem finite_window (n : ℕ) (lo : 1482<n) (hi : n≤20000) :
    2≤a n ∨ n=1722 := by
  have h := checked ⟨(n-1483)/100,by omega⟩ ⟨(n-1483)%100,Nat.mod_lt _ (by decide)⟩
  dsimp only at h
  have e : 1483+100*((n-1483)/100)+(n-1483)%100=n := by omega
  rw [e] at h
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h|h
  · exact Or.inl (two_of_hit (code_hit h))
  rcases h with rfl|h|rfl|rfl
  · exact Or.inl (mult_eight (by decide) (by decide))
  · exact Or.inr h
  · exact Or.inl (mult_eight (by decide) (by decide))
  · exact Or.inl (mult_eight (by decide) (by decide))
end Kimberling

namespace OMA.R_oeis_a393710_R1
open OMA.S_oeis_a393710 Kimberling

/-- On nonsquares, arbitrarily many small moduli have a nonzero square root of n. -/
def H1 : Prop := ∀ K : ℕ, ∃ C : ℕ, ∀ n>C, (∀ t : ℕ, t^2≠n) → K ≤ ((Finset.Icc 2 n.sqrt).filter (fun y => 2*y^2≤n ∧ ∃ x∈Finset.Ico 1 y, x^2 ≡ n [MOD y])).card

/-- The sharp thresholds need only the remaining large nonsquares. A short modular square
root produces the two witnesses automatically at any other input. -/
def H2 : Prop := ∀ n>20000, (∀ t : ℕ, t^2≠n) → ¬4∣n → (¬∃ x y : ℕ, 0<x ∧ 2*x<y ∧ 2*y^2≤n ∧ x^2 ≡ n [MOD y]) →
    2 ≤ ((Finset.Icc 1 n.sqrt ×ˢ Finset.Icc 1 n.sqrt).filter (fun p => p.1<p.2 ∧ p.1^2+p.2^2<n ∧ p.1^2 ≡ n [MOD p.2])).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393710.main := by
  intro ha hb
  have growth (K : ℕ) : ∃ C : ℕ, ∀ n>C, K≤a n := by
    obtain ⟨C,hC⟩ := ha K
    refine ⟨max C ((6*K+12)^2),?_⟩
    intro n hn
    have hm : C<n ∧ (6*K+12)^2<n := max_lt_iff.mp hn
    by_cases sq : ∃ t : ℕ,t^2=n
    · obtain ⟨t,rfl⟩ := sq
      have hbig : 6*K+12<t := by
        by_contra! h
        have hp := Nat.pow_le_pow_left h 2
        omega
      have bound := squares_lower t
      omega
    · exact (hC _ hm.1 (by simpa only [not_exists] using sq)).trans (small_le n)
  have sharp {n : ℕ} (hn : 1722<n) : 2≤a n := by
    by_cases hsmall : n≤20000
    · exact (finite_window n (by omega) hsmall).resolve_right (by omega)
    by_cases sq : ∃ t : ℕ,t^2=n
    · obtain ⟨t,rfl⟩ := sq
      have ht : 100<t := by
        by_contra! h
        have := Nat.pow_le_pow_left h 2
        omega
      have := squares_lower t
      omega
    by_cases four : 4∣n
    · exact four_multiple (by omega) four
    by_cases hit : Hit n
    · exact two_of_hit hit
    · rw [a_eq_pairs]
      exact hb n (by omega) (by simpa only [not_exists] using sq) four hit
  refine ⟨?_,⟨value_1722,fun n hn=>by have :=sharp hn;omega⟩,value_1482,?_⟩
  · intro k
    obtain ⟨C,hC⟩ := growth (k+1)
    apply (Set.finite_le_nat C).subset
    intro n hn
    change a n=k at hn
    change n≤C
    by_contra! hl
    have := hC _ hl
    omega
  · intro n hn
    by_cases hi : n≤1722
    · rcases finite_window n hn (by omega) with more|rfl
      · omega
      · rw [value_1722];decide
    · have := sharp (by omega : 1722<n)
      omega

end OMA.R_oeis_a393710_R1
