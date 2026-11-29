import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A reciprocal-sum bound forces a second supplier chain above 8191.
The graph and product-loss lemmas are from the merged 17-primary reduction
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R3.
The geometric rectangle estimate is adapted therefrom to the 2,257 lattice. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le kernel_balance_one facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (balance_q)

private theorem graph {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (unique : ∀ c ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, c ∣ p+1 → c ∣ r+1 → p=r) :
    ∃ g : ℕ → ℕ, (∀ p ∈ Q, g p ∈ Q → g p ∣ p+1 ∧ g p < p) ∧
      (∀ p ∈ Q, ∀ r ∈ Q, g p ∈ Q → g p=g r → p=r) ∧
      (∀ p ∈ Q, g p ∉ Q ↔ ∀ c ∈ Q, ¬ c ∣ p+1) := by
  classical
  let S := fun p : ℕ => Q.filter (fun c => c ∣ p+1)
  let g := fun p : ℕ => if h : (S p).Nonempty then (S p).min' h else 0
  have hzero : 0 ∉ Q := fun h => Nat.not_prime_zero (hQ _ h).1
  have lift (p : ℕ) (h : (S p).Nonempty) : g p ∈ Q ∧ g p ∣ p+1 := by
    have hm := (S p).min'_mem h
    rw [show g p = (S p).min' h by simp [g,h]]
    exact Finset.mem_filter.mp hm
  have good (p : ℕ) (hg : g p ∈ Q) : g p ∣ p+1 := by
    by_cases h : (S p).Nonempty
    · exact (lift p h).2
    · exact (hzero (by simpa [g,h] using hg)).elim
  refine ⟨g, ?_, ?_, ?_⟩
  · intro p hp hg
    have hd := good p hg
    have hstep := two_mul_le (hQ _ hg).1 (hQ _ hg).2 (hQ _ hp).1 (hQ _ hp).2 hd
    have hge := (hQ _ hg).1.two_le
    exact ⟨hd,by omega⟩
  · intro p hp r hr hg he
    exact unique (g p) hg p hp r hr (good p hg) (he ▸ good r (he ▸ hg))
  · intro p _
    constructor
    · intro hg c hc hd
      exact hg (lift p ⟨c,Finset.mem_filter.mpr ⟨hc,hd⟩⟩).1
    · intro hn hg
      exact hn _ hg (good _ hg)

private theorem path {Q : Finset ℕ} (g : ℕ → ℕ)
    (lo : ∀ p ∈ Q, 2 ≤ p)
    (step : ∀ q ∈ Q, g q ∈ Q → 2*g q ≤ q+1)
    (inj : ∀ q ∈ Q, ∀ r ∈ Q, g q ∈ Q → g q=g r → q=r) :
    ∑ p ∈ Q, 1/((p:ℚ)+1) ≤
      ∑ p ∈ Q.filter (fun p => g p ∉ Q), 2/((p:ℚ)-1) := by
  classical
  let E := Q.filter (fun q => g q ∈ Q)
  let v := fun p : ℕ => 1/((p:ℚ)-1)
  have cl (p : ℕ) (hp : p∈E) : g p ∈ Q := (Finset.mem_filter.mp hp).2
  have hpos (p : ℕ) (hp : p ∈ Q) : 0 < (p:ℚ)-1 := by
    have h : (2:ℚ) ≤ p := by exact_mod_cast lo p hp
    linarith
  have h1 : ∑ p ∈ Q, 1/((p:ℚ)+1) ≤ ∑ p ∈ Q, v p := by
    apply Finset.sum_le_sum
    intro p hp
    exact one_div_le_one_div_of_le (hpos p hp) (by linarith)
  have h2 : ∑ q ∈ E, 2*(v q) ≤ ∑ q ∈ E, v (g q) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq' := (Finset.mem_filter.mp (show q∈Q.filter _ from hq)).1
    have hC := hpos _ (cl _ hq)
    have hQ := hpos q hq'
    have hs : (2:ℚ)*(g q) ≤ q+1 := by exact_mod_cast step q hq' (cl _ hq)
    dsimp [v]
    field_simp
    nlinarith
  have h3 : ∑ q ∈ E, v (g q) ≤ ∑ p ∈ Q,v p := by
    rw [← Finset.sum_image (f:=v) (g:=g)]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.image_subset_iff.mpr cl
      · intro p hp _
        exact (one_div_pos.mpr (hpos p hp)).le
    · intro p hp r hr w
      exact inj p (Finset.mem_filter.mp hp).1 r (Finset.mem_filter.mp hr).1 (cl _ hp) w
  have h4 := Finset.sum_filter_add_sum_filter_not Q (fun p => g p ∈ Q) v
  have h5 := h2.trans h3
  change (∑ q ∈ E,v q) + _ = _ at h4
  rw [← Finset.mul_sum] at h5
  calc ∑ p ∈ Q, 1/((p:ℚ)+1) ≤ ∑ p ∈ Q,v p := h1
    _ ≤ 2* ∑ p ∈ Q.filter (fun p => g p ∉ Q), v p := by linarith
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; dsimp [v]; ring

/-- The relative shortfall of a product is at most the sum of the individual
shortfalls. This is used on the reciprocal of the abundancy identity. -/
private theorem product_loss (P : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ p ∈ P, 0 ≤ f p ∧ f p ≤ 1) :
    1 - (∏ p ∈ P,(1-f p)) ≤ ∑ p ∈ P,f p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert x P hx ih =>
    have h := hf x (Finset.mem_insert_self x P)
    have hh (p) (hp : p∈P) := hf p (Finset.mem_insert_of_mem hp)
    have hp : ∏ p ∈ P,(1-f p) ≤ 1 := Finset.prod_le_one (fun p h => by linarith [(hh p h).2]) (fun p h => by linarith [(hh p h).1])
    have prior := ih hh
    rw [Finset.prod_insert hx,Finset.sum_insert hx]
    nlinarith [mul_nonneg h.1 (sub_nonneg.mpr hp)]

private theorem pure_terminal_bound (R : Finset ℕ) (i j : ℕ → ℕ)
    (hr : ∀ p ∈ R, 0 < i p ∧ 1000000 < p ∧ p+1 = 2^(i p)*257^(j p)) :
    (∑ p ∈ R, 2/((p:ℚ)-1)) ≤ 14/1000000 := by
  classical
  let weight (p : ℕ) : ℚ := 2/((p:ℚ)-1)
  let geom (x : ℕ × ℕ) : ℚ := (1/2:ℚ)^x.1 * (1/257:ℚ)^x.2
  let smallBox := range 28 ×ˢ range 5
  have geo_bound (r : ℚ) (h0 : 0 ≤ r) (h1 : r ≤ 1/2) (n : ℕ) :
      ∑ k ∈ range n, r^k ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp only [pow_succ', ← mul_sum, pow_zero]
      nlinarith [mul_le_mul_of_nonneg_left ih h0]

  have rect_bound (S : Finset (ℕ × ℕ)) : ∑ x ∈ S, geom x ≤ 4 := by
    let I := range (S.sup Prod.fst + 1)
    let J := range (S.sup Prod.snd + 1)
    have ss : S ⊆ I ×ˢ J := fun x hx => mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.fst) hx)),
        mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Prod.snd) hx))⟩
    calc
      _ ≤ ∑ x ∈ I ×ˢ J, geom x := sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => by dsimp only [geom]; positivity)
      _ = (∑ i ∈ I, (1/2:ℚ)^i) * (∑ j ∈ J, (1/257:ℚ)^j) := by
        simp only [geom, sum_product, ← mul_sum, ← sum_mul]
      _ ≤ 2 * 2 := mul_le_mul (geo_bound _ (by norm_num) (by norm_num) _) (geo_bound _ (by norm_num) (by norm_num) _) (sum_nonneg fun _ _ => by positivity) (by norm_num)
      _ = 4 := by norm_num

  have shifted_bound (S : Finset (ℕ × ℕ)) (a b : ℕ)
      (hs : ∀ x ∈ S, a ≤ x.1 ∧ b ≤ x.2) : ∑ x ∈ S, geom x ≤ geom (a,b)*4 := by
    let shift := fun x : ℕ×ℕ => (x.1-a,x.2-b)
    have hi : ∀ x∈S, ∀ y∈S, shift x=shift y → x=y := by
      intro x hx y hy h
      have := hs x hx; have := hs y hy
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      apply Prod.ext <;> dsimp [shift] at h1 h2 <;> omega
    calc
      _ = ∑ x∈S, geom (a,b)*geom (shift x) := sum_congr rfl (fun x hx => by
        obtain ⟨ha,hb⟩ := hs x hx
        simp only [geom,shift]
        nth_rw 1 [show x.1 = a+(x.1-a) by omega]
        nth_rw 1 [show x.2 = b+(x.2-b) by omega]
        rw [pow_add,pow_add]; ring)
      _ = geom (a,b) * ∑ x ∈ S.image shift, geom x := by rw [sum_image hi, mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rect_bound _) (by dsimp only [geom]; positivity)

  let val (x : ℕ×ℕ) : ℕ := 2^x.1*257^x.2-1

  have coarse (x : ℕ×ℕ) (h : 3 ≤ val x) : weight (val x) ≤ 4 * geom x := by
    have hp : 0 < 2^x.1*257^x.2 := by positivity
    have hn : val x + 1 = 2^x.1*257^x.2 := by dsimp only [val];omega
    have heq : (val x:ℚ)+1 = (2:ℚ)^x.1*257^x.2 := by exact_mod_cast hn
    have hl : (3:ℚ) ≤ val x := by exact_mod_cast h
    dsimp only [weight, geom]
    rw [one_div_pow, one_div_pow, one_div_mul_one_div, ← heq, mul_one_div]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith


  let entry (x : ℕ × ℕ) : ℚ := if 0 < x.1 ∧ 1000000 < val x then weight (val x) else 0
  have closed : (∑ x ∈ smallBox, entry x) ≤ 13/1000000 := by decide +kernel
  have grid_bound (X : Finset (ℕ × ℕ))
      (hx : ∀ x ∈ X, 0 < x.1 ∧ 1000000 < val x) :
      (∑ x ∈ X, weight (val x)) ≤ 14/1000000 := by
    let A := X.filter (fun x => 28 ≤ x.1)
    let U := X.filter (fun x => ¬ 28 ≤ x.1)
    let B := U.filter (fun x => 5 ≤ x.2)
    let E := U.filter (fun x => ¬ 5 ≤ x.2)
    have split1 := sum_filter_add_sum_filter_not X (fun x => 28 ≤ x.1) (fun x => weight (val x))
    have split2 := sum_filter_add_sum_filter_not U (fun x => 5 ≤ x.2) (fun x => weight (val x))
    have cost (V : Finset (ℕ×ℕ)) (hv : V ⊆ X) (a b : ℕ) (hs : ∀ x∈V, a≤x.1 ∧ b≤x.2) :
        (∑ x∈V, weight (val x)) ≤ 4*(geom (a,b)*4) := calc
      _ ≤ ∑ x∈V, 4*geom x := sum_le_sum fun x h => coarse x (by have := (hx x (hv h)).2; omega)
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (shifted_bound V a b hs) (by norm_num)
    have hA := cost A (filter_subset ..) 28 0 (fun x h => ⟨(mem_filter.mp h).2,Nat.zero_le _⟩)
    have hB := cost B ((filter_subset ..).trans (filter_subset ..)) 0 5 (fun x h => ⟨Nat.zero_le _,(mem_filter.mp h).2⟩)
    have esub : E ⊆ smallBox := by
      intro x he
      obtain ⟨hu,hf⟩ := mem_filter.mp he
      obtain ⟨_,hg⟩ := mem_filter.mp hu
      exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
    have sm : (∑ x∈E, weight (val x)) ≤ 13/1000000 := calc
      _ = ∑ x∈E, entry x := sum_congr rfl (fun x he => by
        obtain ⟨hu,_⟩ := mem_filter.mp he
        obtain ⟨hin,_⟩ := mem_filter.mp hu
        simp only [entry,if_pos (hx x hin)])
      _ ≤ ∑ x∈smallBox, entry x := sum_le_sum_of_subset_of_nonneg esub (fun x _ _ => by
        dsimp only [entry]; split_ifs with h
        · have hpos : (1:ℚ)<val x := by exact_mod_cast (show 1<val x by omega)
          exact div_nonneg (by norm_num) (sub_nonneg.mpr hpos.le)
        · exact le_rfl)
      _ ≤ _ := closed
    change (∑ x∈A,weight (val x)) + (∑ x∈U,weight (val x)) = _ at split1
    change (∑ x∈B,weight (val x)) + (∑ x∈E,weight (val x)) = _ at split2
    norm_num [geom] at hA hB
    linarith only [split1,split2,hA,hB,sm]
  let f := fun p => (i p,j p)
  have val_f : ∀ p∈R, val (f p)=p := fun p h => by
    simp only [val,f,← (hr p h).2.2,Nat.add_sub_cancel]
  have inj : Set.InjOn f (R : Set ℕ) := fun p hp q hq eq =>
    (val_f p hp).symm.trans ((congrArg val eq).trans (val_f q hq))
  have total := grid_bound (R.image f) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨(hr p hp).1,(by rw [val_f p hp]; exact (hr p hp).2.1)⟩)
  rw [sum_image inj] at total
  exact (sum_congr rfl (fun p h => congrArg weight (val_f p h).symm)).le.trans total

private theorem large_loss (P S : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : 257 ∉ P) (hS : S ⊆ P) (hs : S.card ≤ 16)
    (lo : ∀ p ∈ P \ S, 1000000 < p)
    (child : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (unique : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q) :
    1-46/1000000 ≤ ∏ p ∈ P \ S, (1-1/((p:ℚ)+1)) := by
  classical
  let Q := P \ S
  have subQ : Q ⊆ P := fun p h => (mem_sdiff.mp h).1
  obtain ⟨g,edge,inj,terminal⟩ := graph (fun p h => hp p (subQ h))
    (fun c hc p h q h' => unique c (subQ hc) p (subQ h) q (subQ h'))
  let R := Q.filter (fun p => g p ∉ Q)
  let C := R.filter (fun p => ∃ s ∈ S, s ∣ p+1)
  let Z := R.filter (fun p => ¬ ∃ s ∈ S, s ∣ p+1)
  have sR : R ⊆ Q := filter_subset ..
  have sC : C ⊆ R := filter_subset ..
  have sZ : Z ⊆ R := filter_subset ..
  let dest (p : ℕ) := if h : ∃ s ∈ S, s ∣ p+1 then h.choose else 0
  have ds (p : ℕ) (h : p ∈ C) : dest p ∈ S ∧ dest p ∣ p+1 := by
    have w := (mem_filter.mp h).2
    simpa only [dest,dif_pos w] using w.choose_spec
  have cardC : C.card ≤ 16 := le_trans (Finset.card_le_card_of_injOn dest
    (fun p h => (ds p h).1) (by
      intro p h q h' he
      exact unique (dest p) (hS (ds p h).1) p (subQ (sR (sC h))) q (subQ (sR (sC h')))
        (ds p h).2 (he.symm ▸ (ds q h').2))) hs
  have costC : (∑ p ∈ C, 2/((p:ℚ)-1)) ≤ 32/1000000 := calc
    _ ≤ ∑ _p ∈ C, (2/1000000:ℚ) := sum_le_sum fun p h => by
      have nat : 1000001 ≤ p := lo p (sR (sC h))
      have rat : (1000001:ℚ) ≤ p := by exact_mod_cast nat
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    _ = (C.card:ℚ)*(2/1000000) := by simp
    _ ≤ _ := by have hq : (C.card:ℚ) ≤ 16 := by exact_mod_cast cardC
                linarith
  let a (p : ℕ) := (p+1).factorization 2
  let b (p : ℕ) := (p+1).factorization 257
  have shape (p : ℕ) (h : p ∈ Z) : 0<a p ∧ 1000000<p ∧ p+1=2^(a p)*257^(b p) := by
    have hR := sZ h
    have hQ := sR hR
    have hP := subQ hQ
    have noQ := (terminal p hQ).mp (mem_filter.mp hR).2
    have noS := (mem_filter.mp h).2
    have cov : (p+1).primeFactors ⊆ ({2,257}:Finset ℕ) := by
      intro q hh
      obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hh
      by_cases h2 : q=2
      · simp [h2]
      by_cases h257 : q=257
      · simp [h257]
      have qp' := child q qp h2 h257 p hP qd
      by_cases hsq : q ∈ S
      · exact (noS ⟨q,hsq,qd⟩).elim
      · exact (noQ q (mem_sdiff.mpr ⟨qp',hsq⟩) qd).elim
    obtain ⟨u,hu⟩ := (hp p hP).1.odd_of_ne_two (hp p hP).2
    have ed : 2 ∣ p+1 := ⟨u+1,by omega⟩
    refine ⟨Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero _) ed,lo p hQ,?_⟩
    calc
      p+1 = ∏ q ∈ (p+1).primeFactors, q^(p+1).factorization q :=
        Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
      _ = ∏ q ∈ ({2,257}:Finset ℕ), q^(p+1).factorization q := by
        apply Finset.prod_subset cov
        intro q _ hq
        have zero : (p+1).factorization q=0 := Finsupp.notMem_support_iff.mp (by simpa using hq)
        simp [zero]
      _ = _ := by simp [a,b,Finset.prod_insert]
  have costZ := pure_terminal_bound Z a b shape
  have split := sum_filter_add_sum_filter_not R (fun p => ∃ s ∈ S, s ∣ p+1) (fun p => 2/((p:ℚ)-1))
  change (∑ p ∈ C, _) + (∑ p ∈ Z, _) = _ at split
  have edges := path g (fun p h => (hp p (subQ h)).1.two_le)
    (fun p h hg => two_mul_le (hp _ (subQ hg)).1 (hp _ (subQ hg)).2
      (hp p (subQ h)).1 (hp p (subQ h)).2 (edge p h hg).1) inj
  change (∑ p ∈ Q, 1/((p:ℚ)+1)) ≤ ∑ p ∈ R, 2/((p:ℚ)-1) at edges
  have rel := product_loss Q (fun p => 1/((p:ℚ)+1)) (fun p _ => by
    constructor
    · positivity
    · exact (div_le_one (by positivity)).mpr (by linarith [show (0:ℚ) ≤ p by positivity]))
  change 1-46/1000000 ≤ ∏ p ∈ Q, (1-1/((p:ℚ)+1))
  linarith only [rel,edges,split,costZ,costC]

private def table : List ℕ := [2, 3, 5, 7, 19, 31, 223, 257, 607, 3967, 4111, 7933, 8191, 8221, 16381, 16447, 19423, 32887, 37633, 63463, 63487, 126943, 131071, 155383, 253951, 262111, 263071, 263167, 507901, 524221, 524287, 528391, 602143]
private def envelope : Finset ℕ := {3,5,7,19,31,223,607,3967,16447,19423,126943,131071,155383,263167,524287,528391}

private theorem envelope_of_absence (P : Finset ℕ)
    (ordinary : ∀ q ∈ P, q ≤ 1000000 → q ∈ table)
    (h2 : 2 ∉ P) (hz : 257 ∉ P) (h4111 : 4111 ∉ P) (h8191 : 8191 ∉ P)
    (h3967 : 3967 ∈ P) (h126943 : 126943 ∈ P)
    (child : ∀ c : ℕ, c.Prime → c≠2 → c≠257 → ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (unique : ∀ c : ℕ, c.Prime → c≠2 → c≠257 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q) :
    P.filter (fun p => p≤1000000) ⊆ envelope := by
  have h7933 (hn : 7933 ∈ P) : False := by
    have bad := unique 3967 (by norm_num) (by decide) (by decide) 7933 hn 126943 h126943 (by decide) (by decide)
    omega
  have h8221 (hn : 8221 ∈ P) : False := h4111 (child 4111 (by norm_num) (by decide) (by decide) 8221 hn (by decide))
  have h16381 (hn : 16381 ∈ P) : False := h8191 (child 8191 (by norm_num) (by decide) (by decide) 16381 hn (by decide))
  have h32887 (hn : 32887 ∈ P) : False := h4111 (child 4111 (by norm_num) (by decide) (by decide) 32887 hn (by decide))
  have h37633 (hn : 37633 ∈ P) : False := by
    have bad := unique 31 (by norm_num) (by decide) (by decide) 37633 hn 3967 h3967 (by decide) (by decide)
    omega
  have h63463 (hn : 63463 ∈ P) : False := h7933 (child 7933 (by norm_num) (by decide) (by decide) 63463 hn (by decide))
  have h63487 (hn : 63487 ∈ P) : False := by
    have bad := unique 31 (by norm_num) (by decide) (by decide) 63487 hn 3967 h3967 (by decide) (by decide)
    omega
  have h253951 (hn : 253951 ∈ P) : False := by
    have bad := unique 31 (by norm_num) (by decide) (by decide) 253951 hn 3967 h3967 (by decide) (by decide)
    omega
  have h262111 (hn : 262111 ∈ P) : False := h8191 (child 8191 (by norm_num) (by decide) (by decide) 262111 hn (by decide))
  have h263071 (hn : 263071 ∈ P) : False := h8221 (child 8221 (by norm_num) (by decide) (by decide) 263071 hn (by decide))
  have h507901 (hn : 507901 ∈ P) : False := h253951 (child 253951 (by norm_num) (by decide) (by decide) 507901 hn (by decide))
  have h524221 (hn : 524221 ∈ P) : False := h262111 (child 262111 (by norm_num) (by decide) (by decide) 524221 hn (by decide))
  have h602143 (hn : 602143 ∈ P) : False := by
    have bad := unique 31 (by norm_num) (by decide) (by decide) 602143 hn 3967 h3967 (by decide) (by decide)
    omega
  intro p hm
  obtain ⟨pP,ps⟩ := mem_filter.mp hm
  have listed := ordinary p pP ps
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (h2 pP).elim
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact (hz pP).elim
  · decide
  · decide
  · exact (h4111 pP).elim
  · exact (h7933 pP).elim
  · exact (h8191 pP).elim
  · exact (h8221 pP).elim
  · exact (h16381 pP).elim
  · decide
  · decide
  · exact (h32887 pP).elim
  · exact (h37633 pP).elim
  · exact (h63463 pP).elim
  · exact (h63487 pP).elim
  · decide
  · decide
  · decide
  · exact (h253951 pP).elim
  · exact (h262111 pP).elim
  · exact (h263071 pP).elim
  · decide
  · exact (h507901 pP).elim
  · exact (h524221 pP).elim
  · decide
  · decide
  · exact (h602143 pP).elim

private theorem unit_factor_ge_one (p : ℕ) : (1 : ℚ) ≤ 1 + 1 / (p : ℚ) :=
  le_add_of_nonneg_right (by positivity)

private theorem unit_factor_nonneg (p : ℕ) : (0 : ℚ) ≤ 1 + 1 / (p : ℚ) :=
  zero_le_one.trans (unit_factor_ge_one p)

/-- The table, two single-use successor factors, and the large-prime tail force the Mersenne prime 8191. -/
theorem forced_8191 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257)
    (he : n.factorization 257 % 1024 = 0) (hm : 1336 ≤ padicValNat 2 n)
    (h3967 : 3967 ∣ n) (h126943 : 126943 ∣ n) (absent : ¬4111 ∣ n)
    (listed : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ 1000000 → q ∈ table) : 8191 ∣ n := by
  classical
  by_contra hn8191
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))
  let m := padicValNat 2 n
  let e := n.factorization 257
  have pz : Nat.Prime 257 := by norm_num
  obtain ⟨dz,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hu
  have memz := Nat.mem_primeFactors.mpr ⟨pz,dz,hn.2.ne'⟩
  obtain ⟨hp,E⟩ := kernel_balance_one hn memz (by decide) hsimp
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hp
  rw [Nat.factorization_def n Nat.prime_two] at E
  change (2^m+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(m+1)*257^e*∏ q ∈ P,q at E
  have core : ∀ c : ℕ, c.Prime → c ∣ 257^e → c ∈ ({257}:Finset ℕ) :=
    fun c pr hd => mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr pz).mp (pr.dvd_of_dvd_pow hd))
  obtain ⟨close,_,once,_⟩ := facts hp core E
  have child : ∀ c : ℕ, c.Prime → c≠2 → c≠257 → ∀ p ∈ P, c ∣ p+1 → c ∈ P :=
    fun c pr h2 hz => close c pr h2 (by simpa using hz)
  have uniq : ∀ c : ℕ, c.Prime → c≠2 → c≠257 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q :=
    fun c pr h2 hz => once c pr h2 (by simpa using hz)
  have into {q : ℕ} (pr : q.Prime) (h2 : q≠2) (hz : q≠257) (d : q∣n) : q∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pr,d,hn.2.ne'⟩⟩,
      fun h => hz (mem_singleton.mp h)⟩
  have out {q : ℕ} (h : q∈P) : q ∣ n := Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp h).1).2
  have nh257 : 257∉P := fun h => (mem_filter.mp h).2 (mem_singleton_self 257)
  let S := P.filter (fun p => p≤1000000)
  let Q := P \ S
  have sub : S ⊆ P := filter_subset ..
  have cover : S ⊆ envelope := envelope_of_absence P (fun p h => listed p (hp p h).1 (out h))
    (fun h => (hp 2 h).2 rfl) nh257 (fun h => absent (out h)) (fun h => hn8191 (out h))
    (into (by norm_num) (by decide) (by decide) h3967)
    (into (by norm_num) (by decide) (by decide) h126943) child uniq
  have normal : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q := fun c hc =>
    uniq c (hp c hc).1 (hp c hc).2 (fun eq => nh257 (eq ▸ hc))
  have big (p : ℕ) (h : p∈Q) : 1000000<p := by
    by_contra! low
    exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨(mem_sdiff.mp h).1,low⟩)
  have cardS : S.card ≤ 16 := (card_le_card cover).trans (by decide : envelope.card ≤ 16)
  have loss := large_loss P S hp nh257 sub cardS big child normal
  let u := fun p : ℕ => 1+1/(p:ℚ)
  let v := fun p : ℕ => 1-1/((p:ℚ)+1)
  change 1-46/1000000 ≤ ∏ p ∈ Q, v p at loss
  have cap : (∏ p ∈ S, u p) ≤ 199989/100000 := calc
    _ ≤ ∏ p ∈ envelope, u p := Finset.prod_le_prod_of_subset_of_one_le cover
      (fun p _ => unit_factor_nonneg p) (fun p _ _ => unit_factor_ge_one p)
    _ ≤ _ := by decide +kernel
  have eq := balance_q hp (by positivity : 0 < 257^e) E
  have seed : ((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ) = 1+1/(257:ℚ)^e := by
    push_cast
    field_simp <;> ring
  rw [seed, ← Finset.prod_sdiff (f:=u) sub] at eq
  let t := (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e)
  change t*((∏ p ∈ Q, u p)*(∏ p ∈ S, u p)) = 2 at eq
  have cancel : (∏ p ∈ Q, u p)*(∏ p ∈ Q, v p)=1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hh
    have hpos : (0:ℚ)<p := by exact_mod_cast (hp p (mem_sdiff.mp hh).1).1.pos
    have hpos' : (0:ℚ)<(p:ℚ)+1 := by linarith
    dsimp [u,v]
    field_simp <;> ring
  have scaled : 2*(∏ p ∈ Q, v p) = t*(∏ p ∈ S, u p) := calc
    _ = (t*((∏ p ∈ Q,u p)*(∏ p ∈ S,u p)))*(∏ p ∈ Q,v p) := by rw [eq]
    _ = t*(∏ p ∈ S,u p)*((∏ p ∈ Q,u p)*(∏ p ∈ Q,v p)) := by ring
    _ = _ := by rw [cancel,mul_one]
  have epos : 0<e := pz.factorization_pos_of_dvd hn.2.ne' dz
  have e4 : 4 ≤ e := by change e % 1024=0 at he; omega
  have m27 : 27 ≤ m := by dsimp [m]; omega
  have mcap : (100000000:ℚ) ≤ 2^m := (by norm_num : (100000000:ℚ)≤2^27).trans
    (pow_le_pow_right₀ (by norm_num) m27)
  have ecap : (100000000:ℚ) ≤ 257^e := (by norm_num : (100000000:ℚ)≤257^4).trans
    (pow_le_pow_right₀ (by norm_num) e4)
  have tcap : t ≤ (1+1/100000000:ℚ)^2 := by
    rw [pow_two]
    change (1+1/(2:ℚ)^m)*(1+1/(257:ℚ)^e) ≤ _
    refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
    · linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<100000000) mcap]
    · linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<100000000) ecap]
  have hi : t*(∏ p ∈ S,u p) ≤ (1+1/100000000:ℚ)^2*(199989/100000) :=
    mul_le_mul tcap cap (Finset.prod_nonneg (fun p _ => unit_factor_nonneg p)) (by norm_num)
  linarith only [loss,scaled,hi]

/-- A small supplier of 8191, with both possible values listed explicitly. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  126943 ∣ n → (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 126943∣r+1) →
  8191 ∣ n → (16381 ∣ n ∨ 262111 ∣ n) → padicValNat 2 n ≤ A

/-- If the two small suppliers are absent, both 8191 and 126943 require a supplier above one million. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=257) →
  n.factorization 257 % 1024=0 →
  (∀ k∈({11,12,13,14,15,16,17,18,20,21,24,28}:Finset ℕ), n.factorization 257%(2*2^k)≠2^k) →
  padicValNat 2 n % 16=8 → 1336≤padicValNat 2 n →
  5∣n → 19∣n → 7∣n → 31∣n → 223∣n → 607∣n → 3967∣n → (¬4111∣n) →
  (∀ q : ℕ, q.Prime → q∣n → q≤1000000 → q∈([2,3,5,7,19,31,223,257,607,
    3967,4111,7933,8191,8221,16381,16447,19423,32887,37633,63463,63487,126943,131071,
    155383,253951,262111,263071,263167,507901,524221,524287,528391,602143]:List ℕ)) →
  (∀ q : ℕ, q.Prime → q≠2 → q≠257 → (q∣2^(padicValNat 2 n)+1 ∨ q∣1+257^(n.factorization 257)) → 1000000<q) →
  (∀ s q : ℕ, 1<q → q≤1000000 → (¬2∣q) → (¬257∣q) → q∣2^(8*s)+1 → ¬s∣(padicValNat 2 n)/8) →
  (∀ s : ℕ, s.Prime → s<167 → ¬s∣(padicValNat 2 n)/8) →
  126943 ∣ n → (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 126943∣r+1) →
  8191 ∣ n → (¬16381 ∣ n) → (¬262111 ∣ n) →
  (∃ r : ℕ, r.Prime ∧ r∣n ∧ 1000000<r ∧ 8191∣r+1) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨A,ha⟩ ⟨B,hb⟩
  refine ⟨max A B,?_⟩
  intro n hn hu he hf hm low h5 h19 h7 h31 h223 h607 h3967 h4111 small roots excludes odd h126 supply
  have d := forced_8191 hn hu he low h3967 h126 h4111 small
  by_cases simple : 16381 ∣ n ∨ 262111 ∣ n
  · exact (ha n hn hu he hf hm low h5 h19 h7 h31 h223 h607 h3967 h4111 small roots excludes odd h126 supply d simple).trans (le_max_left _ _)
  have pr : Nat.Prime 8191 := by norm_num
  have ns : ¬ (8191 ∣ 2^(padicValNat 2 n)+1 ∨ 8191 ∣ 1+257^(n.factorization 257)) := by
    intro h
    exact (by decide : ¬1000000 < (8191:ℕ)) (roots 8191 pr (by decide) (by decide) h)
  obtain ⟨q,qp,qd,_,edge⟩ := Val257Chains.greater_supplier hn hu pr (by decide) d ns
  have qbig : 1000000<q := by
    by_contra! h
    have listed : q∈table := small q qp qd h
    have tab : table.all (fun r => decide (8191 ∣ r+1 → r=16381 ∨ r=262111)) = true := by decide
    have qr := (of_decide_eq_true (List.all_eq_true.mp tab q listed)) edge
    rcases qr with rfl | rfl
    · exact simple (Or.inl qd)
    · exact simple (Or.inr qd)
  exact (hb n hn hu he hf hm low h5 h19 h7 h31 h223 h607 h3967 h4111 small roots excludes odd h126 supply d
    (fun h => simple (Or.inl h)) (fun h => simple (Or.inr h)) ⟨q,qp,qd,qbig,edge⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
