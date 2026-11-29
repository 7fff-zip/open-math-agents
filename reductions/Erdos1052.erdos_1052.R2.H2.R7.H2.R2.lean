import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7

/-!
# Aurifeuilian split for the variable core 19^k * 181^h

When the binary exponent is 4t+2 the seed splits as
(1+2X(X-1))(1+2X(X+1)), X=2^t.  Route the fixed odd part
of the core shifts to the factor divisible by 5.  Every simple prime is
allocated by the existing split_support theorem.  The other factor's
group contains neither 5 nor 3 and has abundance at most 5/4.
-/


namespace Core19181Refined

open scoped BigOperators

private theorem split_sum {P I : Finset ℕ} (hi : I ⊆ P) (f : ℕ → ℚ) :
    (∑ q ∈ I, f q) + (∑ q ∈ P \ I, f q) = ∑ q ∈ P, f q := by
  classical
  rw [add_comm, Finset.sum_sdiff hi]

/-- Telescoping additive path weights in a finite directed graph. -/
theorem root_bound (P : Finset ℕ) (g : ℕ → ℕ) (c w : ℕ → ℚ)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, g p ∈ P → g p = g q → p = q)
    (hc : ∀ p ∈ P, c p ≤ w p)
    (hedge : ∀ p ∈ P, g p ∈ P → c (g p) + w p ≤ w (g p)) :
    (∑ p ∈ P, c p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), w p := by
  classical
  let D := P.filter (fun p => g p ∈ P)
  let I := D.image g
  have subD : D ⊆ P := Finset.filter_subset _ _
  have inD : ∀ p ∈ D, g p ∈ P := fun p hp => (Finset.mem_filter.mp hp).2
  have subI : I ⊆ P := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    exact inD q hq
  have injD : Set.InjOn g (D : Set ℕ) := by
    intro p hp q hq hpq
    exact hinj p (subD hp) q (subD hq) (inD p hp) hpq
  have sumc : (∑ p ∈ I, c p) = ∑ p ∈ D, c (g p) := Finset.sum_image injD
  have sumw : (∑ p ∈ I, w p) = ∑ p ∈ D, w (g p) := Finset.sum_image injD
  have hD : (∑ p ∈ D, (c (g p)+w p)) ≤ ∑ p ∈ D, w (g p) :=
    Finset.sum_le_sum (fun p hp => hedge p (subD hp) (inD p hp))
  rw [Finset.sum_add_distrib, ← sumc, ← sumw] at hD
  have hRest : (∑ p ∈ P \ I, c p) ≤ ∑ p ∈ P \ I, w p :=
    Finset.sum_le_sum (fun p hp => hc p (Finset.mem_sdiff.mp hp).1)
  have hRoot : P \ D = P.filter (fun p => g p ∉ P) := by
    ext p
    by_cases hp : p ∈ P <;> simp [D,hp]
  have h1 := split_sum subI c
  have h2 := split_sum subI w
  have h3 := split_sum subD w
  rw [hRoot] at h3
  linarith

private def geo (p : ℕ) : ℚ := 2 / ((p:ℚ)-1)
private def inv (p : ℕ) : ℚ := 1 / (p:ℚ)

/-- Only the six exceptional vertices need better-than-geometric weights. -/
private def w (p : ℕ) : ℚ :=
  if p=7 then 23940/100000 else if p=13 then 9654/100000 else
  if p=31 then 5277/100000 else if p=61 then 2051/100000 else
  if p=37 then 4269/100000 else if p=73 then 1566/100000 else geo p

theorem weight_basic {p : ℕ} (hp : 2 ≤ p) : inv p ≤ w p ∧ w p ≤ geo p := by
  have hp' : (2:ℚ) ≤ p := by exact_mod_cast hp
  unfold w
  split_ifs with h7 h13 h31 h61 h37 h73
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · subst p; norm_num [geo,inv]
  · refine ⟨?_,le_rfl⟩
    unfold inv geo
    have pos : (0:ℚ)< p := by linarith
    have pos' : 0 < (p:ℚ)-1 := by linarith
    apply (div_le_div_iff₀ pos pos').mpr
    linarith

private theorem geo_decrease {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) : geo b ≤ geo a := by
  have hA : (2:ℚ) ≤ a := by exact_mod_cast ha
  have hB : (a:ℚ) ≤ b := by exact_mod_cast hb
  unfold geo
  apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
  linarith

theorem weight_edge {a b d : ℕ} (ha : 2 ≤ a) (hb : b.Prime)
    (hd : d%6=2) (he : d*a=b+1) : inv a + w b ≤ w a := by
  have hdmin : 2 ≤ d := by omega
  have hcore : 2*a ≤ b+1 := le_trans (Nat.mul_le_mul_right _ hdmin) he.le
  have hbgeo := (weight_basic hb.two_le).2
  have dlarge : d≠2 → 8 ≤ d := by omega
  have grow {D B : ℕ} (hh : D≤d) (hD : B+1=D*a) : B≤b := by
    have := (Nat.mul_le_mul_right a hh).trans he.le
    omega
  conv_rhs => unfold w
  -- Close each exceptional branch with its two or three explicit successors.
  split
  · rename_i heq
    subst a
    by_cases hj : d=2
    · have h : b=13 := by omega
      subst b
      norm_num [inv,w]
    · have gg := hbgeo.trans (geo_decrease (by decide : 2≤55) (grow (dlarge hj) (by decide)))
      norm_num [geo,inv] at gg ⊢
      linarith
  · split
    · rename_i heq
      subst a
      have no : d≠2 := by
        intro hh
        have h : b=25 := by omega
        subst b
        norm_num at hb
      have gg := hbgeo.trans (geo_decrease (by decide : 2≤103) (grow (dlarge no) (by decide)))
      norm_num [geo,inv] at gg ⊢
      linarith
    · split
      · rename_i heq
        subst a
        by_cases hj : d=2
        · have h : b=61 := by omega
          subst b
          norm_num [inv,w]
        · have gg := hbgeo.trans (geo_decrease (by decide : 2≤247) (grow (dlarge hj) (by decide)))
          norm_num [geo,inv] at gg ⊢
          linarith
      · split
        · rename_i heq
          subst a
          have no : d≠2 := by
            intro hh
            have h : b=121 := by omega
            subst b
            norm_num at hb
          have gg := hbgeo.trans (geo_decrease (by decide : 2≤487) (grow (dlarge no) (by decide)))
          norm_num [geo,inv] at gg ⊢
          linarith
        · split
          · rename_i heq
            subst a
            by_cases hj : d=2
            · have h : b=73 := by omega
              subst b
              norm_num [inv,w]
            · have gg := hbgeo.trans (geo_decrease (by decide : 2≤295) (grow (dlarge hj) (by decide)))
              norm_num [geo,inv] at gg ⊢
              linarith
          · split
            · rename_i heq
              subst a
              have no : d≠2 := by
                intro hh
                have h : b=145 := by omega
                subst b
                norm_num at hb
              have no' : d≠8 := by
                intro hh
                have h : b=583 := by omega
                subst b
                norm_num at hb
              have dd : 14≤d := by omega
              have gg := hbgeo.trans (geo_decrease (by decide : 2≤1021) (grow dd (by decide)))
              norm_num [geo,inv] at gg ⊢
              linarith
            · have ha' : (2:ℚ) ≤ a := by exact_mod_cast ha
              have hbb : 2*(a:ℚ) ≤ (b:ℚ)+1 := by exact_mod_cast hcore
              have hb' : (2:ℚ) ≤ b := by exact_mod_cast hb.two_le
              have g1 : geo b ≤ 1/((a:ℚ)-1) := by
                unfold geo
                apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
                linarith
              have g2 : inv a ≤ 1/((a:ℚ)-1) := by
                unfold inv
                apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
              calc
                inv a + w b ≤ 1/((a:ℚ)-1)+1/((a:ℚ)-1) := add_le_add g2 (hbgeo.trans g1)
                _ = geo a := by unfold geo; ring


private def code (i j k : ℕ) : ℕ := 2^(i+1)*19^j*181^k

private def shape (n : ℕ) : Prop := ∃ i j k, n = code i j k

theorem shape_of_support {n : ℕ} (hn : n ≠ 0) (he : 2 ∣ n)
    (hs : n.primeFactors ⊆ ({2,19,181}:Finset ℕ)) : shape n := by
  let a := n.factorization 2
  have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn he
  refine ⟨a-1,n.factorization 19,n.factorization 181,?_⟩
  have ex : (∏ p ∈ n.primeFactors,p^n.factorization p) =
      ∏ p ∈ ({2,19,181}:Finset ℕ),p^n.factorization p := by
    apply Finset.prod_subset hs
    intro p _ hp
    have hz : n.factorization p = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    simp [hz]
  have key : n = ∏ p ∈ ({2,19,181}:Finset ℕ),p^n.factorization p :=
    (Nat.prod_primeFactors_pow_factorization hn).trans ex
  have aa : a-1+1 = a := by omega
  change n = code (a-1) (n.factorization 19) (n.factorization 181)
  rw [code,aa]
  calc
    n = _ := key
    _ = _ := by
      rw [Finset.prod_insert (by decide : (2:ℕ) ∉ ({19,181}:Finset ℕ)),
        Finset.prod_pair (by decide : (19:ℕ)≠181)]
      simp only [a,mul_assoc]

private theorem geom_le (p : ℚ) (hp : 1 < p) (N : ℕ) :
    (∑ i ∈ Finset.range N,(1/p)^i) ≤ p/(p-1) := by
  have hpos : 0 < p := by linarith
  have pos : 0 < 1-1/p := by
    have e : 1/p < 1 := by
      rw [div_lt_iff₀ hpos]
      linarith
    linarith
  apply le_of_mul_le_mul_right _ pos
  rw [geom_sum_mul_neg]
  have id : p/(p-1)*(1-1/p)=1 := by
    field_simp [hpos.ne',show p-1≠0 by linarith]
    <;> ring
  rw [id]
  have hn : 0 ≤ (1/p)^N := by positivity
  linarith

private theorem sum_code (B : Finset ℕ) (hB : ∀ b ∈ B, shape b) :
    (∑ b ∈ B, inv b) ≤ (19/18:ℚ)*(181/180) := by
  classical
  let N := B.sup id
  let T := Finset.range N ×ˢ (Finset.range N ×ˢ Finset.range N)
  let f : ℕ × (ℕ × ℕ) → ℕ := fun x => code x.1 x.2.1 x.2.2
  have sub : B ⊆ T.image f := by
    intro b hb
    obtain ⟨i,j,k,rfl⟩ := hB b hb
    have hl : code i j k ≤ N := Finset.le_sup (f := id) hb
    have hp2 : 0 < (2:ℕ)^(i+1) := by positivity
    have hp19 : 0 < (19:ℕ)^j := by positivity
    have hp181 : 0 < (181:ℕ)^k := by positivity
    have h2b : 2^(i+1) ≤ code i j k := by
      change (2:ℕ)^(i+1) ≤ (2:ℕ)^(i+1)*(19:ℕ)^j*(181:ℕ)^k
      simpa using Nat.mul_le_mul (Nat.mul_le_mul (le_refl ((2:ℕ)^(i+1)))
        (Nat.succ_le_of_lt hp19)) (Nat.succ_le_of_lt hp181)
    have h19b : 19^j ≤ code i j k := by
      change (19:ℕ)^j ≤ (2:ℕ)^(i+1)*(19:ℕ)^j*(181:ℕ)^k
      simpa using Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt hp2)
        (le_refl ((19:ℕ)^j))) (Nat.succ_le_of_lt hp181)
    have h181b : 181^k ≤ code i j k := by
      change (181:ℕ)^k ≤ (2:ℕ)^(i+1)*(19:ℕ)^j*(181:ℕ)^k
      simpa using Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt hp2)
        (Nat.succ_le_of_lt hp19)) (le_refl ((181:ℕ)^k))
    have hi : i < N := by
      have h1 : i+1 < 2^(i+1) := Nat.lt_two_pow_self
      exact lt_of_lt_of_le (by omega) (h2b.trans hl)
    have hj : j < N := by
      have h1 : j < 19^j := Nat.lt_pow_self (by decide)
      exact h1.trans_le (h19b.trans hl)
    have hk : k < N := by
      have h1 : k < 181^k := Nat.lt_pow_self (by decide)
      exact h1.trans_le (h181b.trans hl)
    exact Finset.mem_image.mpr ⟨(i,j,k), by simp [T,hi,hj,hk], rfl⟩
  calc
    ∑ b ∈ B, inv b ≤ ∑ b ∈ T.image f, inv b :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => by unfold inv; positivity)
    _ ≤ ∑ x ∈ T, inv (f x) :=
      Finset.sum_image_le_of_nonneg (fun b _ => by unfold inv; positivity)
    _ = (1/2:ℚ)*(∑ i ∈ Finset.range N,(1/2:ℚ)^i) *
         (∑ j ∈ Finset.range N,(1/19:ℚ)^j) *
         (∑ k ∈ Finset.range N,(1/181:ℚ)^k) := by
      have id (i j k : ℕ) : inv (code i j k) =
          (1/2:ℚ)*(1/2:ℚ)^i*(1/19:ℚ)^j*(1/181:ℚ)^k := by
        simp only [inv,code,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,one_div_pow]
        field_simp
        <;> ring
      simp only [T,f,Finset.sum_product,id]
      calc
        _ = (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
          (1/2:ℚ)*(1/2:ℚ)^i*(1/19:ℚ)^j) *
              (∑ k ∈ Finset.range N,(1/181:ℚ)^k) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mul_sum]
        _ = _ := by
          congr 1
          calc
            _ = ∑ i ∈ Finset.range N,
                ((1/2:ℚ)*(1/2:ℚ)^i)*(∑ j ∈ Finset.range N,(1/19:ℚ)^j) := by
              apply Finset.sum_congr rfl
              intro i hi
              rw [Finset.mul_sum]
            _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      have h2 := geom_le 2 (by norm_num) N
      have h19 := geom_le 19 (by norm_num) N
      have h181 := geom_le 181 (by norm_num) N
      have hp2 : 0 ≤ (∑ i ∈ Finset.range N,(1/2:ℚ)^i) := Finset.sum_nonneg (fun _ _ => by positivity)
      have hp19 : 0 ≤ (∑ i ∈ Finset.range N,(1/19:ℚ)^i) := Finset.sum_nonneg (fun _ _ => by positivity)
      have hp181 : 0 ≤ (∑ i ∈ Finset.range N,(1/181:ℚ)^i) := Finset.sum_nonneg (fun _ _ => by positivity)
      have hh := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℚ)≤1/2)) h19 hp19 (by norm_num))
        h181 hp181 (by norm_num)
      norm_num at hh ⊢
      exact hh


private def smoothSmall : Finset ℕ :=
  {2,4,8,16,32,38,64,76,128,152,256,304,362,512,608,722,724,1024}

private def primeSmall : Finset ℕ := {7,31,37,127,151,607}

private theorem smooth_small_cert :
    ∀ b ∈ smoothSmall, ∃ i : Fin 10, ∃ j : Fin 3, ∃ k : Fin 2,
      b = code i.val j.val k.val := by decide +kernel

private theorem screen_cert :
    ∀ (i : Fin 10) (j : Fin 3) (k : Fin 2),
      let q := code i.val j.val k.val - 1
      q < 1024 → q.Prime → q%3=1 → q≠19 → q≠181 → q ∈ primeSmall := by
  decide +kernel

private theorem screen {q : ℕ} (hq : q<1024) (hp : q.Prime) (h3 : q%3=1)
    (h19 : q≠19) (h181 : q≠181) (hs : shape (q+1)) : q ∈ primeSmall := by
  obtain ⟨i,j,k,hijk⟩ := hs
  have hN : code i j k ≤ 1024 := by omega
  have h1 : 0 < (2:ℕ)^(i+1) := by positivity
  have h2' : 0 < (19:ℕ)^j := by positivity
  have h3' : 0 < (181:ℕ)^k := by positivity
  have h2 : (2:ℕ)^(i+1) ≤ code i j k := by
    unfold code
    simpa using Nat.mul_le_mul (Nat.mul_le_mul (le_refl ((2:ℕ)^(i+1)))
      (Nat.succ_le_of_lt h2')) (Nat.succ_le_of_lt h3')
  have h19' : (19:ℕ)^j ≤ code i j k := by
    unfold code
    simpa using Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt h1)
      (le_refl ((19:ℕ)^j))) (Nat.succ_le_of_lt h3')
  have h181' : (181:ℕ)^k ≤ code i j k := by
    unfold code
    simpa using Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_of_lt h1)
      (Nat.succ_le_of_lt h2')) (le_refl ((181:ℕ)^k))
  have hi : i<10 := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (n:=2) (by decide) (show 11 ≤ i + 1 by omega)
    exact (by decide : ¬(2048:ℕ)≤1024) (hh.trans (h2.trans hN))
  have hj : j<3 := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (n:=19) (by decide) hn
    exact (by decide : ¬(6859:ℕ)≤1024) (hh.trans (h19'.trans hN))
  have hk : k<2 := by
    by_contra! hn
    have hh := Nat.pow_le_pow_right (n:=181) (by decide) hn
    exact (by decide : ¬(32761:ℕ)≤1024) (hh.trans (h181'.trans hN))
  have he : code i j k - 1 = q := by omega
  have ht := screen_cert ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  simp only [he] at ht
  exact ht hq hp h3 h19 h181

private theorem weight_tail {q : ℕ} (hq : 1024 ≤ q) :
    w q ≤ (2050/1023:ℚ) * inv (q+1) := by
  have h2 : 2 ≤ q := by omega
  have hQ : (1024:ℚ) ≤ q := by exact_mod_cast hq
  refine (weight_basic h2).2.trans ?_
  dsimp [geo,inv]
  push_cast
  have hpos : 0 < (q:ℚ)-1 := by linarith
  have hpos' : 0 < (q:ℚ)+1 := by linarith
  field_simp [hpos.ne',hpos'.ne']
  <;> linarith

theorem sum_root_weights (R : Finset ℕ)
    (pr : ∀ p∈R, p.Prime ∧ p%3=1 ∧ p≠19 ∧ p≠181 ∧ shape (p+1)) :
    (∑ p ∈ R,w p) < 19/50 := by
  classical
  let L := R.filter (fun p => p<1024)
  let U := R \ L
  let B := U.image (fun p => p+1)
  have subL : L⊆R := Finset.filter_subset _ _
  have lscreen : L⊆primeSmall := by
    intro p hp
    obtain ⟨hr,lt⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,p3,p19,p181,hs⟩ := pr p hr
    exact screen lt pp p3 p19 p181 hs
  have low : (∑ p ∈ L,w p) ≤ ∑ p ∈ primeSmall,w p :=
    Finset.sum_le_sum_of_subset_of_nonneg lscreen (by
      intro p hp _
      have h2 : 2≤p := by
        simp [primeSmall] at hp
        omega
      have hz : 0≤ inv p := by unfold inv; positivity
      exact hz.trans (weight_basic h2).1)
  have uge (p : ℕ) (hp : p∈U) : 1024≤p := by
    have hmem := Finset.mem_sdiff.mp hp
    have hn : ¬p<1024 := fun hlt => hmem.2 (Finset.mem_filter.mpr ⟨hmem.1,hlt⟩)
    omega
  have udiv (p : ℕ) (hp : p∈U) : shape (p+1) :=
    (pr p (Finset.mem_sdiff.mp hp).1).2.2.2.2
  have dis : Disjoint smoothSmall B := by
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp'
    have h := uge q hq
    simp [smoothSmall] at hp
    omega
  have sm : ∀ p ∈ smoothSmall ∪ B, shape p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨i,j,k,h⟩ := smooth_small_cert p hp
      exact ⟨i.val,j.val,k.val,h⟩
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact udiv q hq
  have sB := sum_code (smoothSmall ∪ B) sm
  rw [Finset.sum_union dis] at sB
  have wtail : (∑ p ∈ U,w p) ≤ (2050/1023:ℚ)*(∑ p ∈ B,inv p) := by
    rw [Finset.mul_sum]
    rw [show (∑ p ∈ B,(2050/1023:ℚ)*inv p) =
      ∑ p ∈ U,(2050/1023:ℚ)*inv (p+1) by
      unfold B
      rw [Finset.sum_image]
      intro a _ b _ h
      change a+1=b+1 at h
      omega]
    exact Finset.sum_le_sum fun p hp => weight_tail (uge p hp)
  have su := split_sum subL w
  change (∑ p ∈ L,w p)+(∑ p ∈ U,w p) = _ at su
  have E : (∑ p ∈ primeSmall,w p) +
      (2050/1023:ℚ)*((19/18)*(181/180)-(∑ p ∈ smoothSmall,inv p)) < 19/50 := by
    norm_num [primeSmall,smoothSmall,w,geo,inv,Finset.sum_insert]
  linarith


/-- If all primes lie in the good residue class, shifts stay supported on
the simple set and the fixed core, and shift sources are unique, their
reciprocal sum is uniformly small. -/
theorem good_sum (P : Finset ℕ)
    (hP : ∀ p∈P, p.Prime ∧ p%3=1 ∧ p≠19 ∧ p≠181)
    (hdiv : ∀ p∈P, ∀ q : ℕ, q.Prime → q≠2 → q∣p+1 → q=19 ∨ q=181 ∨ q∈P)
    (hunique : ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q) :
    (∑ p ∈ P, (1:ℚ)/p) < 19/50 := by
  classical
  let g : ℕ → ℕ := fun p => if h : ∃ r∈P, r∣p+1 then Classical.choose h else 0
  have gs (p : ℕ) (h : ∃ r∈P, r∣p+1) : g p∈P ∧ g p∣p+1 := by
    simpa only [g,dif_pos h] using Classical.choose_spec h
  have gd (p : ℕ) (hg : g p∈P) : g p∣p+1 := by
    by_cases h : ∃ r∈P, r∣p+1
    · exact (gs p h).2
    · have h0 : 0∈P := by simpa [g,h] using hg
      exact (Nat.not_prime_zero (hP 0 h0).1).elim
  have pp (p : ℕ) (hp : p∈P) : p≠2 := by
    have := (hP p hp).2.1
    omega
  have step : (∑ p ∈ P, inv p) ≤ ∑ p ∈ P.filter (fun p => g p ∉ P), w p := by
    apply root_bound P g inv w
    · intro p hp q hq hgp he
      exact hunique (g p) hgp p hp q hq (gd p hgp) (he.symm ▸ gd q (he ▸ hgp))
    · intro p hp
      exact (weight_basic (hP p hp).1.two_le).1
    · intro p hp hgp
      obtain ⟨d,hd⟩ := gd p hgp
      have hpr := (hP p hp).1
      have hgr := (hP (g p) hgp).1
      have hm : p%3=1 := (hP p hp).2.1
      have hgm : (g p)%3=1 := (hP (g p) hgp).2.1
      have h2p := Nat.odd_iff.mp (hpr.odd_of_ne_two (pp p hp))
      have h2g := Nat.odd_iff.mp (hgr.odd_of_ne_two (pp (g p) hgp))
      have m2 := congrArg (fun n : ℕ => n%2) hd
      have m3 := congrArg (fun n : ℕ => n%3) hd
      change (p+1)%2 = (g p*d)%2 at m2
      change (p+1)%3 = (g p*d)%3 at m3
      rw [Nat.mul_mod,h2g,one_mul,Nat.mod_mod] at m2
      rw [Nat.mul_mod,hgm,one_mul,Nat.mod_mod] at m3
      have h6 : d%6=2 := by omega
      apply weight_edge hgr.two_le hpr h6
      exact (Nat.mul_comm d (g p)).trans hd.symm
  refine step.trans_lt (sum_root_weights _ ?_)
  intro p hp
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpp,h3,h19,h181⟩ := hP p hm
  refine ⟨hpp,h3,h19,h181,shape_of_support (by omega) ?_ ?_⟩
  · have := Nat.odd_iff.mp (hpp.odd_of_ne_two (pp p hm))
    omega
  · intro r hr
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    by_cases h2 : r=2
    · simp [h2]
    · rcases hdiv p hm r hpr h2 hd with h | h | h
      · simp [h]
      · simp [h]
      · exact (hn (gs p ⟨r,h,hd⟩).1).elim

end Core19181Refined

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2

open scoped BigOperators

private def core (k h : ℕ) := (19:ℕ)^k * 181^h
private def shift (k h : ℕ) := (1+(19:ℕ)^k)*(1+181^h)
private def gain (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1+1/(p:ℚ))
private def comp (S : Finset ℕ) : ℕ := ∏ p ∈ S, ordCompl[2] (p+1)
private def seedMinus (t : ℕ) : ℕ := 1+2*2^t*(2^t-1)
private def seedPlus (t : ℕ) : ℕ := 1+2*2^t*(2^t+1)
private def balance (k h a : ℕ) (S : Finset ℕ) : Prop :=
  (2^a+1)*shift k h*(∏ p ∈ S,(p+1)) =
    2^(a+1)*core k h*(∏ p ∈ S,p)
private def good (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p%3=1 ∧ p≠19 ∧ p≠181
private def oddPrimes (S : Finset ℕ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ p≠2 ∧ p≠19 ∧ p≠181

/-- Binary residues outside this seed factorization. -/
private def nonresidueFiniteness : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ∃ B : ℕ, ∀ a : ℕ,
    5 ≤ a → a%4 ≠ 2 → ∀ S : Finset ℕ, oddPrimes S →
    balance k h a S → a ≤ B

set_option maxRecDepth 4096 in
private theorem core_support {k h p : ℕ} (hp : p.Prime) (hd : p ∣ core k h) :
    p = 19 ∨ p = 181 := by
  rcases (Nat.Prime.dvd_mul hp).mp hd with hd | hd
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 19)).mp
        (hp.dvd_of_dvd_pow hd))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 181)).mp
        (hp.dvd_of_dvd_pow hd))

private theorem core_odd (k h : ℕ) : Odd (core k h) := by
  have h19 : Odd ((19:ℕ)^k) := (by decide : Odd (19:ℕ)).pow
  have h181 : Odd ((181:ℕ)^h) := (by decide : Odd (181:ℕ)).pow
  exact h19.mul h181

private theorem prod_ord (S : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ p ∈ S, f p) = ∏ p ∈ S, ordCompl[2] (f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih => simp only [Finset.prod_insert hp, Nat.ordCompl_mul, ih]

private theorem ord_eq_odd {N : ℕ} (ho : Odd N) : ordCompl[2] N = N := by
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd N Nat.prime_two).mpr
  exact Or.inr (by obtain ⟨n, hn⟩ := ho; omega)

private theorem prod_odd (S : Finset ℕ) (hS : oddPrimes S) : Odd (∏ p ∈ S,p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp]
    exact ((hS _ (Finset.mem_insert_self _ _)).1.odd_of_ne_two
      (hS _ (Finset.mem_insert_self _ _)).2.1).mul
      (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)))

private theorem odd_balance {k h a S} (ha : 0 < a) (hS : oddPrimes S)
    (hb : balance k h a S) :
    (2^a+1) * ordCompl[2] (shift k h) * comp S =
      core k h * ∏ p ∈ S,p := by
  have he := congrArg (fun N : ℕ => ordCompl[2] N) hb
  unfold balance at hb
  change ordCompl[2] ((2^a+1)*shift k h*(∏ p ∈ S,(p+1))) =
    ordCompl[2] (2^(a+1)*core k h*(∏ p ∈ S,p)) at he
  have hseed : Odd (2^a+1 : ℕ) := by
    obtain ⟨i, hi⟩ := dvd_pow_self 2 ha.ne'
    exact ⟨i, by omega⟩
  simpa only [Nat.ordCompl_mul, Nat.ordCompl_self_pow Nat.prime_two, one_mul,
    prod_ord, ord_eq_odd hseed, ord_eq_odd (core_odd k h),
    ord_eq_odd (prod_odd S hS), comp] using he

private theorem seed_prod (t : ℕ) : seedMinus t * seedPlus t = 2^(4*t+2)+1 := by
  let x : ℕ := 2^t
  let y := x-1
  have hx : x = y+1 := by
    dsimp [y]
    have hp : 0 < x := by dsimp [x]; positivity
    omega
  have hpow : 2^(4*t+2) = (2*x^2)^2 := by
    have he : (2:ℕ)^(2*t+1) = 2*x^2 := by
      dsimp [x]
      rw [pow_succ,Nat.mul_comm 2 t,pow_mul]
      ring
    rw [← he, ← pow_mul]
    congr 1
    omega
  change (1+2*x*y)*(1+2*x*(x+1)) = 2^(4*t+2)+1
  rw [hpow,hx]
  ring

private theorem five_seed (t : ℕ) : 5 ∣ (2^(4*t+2)+1 : ℕ) := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [pow_add, pow_mul, show (2 : ZMod 5)^4 = 1 by decide, one_pow] <;> decide

private theorem gain_le_two {k h a S} (hS : oddPrimes S)
    (hb : balance k h a S) : gain S ≤ 2 := by
  have hk : 0 < (19:ℚ)^k := by positivity
  have hh : 0 < (181:ℚ)^h := by positivity
  have ha : 0 < (2:ℚ)^a := by positivity
  have hp : 0 < ∏ p ∈ S, (p:ℚ) := by
    apply Finset.prod_pos
    intro p h
    exact_mod_cast (hS _ h).1.pos
  have hQ : ((2:ℚ)^a+1)*((1+(19:ℚ)^k)*(1+(181:ℚ)^h)) *
     (∏ p ∈ S, ((p:ℚ)+1)) = (2:ℚ)^(a+1)*((19:ℚ)^k*(181:ℚ)^h)*(∏ p ∈ S,(p:ℚ)) := by
    unfold balance shift core at hb
    have hcast := congrArg (fun n : ℕ => (n:ℚ)) hb
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat, Nat.cast_one] using hcast
  have hprod : gain S = (∏ p ∈ S, ((p:ℚ)+1))/(∏ p ∈ S,(p:ℚ)) := by
    rw [gain, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hpos : 0 < (p:ℚ) := by exact_mod_cast (hS _ h).1.pos
    field_simp
  rw [hprod, div_le_iff₀ hp]
  have hfac : (2:ℚ)^(a+1)*((19:ℚ)^k*(181:ℚ)^h) ≤
      2 * (((2:ℚ)^a+1)*((1+(19:ℚ)^k)*(1+(181:ℚ)^h))) := by
    rw [pow_succ]
    have h1 : (2:ℚ)^a ≤ (2:ℚ)^a+1 := by linarith
    have h2 : (19:ℚ)^k*(181:ℚ)^h ≤ (1+(19:ℚ)^k)*(1+(181:ℚ)^h) :=
      mul_le_mul (by linarith) (by linarith) hh.le (by positivity)
    nlinarith only [mul_le_mul h1 h2 (mul_nonneg hk.le hh.le) (by positivity : 0 ≤ (2:ℚ)^a+1)]
  have hpositive : 0 < ((2:ℚ)^a+1)*((1+(19:ℚ)^k)*(1+(181:ℚ)^h)) := by positivity
  apply le_of_mul_le_mul_left _ hpositive
  rw [hQ]
  calc _ ≤ (2 * (((2:ℚ)^a+1)*((1+(19:ℚ)^k)*(1+(181:ℚ)^h)))) * (∏ p ∈ S,(p:ℚ)) :=
    mul_le_mul_of_nonneg_right hfac hp.le
  _ = _ := by ring

private theorem clean_group {k h e r : ℕ} {T : Finset ℕ}
    (hs : oddPrimes T) (he : e ∣ core k h) (hr : r.Prime)
    (hr19 : r ≠ 19) (hr181 : r ≠ 181)
    (hd : r ∣ e * ∏ p ∈ T,p) : r ∈ T := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
  · rcases core_support hr (h.trans he) with hz | hz
    · exact (hr19 hz).elim
    · exact (hr181 hz).elim
  · exact Erdos1052.Core625.prime_mem_of_dvd (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩) hr h

private theorem support_with_five {k h : ℕ} {S : Finset ℕ} {A B : ℕ}
    (hS : oddPrimes S) (hfive : 5 ∣ B)
    (E : A * B * comp S = core k h * ∏ p ∈ S,p) (hmass : gain S ≤ 2) :
    ∃ (T : Finset ℕ) (d : ℕ), good T ∧ d ∣ core k h ∧
      A * comp T = d * ∏ q ∈ T,q ∧ gain T ≤ 5/4 := by
  classical
  have E' : A*B*(∏ p ∈ S,ordCompl[2] (1+p))=core k h*(∏ p ∈ S,p) := by
    simpa only [comp,Nat.add_comm] using E
  obtain ⟨T,U,d,e,hdis,hcover,hde,ht,hu⟩ :=
    Erdos1052.Core625.split_support S (A:=A) (B:=B) (D:=core k h)
      (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩) E'
  have hT : A*comp T = d*∏ p ∈ T,p := by simpa only [comp,Nat.add_comm] using ht
  have hU : B*comp U = e*∏ p ∈ U,p := by simpa only [comp,Nat.add_comm] using hu
  have hST : T ⊆ S := hcover ▸ Finset.subset_union_left
  have hSU : U ⊆ S := hcover ▸ Finset.subset_union_right
  have psT : oddPrimes T := fun p hp => hS p (hST hp)
  have psU : oddPrimes U := fun p hp => hS p (hSU hp)
  have hd : d ∣ core k h := hde ▸ dvd_mul_right d e
  have he : e ∣ core k h := hde ▸ dvd_mul_left e d
  have p5 : 5 ∈ U := by
    refine clean_group psU he (by decide) (by decide) (by decide) ?_
    rw [← hU]
    exact hfive.mul_right _
  have p3 : 3 ∈ U := by
    refine clean_group psU he (by decide) (by decide) (by decide) ?_
    rw [← hU]
    have hx := Finset.dvd_prod_of_mem (fun p : ℕ => ordCompl[2] (p+1)) p5
    have ho : 3 ∣ ordCompl[2] (5+1) :=
      Nat.dvd_ordCompl_of_dvd_not_dvd (by decide) (by decide)
    exact (ho.trans hx).mul_left _
  have nh3 : 3 ∉ T := fun h3 => (Finset.disjoint_left.mp hdis h3 p3)
  have hg : good T := by
    intro p hp
    obtain ⟨hpr,hp2,h19,h181⟩ := psT p hp
    refine ⟨hpr,?_,h19,h181⟩
    have h3 : p ≠ 3 := fun h => nh3 (h ▸ hp)
    have hzero : p%3 ≠ 0 := by
      intro h
      exact h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hpr).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    by_contra! hh
    have htwo : p%3=2 := by omega
    have shift3 : 3 ∣ p+1 := by omega
    have ds : 3 ∣ ordCompl[2] (p+1) := Nat.dvd_ordCompl_of_dvd_not_dvd shift3 (by decide)
    have dp : 3 ∣ d * ∏ p ∈ T,p := by
      rw [← hT]
      exact ((ds.trans (Finset.dvd_prod_of_mem (fun q => ordCompl[2] (q+1)) hp)).mul_left _)
    exact nh3 (clean_group psT hd (by decide) (by decide) (by decide) dp)
  refine ⟨T,d,hg,hd,hT,?_⟩
  have low : 8/5 ≤ gain U := by
    have hsub : ({3,5}:Finset ℕ) ⊆ U := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact p3
      · rw [Finset.mem_singleton.mp hp]
        exact p5
    have le := Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun q _ => zero_le_one.trans (Erdos1052.Core625.gain_one_le q))
      (fun q _ _ => Erdos1052.Core625.gain_one_le q)
    change (∏ q ∈ ({3,5}:Finset ℕ),(1+1/(q:ℚ))) ≤ gain U at le
    norm_num [Finset.prod_insert] at le ⊢
    exact le
  have hG : gain S = gain T * gain U := by
    rw [← hcover,gain,Finset.prod_union hdis]
    rfl
  have ht0 : 0 ≤ gain T := by
    unfold gain
    exact Finset.prod_nonneg (fun q _ => zero_le_one.trans (Erdos1052.Core625.gain_one_le q))
  rw [hG] at hmass
  have hh := (mul_le_mul_of_nonneg_left low ht0).trans hmass
  linarith

set_option maxRecDepth 4096 in
private theorem core_sigma {k h : ℕ} (hk : 0 < k) (hh : 0 < h) :
    (∏ p ∈ (core k h).primeFactors,(1+p^(core k h).factorization p)) = shift k h := by
  have p19 : Nat.Prime 19 := by decide
  have p181 : Nat.Prime 181 := by decide
  have hn19 : (19:ℕ)^k ≠ 0 := by positivity
  have hn181 : (181:ℕ)^h ≠ 0 := by positivity
  unfold core shift
  have hs : ((19:ℕ)^k*181^h).primeFactors = ({19,181} : Finset ℕ) := by
    rw [Nat.primeFactors_mul hn19 hn181, Nat.primeFactors_prime_pow hk.ne' p19,
      Nat.primeFactors_prime_pow hh.ne' p181, Finset.singleton_union]
  have hf : ((19:ℕ)^k*181^h).factorization =
      Finsupp.single 19 k + Finsupp.single 181 h := by
    rw [Nat.factorization_mul hn19 hn181,p19.factorization_pow,p181.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (19:ℕ)≠181)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (19:ℕ) ≠ 181), if_neg (by decide : (181:ℕ) ≠ 19), add_zero,zero_add]

/- Valuation-source arguments and small-period certificates from the merged
fixed-square R7 proof, generalized by taking arbitrary fixed core powers. -/
private theorem aux_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

private theorem aux_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := aux_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

private theorem aux_facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact aux_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact aux_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply aux_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply aux_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact aux_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact aux_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact aux_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply aux_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

private theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem small_periods : ∀ p : Fin 101, p.val.Prime → p.val%3=2 → p.val≠2 →
    p.val≠17 → ∃ i : Fin 50, Odd i.val ∧ (16^(i.val):ℕ)%p.val=1 := by decide +kernel

private theorem seed_large {a p : ℕ} (ha : 4 ∣ a) (hp : p.Prime) (hr : p%3 = 2)
    (hp2 : p≠2) (hp17 : p≠17) (hd : p ∣ 2^a+1) : 101 ≤ p := by
  by_contra! hlt
  obtain ⟨i,hi,hper⟩ := small_periods ⟨p,hlt⟩ hp hr hp2 hp17
  rcases ha with ⟨m,rfl⟩
  rw [pow_mul] at hd
  change p ∣ 16^m+1 at hd
  have hneg := (ZMod.natCast_eq_zero_iff (16^m+1) p).mpr hd
  push_cast at hneg
  have hpow : (16:ZMod p)^m = -1 := eq_neg_of_add_eq_zero_left hneg
  have hper' : (16:ZMod p)^i.val = 1 := by
    have h := congrArg (fun t : ℕ => (t:ZMod p)) hper
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have heq : (1 : ZMod p) = -1 := calc
    _ = ((16:ZMod p)^i.val)^m := by rw [hper',one_pow]
    _ = ((16:ZMod p)^m)^i.val := by rw [← pow_mul, ← pow_mul, Nat.mul_comm i.val m]
    _ = -1 := by rw [hpow,hi.neg_one_pow]
  have hzero : ((2:ℕ):ZMod p)=0 := by push_cast; linear_combination heq
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hzero))


private theorem decompose_residue {k h a : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hp : oddPrimes S) (hb : balance k h a S) (hr : a%4 ≠ 2) :
    ∃ I : Finset ℕ, I ⊆ S ∧ 3∈S ∧ 3∉I ∧
      (∑ q ∈ I, (1:ℚ)/q) ≤ 1/101 ∧
      (∀ p∈I, ∀ q∈S, ¬ p∣q+1) ∧ (∀ q∈S, q∉I → ¬3∣q+1) := by
  have hP : ∀ p∈S, p.Prime ∧ p≠2 := fun p h => ⟨(hp p h).1,(hp p h).2.1⟩
  have hsupport : ∀ p, p.Prime → p∣core k h → p∈({19,181}:Finset ℕ) := by
    intro p hpd hdiv
    simpa using core_support hpd hdiv
  obtain ⟨shiftM,seed,uniq,spend,_,sq,_,_⟩ := aux_facts hP hsupport hb
  by_cases ho : Odd a
  · have h3 : 3 ∣ 2^a+1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 (n:=a) ho
    refine ⟨∅,Finset.empty_subset _,seed 3 (by decide) (by decide) (by decide) h3,
      by simp, by norm_num,by simp,?_⟩
    exact fun q hq _ => spend 3 (by decide) (by decide) (by decide) h3 q hq
  · have hv : 4∣a := by
      have ha2 : a%2=0 := by rw [Nat.odd_iff] at ho; omega
      omega
    have even := (by decide : 2 ∣ 4).trans hv
    have hm : (2^a+1)%3=2 := by
      obtain ⟨k,hh⟩ := even
      rw [hh,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    obtain ⟨p,hpr,hd,hres⟩ := exists_prime_mod3 _ hm
    have hnp2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2∣2^a := dvd_pow_self 2 (by omega : a≠0)
      omega
    have hout : p ∉ ({19,181}:Finset ℕ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl | rfl) <;> norm_num at hres
    have hmem := seed p hpr hnp2 hout hd
    have h17 : p ≠ 17 := by
      rintro rfl
      exact sq 3 (by decide) (by decide) (by decide) 17 hmem (by decide)
    have h101 := seed_large hv hpr hres hnp2 h17 hd
    have h3 : 3∣p+1 := by omega
    refine ⟨{p},Finset.singleton_subset_iff.mpr hmem,
      shiftM 3 (by decide) (by decide) (by decide) p hmem h3,?_,?_,?_,?_⟩
    · simp [show (3:ℕ)≠p by omega]
    · rw [Finset.sum_singleton]
      apply one_div_le_one_div_of_le (by norm_num)
      exact_mod_cast h101
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      exact spend p hpr hnp2 hout hd
    · intro q hq hn hq3
      exact hn (Finset.mem_singleton.mpr (uniq 3 (by decide) (by decide) (by decide) q hq p hmem hq3 h3))

private theorem gain_eq {k h a S} (hS : oddPrimes S)
    (hb : balance k h a S) :
    (1+1/(2:ℚ)^a)*(1+1/(19:ℚ)^k)*(1+1/(181:ℚ)^h)*gain S = 2 := by
  have hp : 0 < ∏ p ∈ S, (p:ℚ) := by
    apply Finset.prod_pos
    intro p h
    exact_mod_cast (hS _ h).1.pos
  have hQ : ((2:ℚ)^a+1)*((1+(19:ℚ)^k)*(1+(181:ℚ)^h)) *
     (∏ p ∈ S, ((p:ℚ)+1)) = (2:ℚ)^(a+1)*((19:ℚ)^k*(181:ℚ)^h)*(∏ p ∈ S,(p:ℚ)) := by
    unfold balance shift core at hb
    have hcast := congrArg (fun n : ℕ => (n:ℚ)) hb
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat, Nat.cast_one] using hcast
  have hprod : gain S = (∏ p ∈ S, ((p:ℚ)+1))/(∏ p ∈ S,(p:ℚ)) := by
    rw [gain, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have hpos : 0 < (p:ℚ) := by exact_mod_cast (hS _ h).1.pos
    field_simp
  have hp2 : (2:ℚ)^a ≠ 0 := by positivity
  have hp19 : (19:ℚ)^k ≠ 0 := by positivity
  have hp181 : (181:ℚ)^h ≠ 0 := by positivity
  rw [hprod]
  rw [pow_succ] at hQ
  field_simp [hp.ne',hp2,hp19,hp181]
  <;> linear_combination hQ

private theorem log_one_add_inv {x : ℝ} (hx : 0 < x) :
    Real.log (1+1/x) ≤ 1/x := by
  have t := Real.log_le_sub_one_of_pos (show 0 < 1+1/x by positivity)
  linarith

private theorem log_three :
    Real.log (4/3:ℝ) ≤ (1/12+1/13+1/14+1/15:ℝ) := by
  have h (x : ℝ) (hx : 0<x) : Real.log ((x+1)/x) ≤ 1/x := by
    convert log_one_add_inv hx using 2 <;> field_simp
  have e : (4/3:ℝ) = ((13/12)*(14/13))*((15/14)*(16/15)) := by norm_num
  rw [e,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  linarith [h 12 (by norm_num),h 13 (by norm_num),h 14 (by norm_num),h 15 (by norm_num)]

private theorem provenParity : nonresidueFiniteness := by
  intro k h hk hh
  refine ⟨16,fun a ha hres S hp hb => ?_⟩
  by_contra! hab
  classical
  obtain ⟨I,hIS,h3,hn3,hImass,hId,h3d⟩ := decompose_residue ha hp hb hres
  let F : Finset ℕ := {3} ∪ I
  let G := S \ F
  have Fsub : F⊆S := by
    apply Finset.union_subset
    · exact Finset.singleton_subset_iff.mpr h3
    · exact hIS
  have hdis : Disjoint ({3}:Finset ℕ) I := by simpa using hn3
  have no3 (q : ℕ) (hq : q∈G) : q≠3 := by
    intro he
    have hi := (Finset.mem_sdiff.mp hq).2
    exact hi (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton.mpr he)))
  have noI (q : ℕ) (hq : q∈G) : q∉I := by
    intro hm
    have hi := (Finset.mem_sdiff.mp hq).2
    exact hi (Finset.mem_union.mpr (Or.inr hm))
  have hgood (p : ℕ) (hg : p∈G) : p.Prime ∧ p%3=1 ∧ p≠19 ∧ p≠181 := by
    have hs := (Finset.mem_sdiff.mp hg).1
    obtain ⟨pp,hp2,h19,h181⟩ := hp p hs
    refine ⟨pp,?_,h19,h181⟩
    have hn0 : p%3≠0 := by
      intro zz
      exact no3 p hg ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp
        (Nat.dvd_of_mod_eq_zero zz)).symm
    have hn2 : p%3≠2 := by
      intro zz
      exact h3d p hs (noI p hg) (by omega)
    omega
  have hP : ∀ p∈S, p.Prime ∧ p≠2 := fun p h => ⟨(hp p h).1,(hp p h).2.1⟩
  have hsupport : ∀ p, p.Prime → p∣core k h → p∈({19,181}:Finset ℕ) := by
    intro p pp pd
    simpa using core_support pp pd
  obtain ⟨shiftM,_,uniq,_,_,_,_,_⟩ := aux_facts hP hsupport hb
  have source (p : ℕ) (hp : p∈G) (q : ℕ) (pp : q.Prime) (hq2 : q≠2)
      (hd : q∣p+1) : q=19 ∨ q=181 ∨ q∈G := by
    by_cases h : q∈({19,181}:Finset ℕ)
    · simpa [or_assoc] using (Or.inl (by simpa using h : q=19 ∨ q=181) : (q=19 ∨ q=181) ∨ q∈G)
    · have ps := (Finset.mem_sdiff.mp hp).1
      have qm := shiftM q pp hq2 h p ps hd
      refine Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨qm,?_⟩))
      intro hf
      rcases Finset.mem_union.mp hf with hh | hh
      · have he := Finset.mem_singleton.mp hh
        exact h3d p ps (noI p hp) (he ▸ hd)
      · exact hId q hh p ps hd
  have unique (r : ℕ) (hr : r∈G) (p : ℕ) (hp' : p∈G) (q : ℕ) (hq' : q∈G)
      (hdp : r∣p+1) (hdq : r∣q+1) : p=q := by
    have hSr := (Finset.mem_sdiff.mp hr).1
    have hSp := (Finset.mem_sdiff.mp hp').1
    have hSq := (Finset.mem_sdiff.mp hq').1
    obtain ⟨rr,ra,rb,rc⟩ := hp r hSr
    exact uniq r rr ra (by simp [rb,rc]) p hSp q hSq hdp hdq
  have gMassQ := Core19181Refined.good_sum G hgood source unique
  have gMass : (∑ q ∈ G,(1:ℝ)/q)<19/50 := by
    have e : (((∑ q ∈ G,(1:ℚ)/q):ℚ):ℝ) < ((19/50:ℚ):ℝ) := Rat.cast_lt.mpr gMassQ
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using e
  have iMass : (∑ q ∈ I,(1:ℝ)/q)≤1/101 := by
    have e : (((∑ q ∈ I,(1:ℚ)/q):ℚ):ℝ) ≤ ((1/101:ℚ):ℝ) := Rat.cast_le.mpr hImass
    simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using e
  have exactRat := gain_eq hp hb
  have exactR : (1+1/(2:ℝ)^a)*(1+1/(19:ℝ)^k)*(1+1/(181:ℝ)^h) *
      (∏ p ∈ S,(1+1/(p:ℝ))) = 2 := by
    unfold gain at exactRat
    have e := congrArg (fun x : ℚ => (x:ℝ)) exactRat
    simpa only [Rat.cast_mul,Rat.cast_add,Rat.cast_pow,Rat.cast_div,Rat.cast_prod,
      Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using e
  have pp0 (p : ℕ) (h : p∈S) : 0 < (p:ℝ) := by exact_mod_cast (hp p h).1.pos
  have pprod : 0 < (∏ p ∈ S,(1+1/(p:ℝ))) := Finset.prod_pos (fun p h => by positivity [pp0 p h])
  have exactLog := congrArg Real.log exactR
  rw [Real.log_mul (by positivity) pprod.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_prod (s:=S) (f:=fun p : ℕ => 1+1/(p:ℝ))
      (fun p h => (show 0<1+1/(p:ℝ) by positivity [pp0 p h]).ne')] at exactLog
  let cost := fun p : ℕ => Real.log (1+1/(p:ℝ))
  have decomp : (∑ p ∈ G,cost p)+((∑ p ∈ ({3}:Finset ℕ),cost p)+∑ p ∈ I,cost p)
      = ∑ p ∈ S,cost p := by
    rw [← Finset.sum_union hdis]
    exact Finset.sum_sdiff Fsub
  have logG : ∑ p ∈ G,cost p < 19/50 := by
    apply lt_of_le_of_lt _ gMass
    exact Finset.sum_le_sum (fun p hp => log_one_add_inv (pp0 p (Finset.mem_sdiff.mp hp).1))
  have logI : ∑ p ∈ I,cost p ≤ 1/101 := by
    apply le_trans _ iMass
    exact Finset.sum_le_sum (fun p hp => log_one_add_inv (pp0 p (hIS hp)))
  have log3 : ∑ p ∈ ({3}:Finset ℕ),cost p ≤ (1/12+1/13+1/14+1/15:ℝ) := by
    simp only [Finset.sum_singleton,cost,Nat.cast_ofNat]
    convert log_three using 2 <;> norm_num
  have l2 : Real.log (1+1/(2:ℝ)^a) ≤ 1/65536 :=
    (log_one_add_inv (by positivity)).trans (one_div_le_one_div_of_le (by norm_num)
      (by have := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show 16≤a by omega); norm_num at this; exact this))
  have l19 : Real.log (1+1/(19:ℝ)^k) ≤ 1/361 :=
    (log_one_add_inv (by positivity)).trans (one_div_le_one_div_of_le (by norm_num)
      (by have := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤19) hk; norm_num at this; exact this))
  have l181 : Real.log (1+1/(181:ℝ)^h) ≤ 1/32761 :=
    (log_one_add_inv (by positivity)).trans (one_div_le_one_div_of_le (by norm_num)
      (by have := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤181) hh; norm_num at this; exact this))
  change Real.log (1+1/(2:ℝ)^a)+Real.log (1+1/(19:ℝ)^k)+Real.log (1+1/(181:ℝ)^h)+
    (∑ p ∈ S,cost p) = Real.log 2 at exactLog
  rw [← decomp] at exactLog
  have hbig := Real.log_two_gt_d9
  linarith

/-- The group without 3 or 5, when its seed is the smaller factor. -/
def H1 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ∃ B : ℕ, ∀ t d : ℕ,
    5 ∣ seedPlus t → d ∣ core k h → ∀ T : Finset ℕ, good T →
    seedMinus t * comp T = d * ∏ p ∈ T,p → gain T ≤ 5/4 → t ≤ B

/-- The group without 3 or 5, when its seed is the larger factor. -/
def H2 : Prop :=
  ∀ k h : ℕ, 2 ≤ k → 2 ≤ h → ∃ B : ℕ, ∀ t d : ℕ,
    5 ∣ seedMinus t → d ∣ core k h → ∀ T : Finset ℕ, good T →
    seedPlus t * comp T = d * ∏ p ∈ T,p → gain T ≤ 5/4 → t ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7.H2 := by
  intro h1 h2 k h hk hh _
  obtain ⟨B1,hB1⟩ := h1 k h hk hh
  obtain ⟨B2,hB2⟩ := h2 k h hk hh
  obtain ⟨B3,hB3⟩ := provenParity k h hk hh
  refine (Set.finite_Iic (max (4*B1+2) (max (4*B2+2) B3))).subset ?_
  intro a ha
  change 5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧
    S ⊆ Finset.Icc 3 (∏ q ∈ (2^a*core k h).primeFactors,(1+q^(2^a*core k h).factorization q)) ∧
    (∀ p ∈ S,p.Prime ∧ ¬p ∣ 2^a*core k h) ∧
    (∏ q ∈ (2^a*core k h).primeFactors,(1+q^(2^a*core k h).factorization q)) *
    (∏ p ∈ S,(1+p)) = (2*(2^a*core k h))*∏ p ∈ S,p at ha
  obtain ⟨h5,S,_,_,hp,E⟩ := ha
  have hap : 0 < a := by omega
  have hS : oddPrimes S := by
    intro p hps
    have hpp := hp p hps
    refine ⟨hpp.1,?_,?_,?_⟩
    · rintro rfl
      exact hpp.2 ((dvd_pow_self 2 hap.ne').mul_right _)
    · rintro rfl
      exact hpp.2 (((dvd_pow_self 19 (by omega : k≠0)).mul_right ((181:ℕ)^h)).mul_left _)
    · rintro rfl
      exact hpp.2 (((dvd_pow_self 181 (by omega : h≠0)).mul_left ((19:ℕ)^k)).mul_left _)
  have hcn : core k h ≠ 0 := by unfold core; positivity
  rw [Core19181.sigma_power_two_times hap (core_odd k h) hcn,
    core_sigma (by omega : 0<k) (by omega : 0<h)] at E
  have E' : balance k h a S := by
    unfold balance
    rw [show (∏ p ∈ S,(p+1))=(∏ p ∈ S,(1+p)) by apply Finset.prod_congr rfl; intros; omega]
    rw [E,pow_succ]
    ac_rfl
  change a ≤ max (4*B1+2) (max (4*B2+2) B3)
  by_cases hra : a%4=2
  · let t := a/4
    have ht : a=4*t+2 := by dsimp [t]; omega
    have hmass := gain_le_two hS E'
    have hodd := odd_balance hap hS E'
    rw [ht,← seed_prod] at hodd
    have hv : 5 ∣ seedMinus t * seedPlus t := by rw [seed_prod]; exact five_seed t
    rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hv with hm | hp
    · have e : seedPlus t*(seedMinus t*ordCompl[2] (shift k h))*comp S =
          core k h*∏ p ∈ S,p := by
        rw [← hodd]
        ac_rfl
      obtain ⟨T,d,g,hd,hb,hgain⟩ := support_with_five hS (hm.mul_right _) e hmass
      have ht2 := hB2 t d hm hd T g hb hgain
      have ha2 : a ≤ 4*B2+2 := by omega
      exact ha2.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have e : seedMinus t*(seedPlus t*ordCompl[2] (shift k h))*comp S =
          core k h*∏ p ∈ S,p := by
        rw [← hodd]
        ac_rfl
      obtain ⟨T,d,g,hd,hb,hgain⟩ := support_with_five hS (hp.mul_right _) e hmass
      have ht1 := hB1 t d hp hd T g hb hgain
      have ha1 : a ≤ 4*B1+2 := by omega
      exact ha1.trans (le_max_left _ _)
  · exact (hB3 a h5 hra S hS E').trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2

