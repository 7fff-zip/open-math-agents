import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3

/-!
A density increment from low-period discrepancy. On each congruence class the required natural starting offset can discard just its least representative. The discarded points all lie in one initial interval, which gives an alternative progression of step one if its own density is high. The resulting theorem covers every modulus q with 16q ≤ εF and every bounded periodic test, including Fourier characters. The remaining five-term and higher-order problems assume the explicit small-variation condition on all these moduli.

In reduction #62878, @mattdorman established the parent density ceiling and admissible interval. The periodic argument was developed in this lease and first shared in notes #326599 and #326985. @drdedge proved the length-two regime in note #323807.
-/

open Finset
namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R2

def H1 : Prop :=
  ∃ A B ε : ℝ, 1≤A ∧ 1≤B ∧ 0<ε ∧ ε≤1 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2*5^2≤N → S⊆Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 5 → 0<S.card → 2*5*S.card≤(2*5-1)*N →
      let δ := (S.card:ℝ)/N
      let F := Real.exp (A*Real.log (4*(N:ℝ)/S.card)^B)
      F≤N →
      (∀ q : ℕ, 0<q → 16*(q:ℝ)≤ε*F →
        ∑ b ∈ Finset.range q, |(((S.filter (fun x => x%q=b)).card:ℝ)-
          δ*(((Finset.Icc 1 N).filter (fun x => x%q=b)).card:ℝ))| ≤ 3*ε*S.card) →
      ∃ a d M : ℕ, 0<d ∧ 1≤M ∧ (∀ j ∈ Finset.Icc 1 M, a+d*j∈Finset.Icc 1 N) ∧
        (N:ℝ)/F≤M ∧ (1+ε)*δ*M ≤ (((Finset.Icc 1 M).filter (fun j => a+d*j∈S)).card:ℝ)

def H2 : Prop :=
  ∀ k : ℕ, 6≤k → ∃ A B ε : ℝ, 1≤A ∧ 1≤B ∧ 0<ε ∧ ε≤1 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2*k^2≤N → S⊆Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0<S.card → 2*k*S.card≤(2*k-1)*N →
      let δ := (S.card:ℝ)/N
      let F := Real.exp (A*Real.log (4*(N:ℝ)/S.card)^B)
      F≤N →
      (∀ q : ℕ, 0<q → 16*(q:ℝ)≤ε*F →
        ∑ b ∈ Finset.range q, |(((S.filter (fun x => x%q=b)).card:ℝ)-
          δ*(((Finset.Icc 1 N).filter (fun x => x%q=b)).card:ℝ))| ≤ 3*ε*S.card) →
      ∃ a d M : ℕ, 0<d ∧ 1≤M ∧ (∀ j ∈ Finset.Icc 1 M, a+d*j∈Finset.Icc 1 N) ∧
        (N:ℝ)/F≤M ∧ (1+ε)*δ*M ≤ (((Finset.Icc 1 M).filter (fun j => a+d*j∈S)).card:ℝ)

/-- Every point of a residue class except its least representative has a
positive-index representation by the indicated progression. -/
theorem fiber_le {S : Finset ℕ} {N q b : ℕ} (inside : S ⊆ Icc 1 N) (hq : 0<q) :
    ((S.filter (fun x => x%q=b))).card ≤ (((Icc 1 (((N-b)/q : ℕ))).filter (fun j => b+q*j ∈ S))).card+(if b ∈ S then 1 else 0) := by
  have bound : (((S.filter (fun x => x%q=b))).erase b).card ≤ (((Icc 1 (((N-b)/q : ℕ))).filter (fun j => b+q*j ∈ S))).card := by
    apply card_le_card_of_injOn (fun x => x / q)
    · intro x hx
      obtain ⟨ne,mem⟩ := mem_erase.mp hx
      obtain ⟨inS,residue⟩ := mem_filter.mp mem
      have eq : b+q*(x/q)=x := by simpa only [residue] using Nat.mod_add_div x q
      change x/q ∈ ((Icc 1 (((N-b)/q : ℕ))).filter (fun j => b+q*j ∈ S))
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩
      · by_contra! zero
        change x/q<1 at zero
        have dz : x/q=0 := Nat.lt_one_iff.mp zero
        simp only [dz,Nat.mul_zero,Nat.add_zero] at eq
        exact ne eq.symm
      · apply (Nat.le_div_iff_mul_le hq).mpr
        have xn := (mem_Icc.mp (inside inS)).2
        change (x/q)*q≤N-b
        rw [Nat.mul_comm]
        omega
      · rw [eq]
        exact inS
    · intro x hx y hy same
      have rx := (mem_filter.mp (mem_erase.mp hx).2).2
      have ry := (mem_filter.mp (mem_erase.mp hy).2).2
      change x/q=y/q at same
      calc x = b+q*(x/q) := by simpa only [rx] using (Nat.mod_add_div x q).symm
           _ = b+q*(y/q) := by rw [same]
           _ = y := by simpa only [ry] using Nat.mod_add_div y q
  by_cases contains : b ∈ (S.filter (fun x => x%q=b))
  · rw [card_erase_of_mem contains] at bound
    rw [if_pos (mem_filter.mp contains).1]
    omega
  · rw [erase_eq_of_notMem contains] at bound
    exact bound.trans (Nat.le_add_right _ _)

/-- Each of the indexed points lies in the desired interval. -/
theorem inside_progression {N q b j : ℕ} (hq : 0<q) (hb : b≤N)
    (hj : j ∈ Icc 1 (((N-b)/q : ℕ))) : b+q*j ∈ Icc 1 N := by
  obtain ⟨positive,upper⟩ := mem_Icc.mp hj
  have upper' := (Nat.le_div_iff_mul_le hq).mp upper
  rw [Nat.mul_comm] at upper'
  exact mem_Icc.mpr ⟨by nlinarith, by omega⟩

theorem length_le_fiber {N q b : ℕ} (hq : 0<q) (hb : b<q) (hN : b≤N) :
    ((N-b)/q : ℕ) ≤ (((Icc 1 N).filter (fun x => x%q=b))).card := by
  have h : (Icc 1 (((N-b)/q : ℕ))).card ≤ (((Icc 1 N).filter (fun x => x%q=b))).card := by
    apply card_le_card_of_injOn (fun j => b+q*j)
    · intro j hj
      exact mem_filter.mpr ⟨inside_progression hq hN hj, by simp [Nat.add_mod,Nat.mod_eq_of_lt hb]⟩
    · intro i _ j _ eq
      change b+q*i=b+q*j at eq
      exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel eq)
  simpa using h

/-- The loss from the two boundary intervals costs at most a constant in
progression length. -/
theorem long {N q b : ℕ} {F : ℝ} (hq : 0<q) (hb : b<q) (hN : 3*q≤N)
    (scale : 3*(q:ℝ)≤F) : 1 ≤ ((N-b)/q : ℕ) ∧ (N:ℝ)/F ≤ ((N-b)/q : ℕ) := by
  let M := ((N-b)/q : ℕ)
  have qle : q ≤ N-b := by omega
  have pos : 1 ≤ M := (Nat.le_div_iff_mul_le hq).mpr (by simpa using qle)
  have rem := Nat.mod_lt (N-b) hq
  have eq := Nat.mod_add_div (N-b) q
  change (N-b)%q+q*M=N-b at eq
  have one : N ≤ q*M+2*q := by omega
  have two : q*M+2*q ≤ 3*q*M := by nlinarith [Nat.mul_le_mul_left q pos]
  have natle := one.trans two
  have fq : (0:ℝ)<q := by exact_mod_cast hq
  have freal : 0<F := by linarith
  refine ⟨pos,(div_le_iff₀ freal).mpr ?_⟩
  calc (N:ℝ) ≤ 3*(q:ℝ)*(M:ℝ) := by exact_mod_cast natle
    _ ≤ F*M := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

/-- If a union of residue classes has excess mass beyond the entire
first-period loss, one class witnesses the required progression. -/
theorem periodic_increment {N q : ℕ} {F t : ℝ} {S R : Finset ℕ}
    (inside : S ⊆ Icc 1 N) (hq : 0<q) (hN : 3*q≤N) (scale : 3*(q:ℝ)≤F)
    (pos : 0≤t) (classes : R ⊆ range q)
    (discrepancy : t * ((((Icc 1 N).filter (fun x => x%q∈R))).card:ℝ) + (R ∩ S).card < ((S.filter (fun x => x%q∈R))).card) :
    ∃ b ∈ R, ∃ M : ℕ, 1≤M ∧ (∀ j ∈ Icc 1 M, b+q*j ∈ Icc 1 N) ∧
      (N:ℝ)/F ≤ M ∧ t*M ≤ (((Icc 1 M).filter (fun j => b+q*j ∈ S))).card := by
  classical
  by_contra! none
  have localbound (b : ℕ) (hb : b ∈ R) :
      (((S.filter (fun x => x%q=b))).card:ℝ) ≤ t*((((Icc 1 N).filter (fun x => x%q=b))).card:ℝ)+(if b∈S then 1 else 0) := by
    have bq := mem_range.mp (classes hb)
    have bn : b≤N := by omega
    obtain ⟨mpos,mlong⟩ := long hq bq hN scale
    have lim := none b hb (((N-b)/q : ℕ)) mpos (fun _ hj => inside_progression hq bn hj) mlong
    have fiberbound : (((S.filter (fun x => x%q=b))).card:ℝ) ≤ (((Icc 1 (((N-b)/q : ℕ))).filter (fun j => b+q*j ∈ S))).card + (if b∈S then 1 else 0) := by
      by_cases hs : b∈S <;> simp only [hs,reduceIte,add_zero] <;>
        have a := fiber_le (q:=q) (b:=b) inside hq <;> simp only [hs,reduceIte,add_zero] at a <;> exact_mod_cast a
    have lengths : (((N-b)/q : ℕ):ℝ) ≤ (((Icc 1 N).filter (fun x => x%q=b))).card := by exact_mod_cast length_le_fiber hq bq bn
    linarith [mul_le_mul_of_nonneg_left lengths pos]
  have total := sum_le_sum localbound
  have decom (T : Finset ℕ) : (∑ b ∈ R,(((T.filter (fun x => x%q=b))).card:ℝ)) = (((T.filter (fun x => x%q∈R))).card:ℝ) := by
    exact_mod_cast sum_card_fiberwise_eq_card_filter T R (fun x => x%q)
  rw [decom S,sum_add_distrib,←mul_sum,decom (Icc 1 N)] at total
  have hcount : (∑ b ∈ R, (if b∈S then (1:ℝ) else 0)) = ((R ∩ S).card:ℝ) := by
    rw [←sum_filter,filter_mem_eq_inter]
    simp
  rw [hcount] at total
  linarith


/-- A signed discrepancy of mass zero has twice its positive mass as its
absolute variation. -/
private theorem absolute_sum {ι : Type*} {T : Finset ι} (g : ι → ℝ)
    (zero : ∑ b ∈ T,g b = 0) :
    ∑ b ∈ T, |g b| = 2 * ∑ b ∈ T.filter (fun b => 0 < g b), g b := by
  classical
  have absolute := sum_filter_add_sum_filter_not T (fun b => 0 < g b) (fun b => |g b|)
  have signed := sum_filter_add_sum_filter_not T (fun b => 0 < g b) g
  have positive : (∑ b ∈ T.filter (fun b => 0 < g b), |g b|) = ∑ b ∈ T.filter (fun b => 0 < g b), g b := by
    apply sum_congr rfl
    intro b hb
    exact abs_of_pos (mem_filter.mp hb).2
  have negative : (∑ b ∈ T.filter (fun b => ¬ 0 < g b), |g b|) = -∑ b ∈ T.filter (fun b => ¬ 0 < g b), g b := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro b hb
    exact abs_of_nonpos (le_of_not_gt (mem_filter.mp hb).2)
  rw [positive,negative] at absolute
  linarith

theorem variation_increment_or_prefix {N q H : ℕ} {F ε : ℝ} {S : Finset ℕ}
    (inside : S ⊆ Icc 1 N) (hq : 0<q) (hN : 3*q≤N) (scale : 3*(q:ℝ)≤F) (eps : 0≤ε)
    (head : q≤H) (top : H≤N) (headsize : (N:ℝ)/F≤H)
    (large : 2*(ε*S.card+(1+ε)*((S.card:ℝ)/N)*H)<(∑ b ∈ range q, |(((S.filter (fun x => x%q=b))).card:ℝ) - ((S.card:ℝ)/N)*(((Icc 1 N).filter (fun x => x%q=b))).card|)) :
    ∃ b d M : ℕ, (d=1 ∨ d=q) ∧ 0<d ∧ 1≤M ∧ (∀ j ∈ Icc 1 M,b+d*j ∈ Icc 1 N) ∧
      (N:ℝ)/F ≤ M ∧ (1+ε)*((S.card:ℝ)/N)*M ≤ (((Icc 1 M).filter (fun j => b+d*j ∈ S))).card := by
  classical
  let I := Icc 1 N
  let δ := (S.card:ℝ)/N
  let g := fun b => (((S.filter (fun x => x%q=b))).card:ℝ)-δ*((I.filter (fun x => x%q=b))).card
  let R := (range q).filter (fun b => 0 < g b)
  have mass (T : Finset ℕ) (B : Finset ℕ) : (∑ b ∈ B,(((T.filter (fun x => x%q=b))).card:ℝ)) = (((T.filter (fun x => x%q∈B))).card:ℝ) := by
    exact_mod_cast sum_card_fiberwise_eq_card_filter T B (fun x => x%q)
  have all (T : Finset ℕ) : (T.filter (fun x => x%q∈(range q))) = T := by
    apply filter_true_of_mem
    intro x _
    exact mem_range.mpr (Nat.mod_lt x hq)
  have countI : I.card=N := by simp [I]
  have npos : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have density_nonneg : 0≤δ := div_nonneg (Nat.cast_nonneg _) npos.le
  have dn : δ * (N:ℝ) = S.card := div_mul_cancel₀ _ npos.ne'
  have zero : ∑ b ∈ range q,g b = 0 := by
    dsimp only [g]
    rw [sum_sub_distrib,←mul_sum,mass,mass,all,all,countI,dn,sub_self]
  have total : (∑ b ∈ range q, |(((S.filter (fun x => x%q=b))).card:ℝ) - ((S.card:ℝ)/N)*(((Icc 1 N).filter (fun x => x%q=b))).card|) = 2 * ((((S.filter (fun x => x%q∈R))).card:ℝ) - δ*((I.filter (fun x => x%q∈R))).card) := by
    change (∑ b ∈ range q,|g b|) = _
    rw [absolute_sum g zero]
    change 2*(∑ b ∈ R, ((((S.filter (fun x => x%q=b))).card:ℝ)-δ*((I.filter (fun x => x%q=b))).card)) = _
    rw [sum_sub_distrib,←mul_sum,mass,mass]
  have rsub : R ⊆ range q := filter_subset _ _
  let headset := (Icc 1 H).filter (fun x => x∈S)
  by_cases heavy : (1+ε)*δ*(H:ℝ) ≤ headset.card
  · refine ⟨0,1,H,Or.inl rfl,by decide,by omega,?_,headsize,?_⟩
    · intro j hj
      obtain ⟨l,u⟩ := mem_Icc.mp hj
      simpa using mem_Icc.mpr (show 1≤j ∧ j≤N from ⟨l,u.trans top⟩)
    · simpa only [zero_add,one_mul,headset] using heavy
  have subhead : R∩S ⊆ headset := by
    intro b hb
    obtain ⟨br,bs⟩ := mem_inter.mp hb
    have bq := mem_range.mp (rsub br)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (inside bs)).1,by omega⟩,bs⟩
  have headle : ((R∩S).card:ℝ) ≤ (headset.card:ℝ) := by exact_mod_cast card_le_card subhead
  have headlt := lt_of_not_ge heavy
  have ile : (((I.filter (fun x => x%q∈R))).card:ℝ) ≤ N := by
    exact_mod_cast ((card_le_card (filter_subset _ I)).trans countI.le)
  have dM := mul_le_mul_of_nonneg_left ile density_nonneg
  rw [dn] at dM
  have epsM := mul_le_mul_of_nonneg_left dM eps
  rw [total] at large
  have trigger : (1+ε)*δ*(((I.filter (fun x => x%q∈R))).card:ℝ)+(R∩S).card < ((S.filter (fun x => x%q∈R))).card := by nlinarith
  obtain ⟨b,hb,M,hm,jobs,size,gain⟩ := periodic_increment inside hq hN scale
    (mul_nonneg (by linarith : 0≤1+ε) density_nonneg) rsub trigger
  exact ⟨b,q,M,Or.inr rfl,hq,hm,jobs,size,gain⟩


/-- At every modulus up to εF/16, the first-period loss is absorbed by a
second test on the initial interval. A total-variation excess of three
times the desired relative increment consequently supplies a long
progression of step either one or q. -/
theorem scale_increment {N q : ℕ} {F ε : ℝ} {S : Finset ℕ}
    (inside : S ⊆ Icc 1 N) (hq : 0<q) (eps : 0<ε) (eps1 : ε≤1)
    (regime : F≤N) (short : 16*(q:ℝ)≤ε*F)
    (large : 3*ε*S.card<(∑ b ∈ range q, |(((S.filter (fun x => x%q=b))).card:ℝ) - ((S.card:ℝ)/N)*(((Icc 1 N).filter (fun x => x%q=b))).card|)) :
    ∃ b d M : ℕ, (d=1 ∨ d=q) ∧ 0<d ∧ 1≤M ∧ (∀ j ∈ Icc 1 M,b+d*j ∈ Icc 1 N) ∧
      (N:ℝ)/F ≤ M ∧ (1+ε)*((S.card:ℝ)/N)*M ≤ (((Icc 1 M).filter (fun j => b+d*j ∈ S))).card := by
  have qreal : (1:ℝ)≤q := by exact_mod_cast hq
  have ef : 16≤ε*F := by linarith
  have fpos : 0<F := by by_contra! non; nlinarith [mul_nonpos_of_nonneg_of_nonpos eps.le non]
  have npos : (0:ℝ)<N := fpos.trans_le regime
  have mulsmall : ε*F≤F := by simpa using mul_le_mul_of_nonneg_right eps1 fpos.le
  have en : ε*F≤ε*N := mul_le_mul_of_nonneg_left regime eps.le
  have scale : 3*(q:ℝ)≤F := by linarith
  have qn : 3*q≤N := by exact_mod_cast scale.trans regime
  have bound : (N:ℝ)/F ≤ ε*N/16 := by
    apply (div_le_iff₀ fpos).mpr
    nlinarith [mul_le_mul_of_nonneg_right ef npos.le]
  let H := max q ⌈(N:ℝ)/F⌉₊
  have ceilbound := Nat.ceil_lt_add_one (div_nonneg npos.le fpos.le)
  have cap : (H:ℝ)≤ ε*N/8 := by
    dsimp only [H]
    rw [Nat.cast_max]
    apply max_le <;> linarith
  have hn : H≤N := by
    exact_mod_cast (show (H:ℝ)≤(N:ℝ) by nlinarith [mul_le_mul_of_nonneg_right eps1 npos.le])
  have size : (N:ℝ)/F≤H := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right q ⌈(N:ℝ)/F⌉₊))
  let δ := (S.card:ℝ)/N
  have dpos : 0≤δ := div_nonneg (Nat.cast_nonneg _) npos.le
  have dn : δ*N=S.card := div_mul_cancel₀ _ npos.ne'
  have head_bound : (1+ε)*δ*H ≤ ε*S.card/4 := by
    have one : (1+ε)*(H:ℝ) ≤ 2*(H:ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have ht : (1+ε)*(H:ℝ) ≤ ε*N/4 := by linarith
    have bound' := mul_le_mul_of_nonneg_right ht dpos
    nlinarith [congrArg (fun x : ℝ => ε*x) dn]
  apply variation_increment_or_prefix inside hq qn scale eps.le (le_max_left _ _) hn size
  change 2*(ε*(S.card:ℝ)+(1+ε)*δ*H) < (∑ b ∈ range q, |(((S.filter (fun x => x%q=b))).card:ℝ) - ((S.card:ℝ)/N)*(((Icc 1 N).filter (fun x => x%q=b))).card|)
  nlinarith [mul_nonneg eps.le (Nat.cast_nonneg S.card : (0:ℝ)≤S.card)]

/-- In particular, this detection works for complex Fourier characters and
for all bounded complex periodic tests, without needing to select a phase. -/
theorem norm_periodic_test_le {N q : ℕ} (S : Finset ℕ) (w : ℕ → ℂ)
    (bounded : ∀ b ∈ range q, ‖w b‖≤1) :
    ‖∑ b ∈ range q, (((((S.filter (fun x => x%q=b))).card:ℝ)-((S.card:ℝ)/N)*(((Icc 1 N).filter (fun x => x%q=b))).card:ℝ):ℂ)*w b‖ ≤
      (∑ b ∈ range q, |(((S.filter (fun x => x%q=b))).card:ℝ) - ((S.card:ℝ)/N)*(((Icc 1 N).filter (fun x => x%q=b))).card|) := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro b hb
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (bounded b hb) (abs_nonneg _)).trans_eq (mul_one _)


theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3.H2 := by
  intro first higher
  have all : ∀ k : ℕ, 5≤k → ∃ A B ε : ℝ, 1≤A ∧ 1≤B ∧ 0<ε ∧ ε≤1 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2*k^2≤N → S⊆Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree k → 0<S.card → 2*k*S.card≤(2*k-1)*N →
      let δ := (S.card:ℝ)/N
      let F := Real.exp (A*Real.log (4*(N:ℝ)/S.card)^B)
      F≤N →
      (∀ q : ℕ, 0<q → 16*(q:ℝ)≤ε*F →
        ∑ b ∈ Finset.range q, |(((S.filter (fun x => x%q=b)).card:ℝ)-
          δ*(((Finset.Icc 1 N).filter (fun x => x%q=b)).card:ℝ))| ≤ 3*ε*S.card) →
      ∃ a d M : ℕ, 0<d ∧ 1≤M ∧ (∀ j ∈ Finset.Icc 1 M, a+d*j∈Finset.Icc 1 N) ∧
        (N:ℝ)/F≤M ∧ (1+ε)*δ*M ≤ (((Finset.Icc 1 M).filter (fun j => a+d*j∈S)).card:ℝ) := by
    intro k hk
    by_cases five : k=5
    · subst k
      exact first
    · exact higher k (by omega)
  intro k hk
  obtain ⟨A,B,ε,hA,hB,he,he1,core⟩ := all k hk
  refine ⟨A,B,ε,hA,hB,he,?_⟩
  intro N S size inside free positive ceiling regime
  let F := Real.exp (A*Real.log (4*(N:ℝ)/S.card)^B)
  by_cases modest : ∀ q : ℕ, 0<q → 16*(q:ℝ)≤ε*F → (∑ b ∈ range q, |(((S.filter (fun x => x%q=b))).card:ℝ) - ((S.card:ℝ)/N)*(((Icc 1 N).filter (fun x => x%q=b))).card|) ≤ 3*ε*S.card
  · exact core N S size inside free positive ceiling regime modest
  · push_neg at modest
    obtain ⟨q,hq,short,large⟩ := modest
    obtain ⟨a,d,M,_,hd,hm,points,longer,gain⟩ := scale_increment inside hq he he1 regime short large
    exact ⟨a,d,M,hd,hm,points,longer,gain⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R2
