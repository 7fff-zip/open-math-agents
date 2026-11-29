import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1

/-! Exclusion certificates for the six small 257-companion allocations. -/

section
/-
# Two fixed small allocations in the 607 residual equations

For the eight allocations of the 607 case of #53043.H3, the pairs
`(186,(5,31))` and `(312,(10,607))` contradict the two exact source
equations. The theorem is
`OMA.Weight257.SmallExclusions607.no_fixed_186_312`.

At 186 the binary source contains 31. The forced-prime certificate for
the seven given primes implies that either 3967 or 4111 is present.
The mass limits leave only 4111 on the binary side. The finite
certificate above 124715 closes that source. At 312 the companion
contains 7, 31 and 223. Its two possible assignments of 8191 are
excluded by the corresponding finite forest bounds.

The proof uses the public forest and certificate work at
`RGerhardt-Pressmind/open-math-agents`, in particular
`Weight257CompanionRecords.lean` (70c1149ff5d470243277f6c470a46a7f4aa5be10),
`Weight257No186.lean` (5ba1910a886f253f0a7c44f64e774b3173e7aa9d) and
`Weight257Index391.lean` (77d299e172ded521493839ea8761d8b1226956f3).
The prime-path estimates used there build on the accepted Erdős 1052
reductions and Graham's method for unitary perfect numbers.
-/

section

namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤ w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

private theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤ p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤ deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

private theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤ x) (h1 : x<1) (hm : ∀k∈s,m≤ k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤ z.1 ∧ L≤ z.2) :
    ∑ z∈s, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) ≤
      2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hA := sum_powers A K (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).1)
  have hB := sum_powers B L (x:=(1/257:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).2)
  have sub : s ⊆ A ×ˢ B := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z∈A ×ˢ B, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 2*((∑ k∈A,(1/2:ℚ)^k)*(∑ l∈B,(1/257:ℚ)^l)) := by
      rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (sum_nonneg (fun i _ => by positivity)) (by positivity)

private theorem mixed_repr {p k l : ℕ} (h : p+1=2^k*257^l) :
    deficit p = 2*((1/2:ℚ)^k*(1/257:ℚ)^l) := by
  have e : (p:ℚ)+1=(2:ℚ)^k*(257:ℚ)^l := by exact_mod_cast h
  rw [deficit,e]
  simp [div_eq_mul_inv,mul_comm]

/- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤ k ∧ L≤ l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let represents (p : ℕ) (z : ℕ×ℕ) : Prop := p∈s → K≤ z.1 ∧ L≤ z.2 ∧ p+1=2^z.1*257^z.2
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, represents p z := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,e⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,e⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq eqf
    have a := (hf p hp).2.2
    have b := (hf q hq).2.2
    rw [eqf,b.symm] at a
    omega
  have terms : ∑ p∈s, deficit p = ∑ z∈s.image f, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => mixed_repr (hf p hp).2.2
  rw [terms]
  exact rectangle_mass (s.image f) K L (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨(hf p hp).1,(hf p hp).2.1⟩)

/- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0< D) (hm : 0< M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤ p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  let represents (p : ℕ) (k : ℕ) : Prop := p∈s → p+1=2^k*D
  have ex (p : ℕ) : ∃ k : ℕ, represents p k := by
    by_cases hs : p∈s
    · obtain ⟨k,hk⟩ := repr p hs
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq hh
    have ep := hf p hp
    rw [hh,← hf q hq] at ep
    omega
  let A := s.image f
  have nonempty : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image f
  let k0 := A.min' nonempty
  have k0mem : k0∈A := A.min'_mem nonempty
  obtain ⟨p0,p0m,p0e⟩ := mem_image.mp k0mem
  have max_val : M ≤ 2^k0*D := by
    rw [← p0e, ← hf p0 p0m]
    exact large p0 p0m
  have maxQ : (M:ℚ) ≤ (2:ℚ)^k0*D := by exact_mod_cast max_val
  have sumA := sum_powers A k0 (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (fun k hk => A.min'_le k hk)
  have conv : (∑ p∈s,deficit p) = 2/(D:ℚ)*(∑ k∈A,(1/2:ℚ)^k) := by
    rw [mul_sum,sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p*(D:ℚ) := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = _ := conv
    _ ≤ 2/(D:ℚ)*((1/2:ℚ)^k0/(1-1/2)) := mul_le_mul_of_nonneg_left sumA (by positivity)
    _ = 4/((2:ℚ)^k0*D) := by
      rw [div_pow,one_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) maxQ

/- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0< M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤ k ∧ 1≤ l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤ p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  let represents (p : ℕ) (z : ℕ×ℕ) : Prop := p∈s → 1≤ z.1 ∧ 1≤ z.2 ∧ p+1=2^z.1*257^z.2
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, represents p z := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤ L
  have sub : u⊆s := filter_subset _ _
  have small_l (p : ℕ) (hp : p∈u) : (f p).2 ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf p (sub hp)).2.1, (mem_filter.mp hp).2⟩
  have small : ∑ p∈u,deficit p ≤ (L:ℚ)*(4/(M:ℚ)) := by
    rw [← sum_fiberwise_of_maps_to small_l deficit]
    calc
      _ ≤ ∑ _l∈Icc 1 L, (4/(M:ℚ)) := by
        apply sum_le_sum
        intro l _
        apply layer_threshold _ (D:=257^l) (by positivity) hm
        · intro p hp
          obtain ⟨pu,eq⟩ := mem_filter.mp hp
          exact ⟨(f p).1,by simpa only [← eq] using (hf p (sub pu)).2.2⟩
        · exact fun p hp => large p (sub (mem_filter.mp hp).1)
      _ = _ := by simp
  have extra := mixed_sum_from (s\u) 1 (L+1) (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    have e := hf p hs
    exact ⟨(f p).1,(f p).2,e.1,by
      by_contra! short
      exact hu (mem_filter.mpr ⟨hs,by omega⟩),e.2.2⟩)
  have cutQ : (M:ℚ)≤(257:ℚ)^(L+1) := by exact_mod_cast cut
  have high : ∑ p∈s\u, deficit p ≤ 3/(M:ℚ) := calc
    _ ≤ _ := extra
    _ = (257/128:ℚ)/(257:ℚ)^(L+1) := by
      rw [show (1/257:ℚ)^(L+1)=1/(257:ℚ)^(L+1) by rw [div_pow,one_pow]]
      norm_num
      ring
    _ ≤ 3/(257:ℚ)^(L+1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) cutQ
  have total := sum_sdiff sub (f:=deficit)
  calc
    ∑ p∈s,deficit p = (∑ p∈u,deficit p)+(∑ p∈s\u,deficit p) := by linarith
    _ ≤ (L:ℚ)*(4/M)+3/M := add_le_add small high
    _ = _ := by ring

/- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0< M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤ p)
    (large : ∀p∈s,M≤ p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤ k ∧ 1≤ l ∧ p+1=2^k*257^l)) :
    ∏ p∈s,beta p ≤ (M:ℚ)/((M:ℚ)-4*(L:ℚ)-7) := by
  classical
  let u := s.filter fun p => ∃k : ℕ, p+1=2^k
  have sub : u⊆s := filter_subset _ _
  have pure := layer_threshold u (D:=1) (by decide) hm (by
    intro p hp
    obtain ⟨k,e⟩ := (mem_filter.mp hp).2
    exact ⟨k,by simpa using e⟩) (fun p hp => large p (sub hp))
  have mixed := mixed_threshold (s\u) hm cut (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    rcases repr p hs with yes|yes
    · exact (hu (mem_filter.mpr ⟨hs,yes⟩)).elim
    · exact yes) (fun p hp => large p (mem_sdiff.mp hp).1)
  have eqn := sum_sdiff sub (f:=deficit)
  have w : (4:ℚ)*L+7< M := by exact_mod_cast room
  have pos : (0:ℚ)< M := by exact_mod_cast hm
  have mass : ∑ p∈s,deficit p ≤ (4*(L:ℚ)+7)/(M:ℚ) := by
    rw [show (4*(L:ℚ)+7)/(M:ℚ) = (4*(L:ℚ)+3)/M+4/M by ring]
    rw [← eqn]
    exact add_le_add mixed pure
  have r := product_bound s low (b:=(4*(L:ℚ)+7)/(M:ℚ)) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w) mass
  refine r.trans_eq ?_
  have den : (M:ℚ)-4*(L:ℚ)-7 ≠ 0 := by linarith
  have den' : 1-((4:ℚ)*L+7)/M ≠ 0 := sub_ne_zero.mpr (ne_of_gt (a:=1) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w))
  apply (div_eq_div_iff den' den).mpr
  field_simp [pos.ne']
  ring

end OMA.Weight257Roots

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
def W : List (ℕ × ℚ) → ℕ → ℚ
  | [],p => B p
  | x::xs,p => if x.1=p then x.2 else W xs p

theorem W_bounds {t : List (ℕ × ℚ)} (ok : t.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true)
    {p : ℕ} (hp : 2≤ p) : A p≤ W t p ∧ W t p≤ B p := by
  induction t with
  | nil => exact ⟨one_add_le_B hp,le_rfl⟩
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨v,vs⟩ := ok
    by_cases h : x.1=p
    · rw [W,if_pos h,←h]
      exact of_decide_eq_true v
    · simpa [W,h] using ih vs

theorem W_key {t : List (ℕ × ℚ)} {p : ℕ} (h : W t p≠B p) : p∈t.map Prod.fst := by
  induction t with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    by_cases e : x.1=p
    · exact List.mem_cons.mpr (Or.inl e.symm)
    · exact List.mem_cons.mpr (Or.inr (ih (by simpa [W,e] using h)))

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime
  outside : 257∉P
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∣ q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣ p+1
  three : ∀{p}, p∈P → 3∣ p+1 → p=5
  light : ∀ S ⊆ P, (∏p∈S,A p)<2

structure Known (P : Finset ℕ) (yes no : List ℕ) : Prop where
  r : Rules P
  has : ∀ p∈yes,p∈P
  lacks : ∀ p∈no,p∉P

set_option maxRecDepth 3000 in
theorem buildRules {a e : ℕ} {P : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2)
    (no257 : 257∉P) (h5 : 5∈P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : Rules P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts pr hK bal
  refine ⟨fun p hp => (pr p hp).1,no257,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simpa using h257) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simpa using h257) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simpa using h257) p hp,
    fun {p} hp hd => u 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide),?_⟩
  intro S hS
  have hpos : 0<(∏p∈P,(p:ℚ)) := Finset.prod_pos fun p hp => by exact_mod_cast (pr p hp).1.pos
  have eq : (∏p∈P,A p) = (∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : (0:ℚ)< p := by exact_mod_cast (pr p hp).1.pos
    unfold A
    field_simp
  have cast := congrArg (Nat.cast : ℕ → ℚ) bal
  push_cast at cast
  rw [pow_succ] at cast
  have hprod : 0<(∏p∈P,((p:ℚ)+1)) := Finset.prod_pos fun p hp => by positivity
  have low : (∏p∈P,A p)<2 := by
    rw [eq,div_lt_iff₀ hpos]
    by_contra! h
    have hmul := mul_le_mul_of_nonneg_left h (show (0:ℚ)≤2^a*257^e by positivity)
    nlinarith only [cast,hmul,hprod,mul_pos (by positivity : (0:ℚ)<2^a) hprod,
      mul_pos (by positivity : (0:ℚ)<257^e) hprod]
  exact lt_of_le_of_lt (Finset.prod_le_prod_of_subset_of_one_le hS
    (fun i _ => by unfold A; positivity) (fun i _ _ => le_add_of_nonneg_right (by positivity))) low

def optionOK (c k d : ℕ) (xs : List ℕ) : Prop :=
  let p := c*k-1
  p∈xs ∨ p≤1 ∨ (p≠5 ∧ 3∣ p+1) ∨ (1< d ∧ d< p ∧ d∣ p) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d∣ p+1 ∧ d< c)
instance (c k d : ℕ) (xs : List ℕ) : Decidable (optionOK c k d xs) := by
  unfold optionOK
  infer_instance

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs hints : List ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣ p+1 → c≤ d)
    (far : p+1< c*K) (pos : 0< c)
    (checked : (List.range K).all (fun k => decide (optionOK c k (hints[k]?.getD 1) xs))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k< K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  have v := of_decide_eq_true (List.all_eq_true.mp checked k (List.mem_range.mpr h))
  have shift : c*k-1=p := by omega
  unfold optionOK at v
  simp only [shift] at v
  rcases v with hv|low|⟨not5,h3⟩|⟨d1,dp,dv⟩|⟨pr,n2,n257,dv,lt⟩
  · exact hv
  · have := (r.prime p hp).two_le; omega
  · exact (not5 (r.three hp h3)).elim
  · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with u|u <;> omega
  · exact (Nat.not_lt_of_ge (least _ pr n2 (by simpa using n257) dv) lt).elim

def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071}

private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 3,1 => 3
  | 4,0 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 7,1 => 3
  | 8,0 => 3
  | 8,1 => 11
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 12,0 => 3
  | 14,0 => 3
  | 15,0 => 7
  | 16,0 => 3
  | 18,0 => 3
  | _, _ => 1

set_option maxRecDepth 3000 in
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<262144)
    (leaf : ∀ c, c.Prime → c≠2 → c∣ q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<20 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<3 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 20, ∀ j : Fin 3, let n := 2^k.val*257^j.val-1
      n<262144 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1< rootDiv k j ∧ rootDiv k j< n ∧ rootDiv k j∣ n) ∨ 3∣ n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 3000 in
theorem cap {a e : ℕ} {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (ha : 32≤ a) (he : 32≤ e)
    (balance : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤ w p ∧ w p≤ B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) → w c≠B c → A c*w p≤ w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤ w p) :
    (2:ℚ)≤ (4294967297/4294967296)^2*(∏p∈R,w p)*(262144/262129) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c∈({257}:Finset ℕ) := prime_dvd_prime_pow (by decide)
  obtain ⟨L,sub,leaf,ineq⟩ := master_gen pr hK (by positivity) balance w bounds steps
  let U := L.filter (fun p => p<262144)
  let V := L.filter (fun p => ¬p<262144)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤ w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (262144/262129:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=262144) (L:=2) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have fac : (1+1/(2:ℚ)^a)*(((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ)^2 := by
    have x : (4294967296:ℚ)≤2^a := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have y : (4294967296:ℚ)≤257^e := by
      calc (4294967296:ℚ) ≤ 257^32 := by norm_num
           _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
    have w₁ : (1:ℚ)/2^a≤1/4294967296 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have w₂ : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) ≤ (4294967297/4294967296:ℚ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [pow_two]
    exact mul_le_mul (by linarith) w₂ (by positivity) (by norm_num)
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  refine ineq.trans ?_
  rw [mul_assoc ((4294967297/4294967296:ℚ)^2)]
  exact mul_le_mul fac (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)
    (mul_nonneg (Finset.prod_nonneg fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1))
      (Finset.prod_nonneg fun p hp => wpos p (vp p hp))) (by positivity)

end OMA.Weight257Strong

namespace OMA.Weight257ProofTable
open Finset OMA.Weight257Strong

abbrev PrimeEdge (c p : ℕ) := c.Prime ∧ c≠2 ∧ c≠257 ∧ c∣ p+1

theorem threeOut {P : Finset ℕ} (r : Rules P) {p : ℕ}
    (h : 3∣ p+1 ∧ p≠5) : p∉P :=
  fun hp => h.2 (r.three hp h.1)

theorem childOut {P : Finset ℕ} (r : Rules P) {p c : ℕ}
    (e : PrimeEdge c p) (absent : c∉P) : p∉P :=
  fun hp => absent (r.child hp e.1 e.2.1 e.2.2.1 e.2.2.2)

theorem squareOut {P : Finset ℕ} (r : Rules P) {p c : ℕ}
    (h : c.Prime ∧ c≠2 ∧ c≠257 ∧ c*c∣ p+1) : p∉P :=
  fun hp => r.square hp h.1 h.2.1 h.2.2.1 h.2.2.2

theorem sameOut {P : Finset ℕ} (r : Rules P) {p q c : ℕ} (known : q∈P)
    (h : PrimeEdge c p ∧ c∣ q+1 ∧ p≠q) : p∉P :=
  fun hp => h.2.2 (r.same hp known h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2.1)

theorem heavyOut {P : Finset ℕ} {yes no : List ℕ} (h : Known P yes no)
    (p : ℕ) (small : List ℕ)
    (contains : small.all (fun q => decide (q=p ∨ q∈yes))=true)
    (heavy : 2 ≤ ∏q∈small.toFinset,A q) : p∉P := by
  intro hp
  apply (not_le_of_gt (h.r.light _ ?_)) heavy
  intro q hq
  have mem : q∈small := by simpa using hq
  have entry := of_decide_eq_true (List.all_eq_true.mp contains q mem)
  obtain eq|eq := entry
  · exact eq ▸ hp
  · exact h.has q eq

theorem farWeight {P : Finset ℕ} (r : Rules P) {t : List (ℕ × ℚ)}
    (rows : t.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true)
    {p q c : ℕ} (hp : p∈P) (two : 2≤ q) (far : q≤ p) (cap : A c*B q≤ W t c) :
    A c*W t p≤ W t c := by
  have m := (W_bounds rows (r.prime p hp).two_le).2.trans
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti two far)
  exact (mul_le_mul_of_nonneg_left m (by unfold A; positivity : 0≤ A c)).trans cap

theorem windowHint {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ) (pick : ℕ → ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣ p+1 → c≤ d)
    (far : p+1< c*K) (pos : 0< c)
    (checked : (List.range K).all (fun j => decide (optionOK c j (pick j) xs))=true) : p∈xs := by
  apply window r xs ((List.range K).map pick) hp edge least far pos
  apply List.all_eq_true.mpr
  intro j hj
  simpa only [List.getElem?_map,List.getElem?_range (List.mem_range.mp hj),Option.map_some,
    Option.getD_some] using List.all_eq_true.mp checked j hj

/- Most factors are immediate from the residue class of the multiplier modulo six. -/
def hintAt (special : List ℕ) (j : ℕ) : ℕ :=
  match j%6 with
  | 0 | 3 => 1
  | 1 | 5 => 2
  | 4 => 3
  | _ => special[j/6]?.getD 1

end OMA.Weight257ProofTable

namespace OMA.Weight257Bands
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index unique_allocation source_unique)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def fixed : Finset ℕ := {3,5,7,19,31,223}

def weight (j : ℕ) : ℚ := (257:ℚ)^j/(2:ℚ)^(257^j : ℕ).log2

def quota (p : ℕ) : ℚ := ((p:ℚ)+1)/(p:ℚ)

def mass (A : Finset ℕ) : ℚ := ∏ p∈A,quota p
end OMA.Weight257Bands

namespace OMA.Weight257SmallCases
open Finset Weight257Bands
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

set_option maxRecDepth 4096 in
theorem child {X : Finset ℕ} {s i j q r : ℕ}
    (hx : ∀p∈X,p.Prime) (bx : s*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p))
    (hq : q∈X) (pr : r.Prime) (r2 : r≠2) (r257 : r≠257) (edge : r∣ q+1) : r∈X := by
  have all : r∣ s*(∏p∈X,(p+1)) :=
    (edge.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hq)).trans (dvd_mul_left _ _)
  rw [bx] at all
  rcases pr.dvd_mul.mp all with const|member
  · rcases pr.dvd_mul.mp const with t|u
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))).elim
    · exact (r257 ((Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 257)).mp
        (pr.dvd_of_dvd_pow u))).elim
  · obtain ⟨p,hp,hdiv⟩ := pr.prime.exists_mem_finset_dvd member
    exact ((Nat.prime_dvd_prime_iff_eq pr (hx p hp)).mp hdiv) ▸ hp

private theorem source_quota {X : Finset ℕ} {U V : ℕ} (hu : 0< U)
    (pos : ∀p∈X, 0< p) (eq : (U+1)*(∏p∈X,(p+1))=V*(∏p∈X,p)) :
    mass X < (V:ℚ)/(U:ℚ) := by
  have e : ((U:ℚ)+1)*(∏p∈X,((p:ℚ)+1))=(V:ℚ)*(∏p∈X,(p:ℚ)) := by
    have conv := congrArg (fun t : ℕ => (t:ℚ)) eq
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_prod] using conv
  have dpos : 0 < ∏p∈X,(p:ℚ) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have npos : 0 < ∏p∈X,((p:ℚ)+1) := prod_pos (by intros; positivity)
  unfold mass quota
  rw [prod_div_distrib]
  apply (div_lt_div_iff₀ dpos (by exact_mod_cast hu)).mpr
  nlinarith

theorem monotone {A X : Finset ℕ} (sub : A⊆X) (prime : ∀p∈X,p.Prime) :
    mass A ≤ mass X := by
  apply prod_le_prod_of_subset_of_one_le sub
  · intro p _
    unfold quota
    positivity
  · intro p hp _
    have pos : (0:ℚ)< p := by exact_mod_cast (prime p hp).pos
    unfold quota
    rw [le_div_iff₀ pos]
    linarith

structure Sources (a e i j i' j' : ℕ) (X Y : Finset ℕ) : Prop where
  xp : ∀p∈X,p.Prime
  yp : ∀p∈Y,p.Prime
  dis : Disjoint X Y
  supp : fixed⊆X∪Y
  left : (2^a+1)*(∏p∈X,(p+1))=2^i*257^j*(∏p∈X,p)
  right : (257^e+1)*(∏p∈Y,(p+1))=2^i'*257^j'*(∏p∈Y,p)
  two : i+i'=a+1
  odd : j+j'=e

theorem source_caps {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (∀A⊆X,mass A < weight j) ∧ (∀B⊆Y,mass B*weight j < 2) := by
  have xl := source_quota (U:=2^a) (by positivity) (fun p hp => (s.xp p hp).pos) s.left
  have yl := source_quota (U:=257^e) (by positivity) (fun p hp => (s.yp p hp).pos) s.right
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  have xs : (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j := by
    rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  have ys : (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
    rw [← s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp
  rw [xs] at xl
  rw [ys] at yl
  have wp : 0 < weight j := by unfold weight; positivity
  exact ⟨fun _ h => (monotone h s.xp).trans_lt xl,
    fun _ h => (lt_div_iff₀ wp).mp ((monotone h s.yp).trans_lt yl)⟩

theorem same_side {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣ p+1) : p∈X ↔ c∈X := by
  constructor
  · exact fun m => child s.xp s.left m pc c2 cz ed
  · intro cx
    rcases mem_union.mp hp with m|m
    · exact m
    · exact (disjoint_left.mp s.dis cx (child s.yp s.right m pc c2 cz ed)).elim

end OMA.Weight257SmallCases

namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257Bands Weight257SmallCases

theorem union_balance {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (2^a+1)*(1+257^e)*(∏p∈X∪Y,(p+1))=2^(a+1)*257^e*(∏p∈X∪Y,p) := calc
  _ = ((2^a+1)*(∏p∈X,(p+1)))*((257^e+1)*(∏p∈Y,(p+1))) := by rw [prod_union s.dis]; ring
  _ = (2^i*2^i')*(257^j*257^j')*((∏p∈X,p)*(∏p∈Y,p)) := by rw [s.left,s.right]; ring
  _ = _ := by rw [←pow_add,←pow_add,s.two,s.odd,prod_union s.dis]

theorem xfixed {X A : Finset ℕ} {p : ℕ} (shape : fixed∩X=A) (pa : p∈A) : p∈X :=
  (mem_inter.mp (show p∈fixed∩X from shape ▸ pa)).2

theorem yfixed {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {A : Finset ℕ} {p : ℕ}
    (shape : fixed∩X=A) (pf : p∈fixed) (pa : p∉A) : p∈Y :=
  (mem_union.mp (s.supp pf)).resolve_left fun x => pa (shape ▸ mem_inter.mpr ⟨pf,x⟩)

theorem parent_y {a e i j i' j' X Y p c} (s : Sources a e i j i' j' X Y)
    (hp : p∈X∪Y) (cy : c∈Y) (pc : c.Prime) (c2 : c≠2) (cz : c≠257) (ed : c∣ p+1) : p∈Y :=
  (mem_union.mp hp).resolve_left (fun px => disjoint_left.mp s.dis
    ((same_side s hp pc c2 cz ed).mp px) cy)

theorem xdis {X Y : Finset ℕ} (s : Disjoint X Y) {p} (m : p∈X) : p∉Y := disjoint_left.mp s m

theorem ydis {X Y : Finset ℕ} (s : Disjoint X Y) {p} (m : p∈Y) : p∉X :=
  fun x => disjoint_left.mp s x m

end OMA.Weight257QuotaForest

end

section

open Finset OMA.Weight257Strong OMA.Weight257ProofTable

namespace OMA.Weight257Branch10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev H (P : Finset ℕ) := Known P [3,5,7,19,31,223,607] [3967,4111]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private def tbl : List (ℕ×ℚ) := [(3,(1687094079/1000000000)),
  (5,(1581650699/1250000000)),
  (7,(11479910497/10000000000)),
  (19,(10544337993/10000000000)),
  (31,(10322935753/10000000000)),
  (223,(2511230421/2500000000)),
  (607,(10017121093/10000000000)),
  (8191,(10001909689/10000000000)),
  (16381,(625043047/625000000)),
  (16447,(10000686303/10000000000)),
  (19423,(2500161391/2500000000)),
  (37633,(1000034401/1000000000))]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true := by decide +kernel

set_option maxRecDepth 20000 in
private theorem bad61 {P} (h : H P) : 61∉P := heavyOut h 61 [3,5,7,19,31,61] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad991 {P} (h : H P) : 991∉P := heavyOut h 991 [3,5,7,19,31,223,607,991] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad37 {P} (h : H P) : 37∉P := sameOut h.r (c:=19) (h.has 607 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad2293 {P} (h : H P) : 2293∉P := childOut h.r (c:=37) (by decide) (bad37 h)
set_option maxRecDepth 20000 in
private theorem bad3967 {P} (h : H P) : 3967∉P := by
  exact h.lacks 3967 (by decide)
set_option maxRecDepth 20000 in
private theorem bad17 {P} (h : H P) : 17∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad67 {P} (h : H P) : 67∉P := childOut h.r (c:=17) (by decide) (bad17 h)
set_option maxRecDepth 20000 in
private theorem bad4153 {P} (h : H P) : 4153∉P := childOut h.r (c:=67) (by decide) (bad67 h)
set_option maxRecDepth 20000 in
private theorem bad47 {P} (h : H P) : 47∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad5827 {P} (h : H P) : 5827∉P := childOut h.r (c:=47) (by decide) (bad47 h)
set_option maxRecDepth 20000 in
private theorem bad53 {P} (h : H P) : 53∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad6571 {P} (h : H P) : 6571∉P := childOut h.r (c:=53) (by decide) (bad53 h)
set_option maxRecDepth 20000 in
private theorem bad7687 {P} (h : H P) : 7687∉P := squareOut h.r (c:=31) (by decide)
set_option maxRecDepth 20000 in
private theorem bad127 {P} (h : H P) : 127∉P := heavyOut h 127 [3,5,7,19,31,127] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad7873 {P} (h : H P) : 7873∉P := childOut h.r (c:=127) (by decide) (bad127 h)
set_option maxRecDepth 20000 in
private theorem bad71 {P} (h : H P) : 71∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad8803 {P} (h : H P) : 8803∉P := childOut h.r (c:=71) (by decide) (bad71 h)
set_option maxRecDepth 20000 in
private theorem bad79 {P} (h : H P) : 79∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad157 {P} (h : H P) : 157∉P := childOut h.r (c:=79) (by decide) (bad79 h)
set_option maxRecDepth 20000 in
private theorem bad9733 {P} (h : H P) : 9733∉P := childOut h.r (c:=157) (by decide) (bad157 h)
set_option maxRecDepth 20000 in
private theorem bad11 {P} (h : H P) : 11∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad43 {P} (h : H P) : 43∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad10663 {P} (h : H P) : 10663∉P := childOut h.r (c:=43) (by decide) (bad43 h)
set_option maxRecDepth 20000 in
private theorem bad107 {P} (h : H P) : 107∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad13267 {P} (h : H P) : 13267∉P := childOut h.r (c:=107) (by decide) (bad107 h)
set_option maxRecDepth 20000 in
private theorem bad113 {P} (h : H P) : 113∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad14011 {P} (h : H P) : 14011∉P := childOut h.r (c:=113) (by decide) (bad113 h)
set_option maxRecDepth 20000 in
private theorem bad229 {P} (h : H P) : 229∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad14197 {P} (h : H P) : 14197∉P := childOut h.r (c:=229) (by decide) (bad229 h)
set_option maxRecDepth 20000 in
private theorem bad137 {P} (h : H P) : 137∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad16987 {P} (h : H P) : 16987∉P := childOut h.r (c:=137) (by decide) (bad137 h)
set_option maxRecDepth 20000 in
private theorem bad83 {P} (h : H P) : 83∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad331 {P} (h : H P) : 331∉P := childOut h.r (c:=83) (by decide) (bad83 h)
set_option maxRecDepth 20000 in
private theorem bad20521 {P} (h : H P) : 20521∉P := childOut h.r (c:=331) (by decide) (bad331 h)
set_option maxRecDepth 20000 in
private theorem bad167 {P} (h : H P) : 167∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad20707 {P} (h : H P) : 20707∉P := childOut h.r (c:=167) (by decide) (bad167 h)
set_option maxRecDepth 20000 in
private theorem bad23311 {P} (h : H P) : 23311∉P := childOut h.r (c:=47) (by decide) (bad47 h)
set_option maxRecDepth 20000 in
private theorem bad379 {P} (h : H P) : 379∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad23497 {P} (h : H P) : 23497∉P := childOut h.r (c:=379) (by decide) (bad379 h)
set_option maxRecDepth 20000 in
private theorem bad409 {P} (h : H P) : 409∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad25357 {P} (h : H P) : 25357∉P := childOut h.r (c:=409) (by decide) (bad409 h)
set_option maxRecDepth 20000 in
private theorem bad109 {P} (h : H P) : 109∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad27031 {P} (h : H P) : 27031∉P := childOut h.r (c:=109) (by decide) (bad109 h)
set_option maxRecDepth 20000 in
private theorem bad499 {P} (h : H P) : 499∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad30937 {P} (h : H P) : 30937∉P := childOut h.r (c:=499) (by decide) (bad499 h)
set_option maxRecDepth 20000 in
private theorem bad251 {P} (h : H P) : 251∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad31123 {P} (h : H P) : 31123∉P := childOut h.r (c:=251) (by decide) (bad251 h)
set_option maxRecDepth 20000 in
private theorem bad263 {P} (h : H P) : 263∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad32611 {P} (h : H P) : 32611∉P := childOut h.r (c:=263) (by decide) (bad263 h)
set_option maxRecDepth 20000 in
private theorem bad139 {P} (h : H P) : 139∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad34471 {P} (h : H P) : 34471∉P := childOut h.r (c:=139) (by decide) (bad139 h)
set_option maxRecDepth 20000 in
private theorem bad281 {P} (h : H P) : 281∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad34843 {P} (h : H P) : 34843∉P := childOut h.r (c:=281) (by decide) (bad281 h)
set_option maxRecDepth 20000 in
private theorem bad571 {P} (h : H P) : 571∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad35401 {P} (h : H P) : 35401∉P := childOut h.r (c:=571) (by decide) (bad571 h)
set_option maxRecDepth 20000 in
private theorem bad151 {P} (h : H P) : 151∉P := sameOut h.r (c:=19) (h.has 607 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad37447 {P} (h : H P) : 37447∉P := childOut h.r (c:=151) (by decide) (bad151 h)
set_option maxRecDepth 20000 in
private theorem bad619 {P} (h : H P) : 619∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad38377 {P} (h : H P) : 38377∉P := childOut h.r (c:=619) (by decide) (bad619 h)
set_option maxRecDepth 20000 in
private theorem bad41 {P} (h : H P) : 41∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad163 {P} (h : H P) : 163∉P := childOut h.r (c:=41) (by decide) (bad41 h)
set_option maxRecDepth 20000 in
private theorem bad40423 {P} (h : H P) : 40423∉P := childOut h.r (c:=163) (by decide) (bad163 h)
set_option maxRecDepth 20000 in
private theorem bad173 {P} (h : H P) : 173∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad691 {P} (h : H P) : 691∉P := childOut h.r (c:=173) (by decide) (bad173 h)
set_option maxRecDepth 20000 in
private theorem bad42841 {P} (h : H P) : 42841∉P := childOut h.r (c:=691) (by decide) (bad691 h)
set_option maxRecDepth 20000 in
private theorem bad181 {P} (h : H P) : 181∉P := sameOut h.r (c:=7) (h.has 223 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad44887 {P} (h : H P) : 44887∉P := childOut h.r (c:=181) (by decide) (bad181 h)
set_option maxRecDepth 20000 in
private theorem bad739 {P} (h : H P) : 739∉P := sameOut h.r (c:=5) (h.has 19 (by decide)) (by decide)
set_option maxRecDepth 20000 in
private theorem bad45817 {P} (h : H P) : 45817∉P := childOut h.r (c:=739) (by decide) (bad739 h)
set_option maxRecDepth 20000 in
private theorem bad757 {P} (h : H P) : 757∉P := childOut h.r (c:=379) (by decide) (bad379 h)
set_option maxRecDepth 20000 in
private theorem bad46933 {P} (h : H P) : 46933∉P := childOut h.r (c:=757) (by decide) (bad757 h)
set_option maxRecDepth 20000 in
private theorem bad383 {P} (h : H P) : 383∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad47491 {P} (h : H P) : 47491∉P := childOut h.r (c:=383) (by decide) (bad383 h)
set_option maxRecDepth 20000 in
private theorem bad461 {P} (h : H P) : 461∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad57163 {P} (h : H P) : 57163∉P := childOut h.r (c:=461) (by decide) (bad461 h)
set_option maxRecDepth 20000 in
private theorem bad1783 {P} (h : H P) : 1783∉P := heavyOut h 1783 [3,5,7,19,31,223,607,1783] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad313 {P} (h : H P) : 313∉P := childOut h.r (c:=157) (by decide) (bad157 h)
set_option maxRecDepth 20000 in
private theorem bad139597 {P} (h : H P) : 139597∉P := childOut h.r (c:=313) (by decide) (bad313 h)
set_option maxRecDepth 20000 in
private theorem bad337 {P} (h : H P) : 337∉P := squareOut h.r (c:=13) (by decide)
set_option maxRecDepth 20000 in
private theorem bad150301 {P} (h : H P) : 150301∉P := childOut h.r (c:=337) (by decide) (bad337 h)
set_option maxRecDepth 20000 in
private theorem bad349 {P} (h : H P) : 349∉P := squareOut h.r (c:=5) (by decide)
set_option maxRecDepth 20000 in
private theorem bad155653 {P} (h : H P) : 155653∉P := childOut h.r (c:=349) (by decide) (bad349 h)
set_option maxRecDepth 20000 in
private theorem bad373 {P} (h : H P) : 373∉P := childOut h.r (c:=11) (by decide) (bad11 h)
set_option maxRecDepth 20000 in
private theorem bad166357 {P} (h : H P) : 166357∉P := childOut h.r (c:=373) (by decide) (bad373 h)
set_option maxRecDepth 20000 in
private theorem bad457 {P} (h : H P) : 457∉P := childOut h.r (c:=229) (by decide) (bad229 h)
set_option maxRecDepth 20000 in
private theorem bad203821 {P} (h : H P) : 203821∉P := childOut h.r (c:=457) (by decide) (bad457 h)
set_option maxRecDepth 20000 in
private theorem bad487 {P} (h : H P) : 487∉P := childOut h.r (c:=61) (by decide) (bad61 h)
set_option maxRecDepth 20000 in
private theorem bad217201 {P} (h : H P) : 217201∉P := childOut h.r (c:=487) (by decide) (bad487 h)
set_option maxRecDepth 20000 in
private theorem bad222553 {P} (h : H P) : 222553∉P := childOut h.r (c:=499) (by decide) (bad499 h)
set_option maxRecDepth 20000 in
private theorem bad269 {P} (h : H P) : 269∉P := threeOut h.r (by decide)
set_option maxRecDepth 20000 in
private theorem bad239947 {P} (h : H P) : 239947∉P := childOut h.r (c:=269) (by decide) (bad269 h)
set_option maxRecDepth 20000 in
private theorem bad1213 {P} (h : H P) : 1213∉P := heavyOut h 1213 [3,5,7,19,31,223,607,1213] (by decide) (by decide +kernel)
set_option maxRecDepth 20000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private abbrev Step (P : Finset ℕ) (c : ℕ) :=
  ∀ {p : ℕ}, p∈P → c∣ p+1 →
    (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) →
    A c*W tbl p ≤ W tbl c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step3 {P} (h : H P) : Step P 3 := by
  intro p hp edge least
  have eq := h.r.same (c:=3) hp (h.has 5 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step5 {P} (h : H P) : Step P 5 := by
  intro p hp edge least
  have eq := h.r.same (c:=5) hp (h.has 19 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P} (h : H P) : Step P 7 := by
  intro p hp edge least
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19 {P} (h : H P) : Step P 19 := by
  intro p hp edge least
  have eq := h.r.same (c:=19) hp (h.has 607 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P} (h : H P) : Step P 31 := by
  intro p hp edge least
  by_cases far : 31*1876 ≤ p+1
  · exact farWeight h.r rows hp (q:=58155) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,13,7,5,5,1,11,29,5,5,17,7,1,37,5,23,7,11,7,5,19,1,1,5,5,7,59,13,11,5,7,1,7,5,5,1,29,53,5,5,13,1,1,5,5,17,7,1,89,5,11,7,1,7,5,41,13,1,19,5,7,11,11,5,5,29,13,7,71,5,103,1,11,23,5,1,1,19,17,5,67,7,13,11,5,59,7,37,7,5,53,1,13,5,5,7,19,43,5,5,7,47,7,5,5,11,11,7,5,5,1,1,17,107,5,19,7,139,13,5,19,7,61,7,5,1,1,11,5,5,7,13,151,5,5,7,1,7,11,5,43,97,23,53,5,1,17,67,47,5,11,7,29,19,5,167,7,13,7,5,11,37,109,17,5,7,1,1,131,5,13,11,7,103,5,1,23,7,41,5,17,29,11,13,5,1,7,1,23,5,1,19,83,7,5,47,13,17,37,5,7,1,1,59,5,181,1,7,5,5,19,23,73,5,5,11,11,1,5,5,107,7,13,5,5,13,11,11,7,5,1,17,79,5,5,7,113,11,97,5,7,1,7,5,5,23,1,179,11,5,101,13,1,5,5,1,7,23,5,5,41,13,59,7,5,17,17,19,29,5,7,109,37,5,5,83,103,7,5,5,23,11,17,151,5,73,19,13,5,5,13,7,11,5,5,163,7,29,7,5,13,41,53,11,5,7,227,1,5,5,197,79,7]
    let candidates : List ℕ := [61,991,2293,3967,4153,5827,6571,7687,7873,8803,9733,10663,13267,14011,14197,16987,20521,20707,23311,23497,25357,27031,30937,31123,32611,34471,34843,35401,37447,37633,38377,40423,42841,44887,45817,46933,47491,57163]
    have tabulated : (List.range 1876).all (fun j => decide (optionOK 31 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<31*1876) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad61 h) hp).elim
    · exact ((bad991 h) hp).elim
    · exact ((bad2293 h) hp).elim
    · exact ((bad3967 h) hp).elim
    · exact ((bad4153 h) hp).elim
    · exact ((bad5827 h) hp).elim
    · exact ((bad6571 h) hp).elim
    · exact ((bad7687 h) hp).elim
    · exact ((bad7873 h) hp).elim
    · exact ((bad8803 h) hp).elim
    · exact ((bad9733 h) hp).elim
    · exact ((bad10663 h) hp).elim
    · exact ((bad13267 h) hp).elim
    · exact ((bad14011 h) hp).elim
    · exact ((bad14197 h) hp).elim
    · exact ((bad16987 h) hp).elim
    · exact ((bad20521 h) hp).elim
    · exact ((bad20707 h) hp).elim
    · exact ((bad23311 h) hp).elim
    · exact ((bad23497 h) hp).elim
    · exact ((bad25357 h) hp).elim
    · exact ((bad27031 h) hp).elim
    · exact ((bad30937 h) hp).elim
    · exact ((bad31123 h) hp).elim
    · exact ((bad32611 h) hp).elim
    · exact ((bad34471 h) hp).elim
    · exact ((bad34843 h) hp).elim
    · exact ((bad35401 h) hp).elim
    · exact ((bad37447 h) hp).elim
    · decide +kernel
    · exact ((bad38377 h) hp).elim
    · exact ((bad40423 h) hp).elim
    · exact ((bad42841 h) hp).elim
    · exact ((bad44887 h) hp).elim
    · exact ((bad45817 h) hp).elim
    · exact ((bad46933 h) hp).elim
    · exact ((bad47491 h) hp).elim
    · exact ((bad57163 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P} (h : H P) : Step P 223 := by
  intro p hp edge least
  by_cases far : 223*1146 ≤ p+1
  · exact farWeight h.r rows hp (q:=255557) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5,1,7,7,11,5,37,11,5,7,5,59,29,5,127,5,13,7,19,29,5,17,67,5,7,5,11,41,167,13,5,7,97,103,71,5,173,11,7,59,5,29,13,37,23,5,47,71,11,149,5,7,7,5,139,5,19,41,5,7,5,137,11,101,193,5,7,23,13,13,5,107,17,7,271,5,109,29,163,179,5,11,13,43,53,5,7,7,5,17,5,137,11,47,7,5,61,31,41,29,5,7,269,11,1,5,17,13,7,241,5,181,1,19,11,5,1,37,5,179,5,7,7,17,1,5,43,191,29,7,5,197,19,13,13,5,7,53,5,41,5,127,157,7,113,5,13,11,5,7,5,19,1,193,37,5,7,7,11,13,5,11,1,83,7,5,1,73,79,11,5,7,13,5,17,5,71,7,7,1,5,331,23,5,7,5,29,47,59,19,5]
    let candidates : List ℕ := [1783,139597,150301,155653,166357,203821,217201,222553,239947]
    have tabulated : (List.range 1146).all (fun j => decide (optionOK 223 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<223*1146) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad1783 h) hp).elim
    · exact ((bad139597 h) hp).elim
    · exact ((bad150301 h) hp).elim
    · exact ((bad155653 h) hp).elim
    · exact ((bad166357 h) hp).elim
    · exact ((bad203821 h) hp).elim
    · exact ((bad217201 h) hp).elim
    · exact ((bad222553 h) hp).elim
    · exact ((bad239947 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step607 {P} (h : H P) : Step P 607 := by
  intro p hp edge least
  by_cases far : 607*52 ≤ p+1
  · exact farWeight h.r rows hp (q:=31563) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1,5,29,61,43,1,5,17,11]
    let candidates : List ℕ := [1213,19423]
    have tabulated : (List.range 52).all (fun j => decide (optionOK 607 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<607*52) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl|rfl
    · exact ((bad1213 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P} (h : H P) : Step P 8191 := by
  intro p hp edge least
  by_cases far : 8191*4 ≤ p+1
  · exact farWeight h.r rows hp (q:=32763) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [1]
    let candidates : List ℕ := [16381]
    have tabulated : (List.range 4).all (fun j => decide (optionOK 8191 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<8191*4) (by decide) tabulated
    simp only [List.mem_cons,List.not_mem_nil,or_false,candidates] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16381 {P} (h : H P) : Step P 16381 := by
  intro p hp edge least
  by_cases far : 16381*16 ≤ p+1
  · exact farWeight h.r rows hp (q:=262095) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [181,7,13]
    let candidates : List ℕ := []
    have tabulated : (List.range 16).all (fun j => decide (optionOK 16381 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16381*16) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P} (h : H P) : Step P 16447 := by
  intro p hp edge least
  by_cases far : 16447*16 ≤ p+1
  · exact farWeight h.r rows hp (q:=263151) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [7,5,7]
    let candidates : List ℕ := []
    have tabulated : (List.range 16).all (fun j => decide (optionOK 16447 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<16447*16) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step19423 {P} (h : H P) : Step P 19423 := by
  intro p hp edge least
  by_cases far : 19423*8 ≤ p+1
  · exact farWeight h.r rows hp (q:=155383) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 8).all (fun j => decide (optionOK 19423 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<19423*8) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step37633 {P} (h : H P) : Step P 37633 := by
  intro p hp edge least
  by_cases far : 37633*7 ≤ p+1
  · exact farWeight h.r rows hp (q:=263430) (by decide) (by omega) (by decide +kernel)
  · let pick := hintAt [5]
    let candidates : List ℕ := []
    have tabulated : (List.range 7).all (fun j => decide (optionOK 37633 j (pick j) candidates))=true := by decide +kernel
    have small := windowHint h.r candidates pick hp edge least (by omega : p+1<37633*7) (by decide) tabulated
    simp [candidates] at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem reject {a e : ℕ} {P : Finset ℕ} (h : H P) (pr : ∀p∈P,p.Prime ∧ p≠2)
    (ha : 32≤ a) (he : 32≤ e)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) : False := by
  have final := cap (R:=({3,7,31,8191,16447,131071}:Finset ℕ)) pr ha he bal (W tbl) (fun p hp => W_bounds rows (pr p hp).1.two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[3,5,7,19,31,223,607,8191,16381,16447,19423,37633] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step3 h hp edge least
      · exact step5 h hp edge least
      · exact step7 h hp edge least
      · exact step19 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step607 h hp edge least
      · exact step8191 h hp edge least
      · exact step16381 h hp edge least
      · exact step16447 h hp edge least
      · exact step19423 h hp edge least
      · exact step37633 h hp edge least)
    (fun p hp hx => by
      simp only [smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge final) (by decide +kernel)
end OMA.Weight257Branch10

end

section

namespace OMA.Weight257Window
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxRecDepth 12000 in
def mass (S : Finset ℕ) : ℚ := ∏p∈S,A p

set_option maxRecDepth 12000 in
structure Known (X S O : Finset ℕ) : Prop where
  sub : S⊆X
  openChild : ∀ {p c : ℕ},p∈X\S → c∈S → c∣ p+1 → c∈O

set_option maxRecDepth 12000 in
structure Model (X : Finset ℕ) (lo hi : ℚ) : Prop where
  rules : Rules X
  odd : ∀p∈X,p≠2
  low : lo ≤ mass X
  high : ∀S⊆X,mass S< hi

set_option maxRecDepth 12000 in
theorem extend {X S O : Finset ℕ} {p : ℕ} (pr : Rules X) (odd : ∀p∈X,p≠2)
    (h : Known X S O) (hp : p∈X\S) :
    Known X (insert p S) (insert p (O.filter fun d => ¬d∣ p+1)) := by
  refine ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hp).1,h.sub⟩,?_⟩
  intro q c hq hc edge
  obtain ⟨qx,out⟩ := mem_sdiff.mp hq
  rcases mem_insert.mp hc with rfl | old
  · exact mem_insert_self _ _
  · have qnp : q≠p := fun eq => out (eq ▸ mem_insert_self _ _)
    have qns : q∉S := fun qs => out (mem_insert_of_mem qs)
    have cx := h.sub old
    refine mem_insert_of_mem (mem_filter.mpr ⟨h.openChild (mem_sdiff.mpr ⟨qx,qns⟩) old edge,?_⟩)
    exact fun opposite => qnp (pr.same qx (mem_sdiff.mp hp).1 (pr.prime c cx) (odd c cx)
      (fun e => pr.outside (e ▸ cx)) edge opposite)

set_option maxRecDepth 12000 in
theorem uniform_cap {X S O : Finset ℕ} {M L : ℕ} (pr : Rules X) (odd : ∀p∈X,p≠2)
    (known : Known X S O) (cut : M≤257^(L+1)) (room : 4*L+7< M)
    (large : ∀p∈X\S,M≤ p) :
    mass X ≤ mass S * ((M:ℚ)/((M:ℚ)-4*(L:ℚ)-7)) * (B M)^O.card := by
  classical
  let R := X\S
  obtain ⟨g,hg⟩ := exists_child ({257}:Finset ℕ)
  have xmem {p : ℕ} (h : p∈R) : p∈X := (mem_sdiff.mp h).1
  have neu {p : ℕ} (h : g p∈R) : g p≠1 := by
    intro eq
    have hpr := pr.prime _ (xmem h)
    exact Nat.not_prime_one (eq ▸ hpr)
  have gpX {p : ℕ} (h : p∈R) (ne : g p≠1) : g p∈X := by
    obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 ne
    exact pr.child (xmem h) prime n2 (by simpa only [Finset.mem_singleton] using nz) (hg p).1
  have path := path_bound g B R.card R rfl (fun p hp => (pr.prime p (xmem hp)).pos)
    (fun p hp gp => by
      obtain ⟨prime,n2,_⟩ := (hg p).2.2.1 (neu gp)
      have := two_mul_le prime n2 (pr.prime p (xmem hp)) (odd p (xmem hp)) (hg p).1
      have := prime.two_le
      omega)
    (fun p hp q hq gp eq => by
      obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 (neu gp)
      exact pr.same (xmem hp) (xmem hq) prime n2 (by simpa only [mem_singleton] using nz)
        (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => one_add_le_B (pr.prime p (xmem hp)).two_le)
    (fun p hp gp => by
      obtain ⟨prime,n2,_⟩ := (hg p).2.2.1 (neu gp)
      exact B_step prime.two_le (two_mul_le prime n2 (pr.prime p (xmem hp)) (odd p (xmem hp)) (hg p).1))
  let T := R.filter fun p => g p∉R
  let U := T.filter fun p => g p=1
  let V := T.filter fun p => ¬g p=1
  have ur {p : ℕ} (hp : p∈U) : p∈R := (mem_filter.mp (mem_filter.mp hp).1).1
  have vr {p : ℕ} (hp : p∈V) : p∈R := (mem_filter.mp (mem_filter.mp hp).1).1
  have vp {p : ℕ} (hp : p∈V) : g p∈O := by
    have notR : g p∉R := (mem_filter.mp (mem_filter.mp hp).1).2
    have gx := gpX (vr hp) (mem_filter.mp hp).2
    have gs : g p∈S := by
      by_contra n
      exact notR (mem_sdiff.mpr ⟨gx,n⟩)
    exact known.openChild (vr hp) gs (hg p).1
  have card : V.card ≤ O.card := card_le_card_of_injOn g (fun _ hp => vp hp) (by
    intro p hp q hq eq
    obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 (mem_filter.mp hp).2
    exact pr.same (xmem (vr hp)) (xmem (vr hq)) prime n2 (by simpa only [mem_singleton] using nz)
      (hg p).1 (eq ▸ (hg q).1))
  have small := OMA.Weight257Roots.combined_threshold U (by omega : 0< M) cut room
    (fun p hp => (pr.prime p (xmem (ur hp))).two_le)
    (fun p hp => by have := large p (ur hp);omega)
    (fun p hp => by
      by_cases pure : ∃k,p+1=2^k
      · exact Or.inl pure
      · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
          (pr.prime p (xmem (ur hp))) (odd p (xmem (ur hp))) ((hg p).2.1 (mem_filter.mp hp).2) pure))
  have Bpos {p : ℕ} (hp : 2≤ p) : 1≤ B p := by
    exact (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))).trans (one_add_le_B hp)
  have rest : (∏p∈V,B p) ≤ (B M)^O.card := calc
    _ ≤ ∏_p∈V,B M := prod_le_prod
      (fun p hp => (zero_le_one.trans (Bpos (pr.prime p (xmem (vr hp))).two_le)))
      (fun p hp => B_anti (by omega) (large p (vr hp)))
    _ = (B M)^V.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (Bpos (by omega)) card
  have split : (∏p∈U,B p)*(∏p∈V,B p) = ∏p∈T,B p := prod_filter_mul_prod_filter_not T _ _
  have base : mass R * mass S = mass X := prod_sdiff known.sub
  rw [←base, mul_comm (mass R),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun p _ => by unfold A; positivity))
  apply path.trans
  rw [←split]
  have qroom : (4:ℚ)*L+7< M := by exact_mod_cast room
  have mpos : (0:ℚ) < (M:ℚ)-4*(L:ℚ)-7 := by linarith
  exact mul_le_mul small rest (prod_nonneg (fun p hp => zero_le_one.trans (Bpos (pr.prime p (xmem (vr hp))).two_le)))
    (div_nonneg (Nat.cast_nonneg _) mpos.le)

end OMA.Weight257Window

/-  The least unexamined source prime has only already known ordinary
prime factors in its successor, each with multiplicity one. -/
namespace OMA.Weight257Window
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 10000 in
theorem first_shape {X S O : Finset ℕ} {p : ℕ} (r : Rules X) (odd : ∀p∈X,p≠2)
    (state : Known X S O) (hp : p∈X\S) (first : ∀q∈X\S,p≤ q) :
    ∃ T⊆O, ∃k l : ℕ, 1≤ k ∧ p+1=2^k*257^l*(∏c∈T,c) := by
  let n := p+1
  let T := (n.primeFactors.erase 2).erase 257
  have npos : n≠0 := by simp [n]
  have tt {c : ℕ} (hc : c∈T) : c.Prime ∧ c∣ n ∧ c≠2 ∧ c≠257 := by
    obtain ⟨nz,hc⟩ := mem_erase.mp hc
    obtain ⟨nt,hf⟩ := mem_erase.mp hc
    exact ⟨(Nat.mem_primeFactors.mp hf).1,(Nat.mem_primeFactors.mp hf).2.1,nt,nz⟩
  have cover : T⊆O := by
    intro c hc
    obtain ⟨pc,edge,n2,nz⟩ := tt hc
    have cx := r.child (mem_sdiff.mp hp).1 pc n2 nz edge
    have bound := two_mul_le pc n2 (r.prime p (mem_sdiff.mp hp).1) (odd p (mem_sdiff.mp hp).1) edge
    have cs : c∈S := by
      by_contra outside
      have h := first c (mem_sdiff.mpr ⟨cx,outside⟩)
      have := pc.two_le
      omega
    exact state.openChild hp cs edge
  have power {c : ℕ} (hc : c∈T) : n.factorization c=1 := by
    obtain ⟨prime,ed,n2,nz⟩ := tt hc
    have pos := prime.factorization_pos_of_dvd npos ed
    have no := r.square (mem_sdiff.mp hp).1 prime n2 nz
    have small : ¬2≤ n.factorization c := fun le => no (by
      simpa only [pow_two] using (prime.pow_dvd_iff_le_factorization npos).mpr le)
    omega
  let J := insert 2 (insert 257 T)
  have included : n.primeFactors⊆J := by
    intro q hq
    by_cases q2 : q=2
    · simp [J,q2]
    by_cases qz : q=257
    · simp [J,qz]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨qz,mem_erase.mpr ⟨q2,hq⟩⟩))
  have full := prod_subset (f:=fun c : ℕ => c^(n.factorization c)) included (by
    intro c _ missed
    have z : n.factorization c=0 := by
      by_contra h
      apply missed
      exact (by simpa only [Nat.support_factorization] using Finsupp.mem_support_iff.mpr h)
    simp [z])
  have a2 : 2∉insert 257 T := by simp [T]
  have az : 257∉T := by simp [T]
  have reduced : (∏c∈T,c^(n.factorization c))=∏c∈T,c := prod_congr rfl (fun c hc => by rw [power hc,pow_one])
  have dv : 2∣ n := by
    rcases (r.prime p (mem_sdiff.mp hp).1).eq_two_or_odd with p2|podd
    · exact (odd p (mem_sdiff.mp hp).1 p2).elim
    · dsimp [n]; omega
  refine ⟨T,cover,n.factorization 2,n.factorization 257,Nat.prime_two.factorization_pos_of_dvd npos dv,?_⟩
  change n=_
  calc
    n = ∏c∈n.primeFactors,c^(n.factorization c) := Nat.prod_primeFactors_pow_factorization npos
    _ = ∏c∈J,c^(n.factorization c) := full
    _ = _ := by dsimp only [J]; rw [prod_insert a2,prod_insert az,reduced,mul_assoc]

/- Subset products up to the supplied bound, pruned before multiplication. -/
set_option maxRecDepth 10000 in
def products : List ℕ → ℕ → List ℕ
 | [],_ => [1]
 | c::cs,h => products cs h ++ if c=0 ∨ h< c then [] else (products cs (h/c)).map (c*·)

set_option maxRecDepth 10000 in
theorem products_cover (O : List ℕ) (T : Finset ℕ) (h : ℕ) (sub : T⊆O.toFinset)
    (positive : ∀c∈T,0< c) (bound : (∏c∈T,c)≤ h) : (∏c∈T,c)∈products O h := by
  induction O generalizing T h with
  | nil =>
    have e : T=∅ := Finset.subset_empty.mp (by simpa using sub)
    simp [e,products]
  | cons c os ih =>
    by_cases hc : c∈T
    · have co := positive c hc
      have split := mul_prod_erase T (fun z : ℕ => z) hc
      have large : c≤ h := by
        have hp : 0 < ∏z∈T.erase c,z := prod_pos fun q hq => positive q (mem_of_mem_erase hq)
        have ge := Nat.mul_le_mul_left c (show 1≤∏z∈T.erase c,z by omega)
        simpa only [Nat.mul_one] using ge.trans (split.trans_le bound)
      have subset : T.erase c⊆os.toFinset := by
        intro q hq
        have v := sub (mem_of_mem_erase hq)
        rw [List.toFinset_cons] at v
        exact (mem_insert.mp v).resolve_left (ne_of_mem_erase hq)
      have bnd : (∏z∈T.erase c,z)≤ h/c := (Nat.le_div_iff_mul_le co).mpr (by simpa [mul_comm] using split.trans_le bound)
      have child := ih (T.erase c) (h/c) subset (fun q hq => positive q (mem_of_mem_erase hq)) bnd
      apply List.mem_append_right
      rw [if_neg (show ¬(c=0 ∨ h< c) by omega)]
      exact List.mem_map.mpr ⟨_,child,split⟩
    · apply List.mem_append_left
      apply ih _ _ _ positive bound
      intro q hq
      have v := sub hq
      rw [List.toFinset_cons] at v
      exact (mem_insert.mp v).resolve_left (fun eq => hc (eq ▸ hq))

end OMA.Weight257Window

/-  A bounded divisor catalogue for the least unexamined source prime. -/
namespace OMA.Weight257Window
open Finset Weight257Strong

set_option maxRecDepth 12000 in
def doubles (h : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | fuel+1,n => if n≤ h then n :: doubles h fuel (2*n) else []

set_option maxRecDepth 12000 in
def smooth (h kfuel : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | zfuel+1,n => if 2*n≤ h then doubles h kfuel (2*n) ++ smooth h kfuel zfuel (257*n) else []

set_option maxRecDepth 12000 in
theorem doubles_cover {h n k fuel : ℕ} (steps : k< fuel) (bound : n*2^k≤ h) :
    n*2^k∈doubles h fuel n := by
  induction fuel generalizing n k with
  | zero => omega
  | succ f ih =>
    have base : n≤ h := (Nat.le_mul_of_pos_right n (by positivity : 0<2^k)).trans bound
    rw [doubles,if_pos base]
    cases k with
    | zero => simp
    | succ k =>
      have eq : n*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_cons_of_mem _ (ih (by omega) bound)

set_option maxRecDepth 12000 in
theorem smooth_cover {h n l k zfuel kfuel : ℕ} (zs : l< zfuel) (ks : k< kfuel)
    (bound : n*257^l*2^(k+1)≤ h) : n*257^l*2^(k+1)∈smooth h kfuel zfuel n := by
  induction zfuel generalizing n l with
  | zero => omega
  | succ f ih =>
    have e : 2*n*(257^l*2^k)=n*257^l*2^(k+1) := by rw [pow_succ]; ring
    have base : 2*n≤ h := (Nat.le_mul_of_pos_right (2*n) (by positivity : 0<257^l*2^k)).trans (e.trans_le bound)
    rw [smooth,if_pos base]
    cases l with
    | zero =>
      have eq : n*257^0*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_left _ (doubles_cover ks bound)
    | succ l =>
      have eq : n*257^(l+1)*2^(k+1)=(257*n)*257^l*2^(k+1) := by rw [pow_succ 257]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_right _ (ih (by omega) bound)

set_option maxRecDepth 12000 in
def catalog (O : List ℕ) (m h : ℕ) : List ℕ :=
  (products O (h/2)).flatMap fun d => ((smooth h 48 8 d).filter (fun n => m< n)).map (·-1)

set_option maxRecDepth 12000 in
theorem catalog_cover {X S : Finset ℕ} {O : List ℕ} {p m h : ℕ}
    (r : Rules X) (odd : ∀p∈X,p≠2) (state : Known X S O.toFinset)
    (hp : p∈X\S) (first : ∀q∈X\S,p≤ q) (lower : m≤ p) (upper : p< h)
    (pow2 : h<2^48) (_pow257 : h<257^8) : p∈catalog O m h := by
  obtain ⟨T,sub,k,l,kpos,eq⟩ := first_shape r odd state hp first
  obtain ⟨b,rfl⟩ : ∃b,k=b+1 := ⟨k-1,by omega⟩
  let d := ∏c∈T,c
  have dp : 0< d := prod_pos fun c hc => by
    by_contra! no
    have z : c=0 := by omega
    have zero : d=0 := by exact prod_eq_zero hc z
    dsimp only [d] at zero
    rw [zero,mul_zero] at eq
    omega
  have bound : d*257^l*2^(b+1)≤ h := by
    calc d*257^l*2^(b+1) = p+1 := by rw [eq]; dsimp only [d]; ring
         _ ≤ h := upper
  have kp : 0 < 2^b := by positivity
  have lp : 0 < 257^l := by positivity
  have twoD : d*2≤ h := by
    have q := Nat.le_mul_of_pos_right (d*2) (by positivity : 0<257^l*2^b)
    calc _ ≤ (d*2)*(257^l*2^b) := q
         _ = d*257^l*2^(b+1) := by rw [pow_succ]; ring
         _ ≤ h := bound
  have dlo : d≤ h/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr twoD
  have posT (c : ℕ) (hc : c∈T) : 0< c := by
    by_contra! no
    have z : c=0 := by omega
    have nz : d=0 := prod_eq_zero hc z
    omega
  have enough2 : b<48 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<2) far
    rw [pow_succ] at bound
    have m := Nat.le_mul_of_pos_left (2^b*2) (Nat.mul_pos dp lp)
    omega
  have enough257 : l<8 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<257) far
    have m := Nat.le_mul_of_pos_left (257^l) dp
    have m' := Nat.le_mul_of_pos_right (d*257^l) (by positivity : 0<2^(b+1))
    omega
  have form : d*257^l*2^(b+1)=p+1 := by rw [eq]; dsimp only [d]; ring
  apply List.mem_flatMap.mpr
  refine ⟨d,products_cover O T (h/2) sub posT dlo,?_⟩
  apply List.mem_map.mpr
  refine ⟨p+1,List.mem_filter.mpr ⟨?_,by simpa using lower⟩,by omega⟩
  exact form ▸ smooth_cover enough257 enough2 bound

set_option maxRecDepth 12000 in
def Valid (opts : List ℕ) (q w : ℕ) : Prop := q∈opts ∨ q≤1 ∨
  (q≠5 ∧ 3∣ q+1) ∨ (1< w ∧ w< q ∧ w∣ q)
set_option maxRecDepth 12000 in
instance (opts q w) : Decidable (Valid opts q w) := by unfold Valid; infer_instance

set_option maxRecDepth 12000 in
def rows (opts : List ℕ) : List ℕ → List ℕ → Bool
 | [],_ => true
 | _::_,[] => false
 | q::qs,w::ws => decide (Valid opts q w) && rows opts qs ws

set_option maxRecDepth 12000 in
theorem allowed {X : Finset ℕ} (r : Rules X) {p : ℕ} {qs opts ws : List ℕ}
    (hp : p∈X) (member : p∈qs) (table : rows opts qs ws=true) : p∈opts := by
  induction qs generalizing ws with
  | nil => simp at member
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at table
    | cons w ws =>
      simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at table
      rcases List.mem_cons.mp member with rfl|later
      · rcases table.1 with good|low|⟨n5,dv⟩|⟨one,lt,dv⟩
        · exact good
        · have := (r.prime p hp).two_le; omega
        · exact (n5 (r.three hp dv)).elim
        · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with eq|eq <;> omega
      · exact ih later table.2

end OMA.Weight257Window

/-  Soundness of a finite tree of ordered least-prime choices. The
certificate needs just an interval, tail layer, proper divisors and children. -/
namespace OMA.Weight257Window
open Finset Weight257Strong

set_option maxRecDepth 12000 in
inductive Tree where
  | step (m h l : ℕ) (witnesses : List ℕ) (children : List (ℕ×Tree))

set_option maxRecDepth 12000 in
def Bounds (lo hi : ℚ) (S O : List ℕ) (f m h l : ℕ) : Prop :=
  (m ≤ f ∨ (1 < m ∧ hi ≤ A (m-1)*mass S.toFinset)) ∧ h ≤ 257^(l+1) ∧ 4*l+7 < h ∧
  h < 2^48 ∧ h < 257^8 ∧ mass S.toFinset*((h:ℚ)/((h:ℚ)-4*(l:ℚ)-7))*(B h)^O.toFinset.card < lo
set_option maxRecDepth 12000 in
instance (lo hi S O f m h l) : Decidable (Bounds lo hi S O f m h l) := by unfold Bounds;infer_instance

set_option maxRecDepth 12000 in
def validate (lo hi : ℚ) : ℕ → List ℕ → List ℕ → ℕ → Tree → Bool
 | 0,_,_,_,_ => false
 | fuel+1,S,O,f,.step m h l ws next =>
   decide (Bounds lo hi S O f m h l) &&
     (decide (h ≤ m) || rows (next.map Prod.fst) (catalog O m h) ws) &&
     next.all (fun z => validate lo hi fuel (z.1::S) (z.1::O.filter (fun q => ¬q ∣ z.1+1)) (z.1+1) z.2)

set_option maxRecDepth 12000 in
private theorem min_lower {X S : Finset ℕ} {m p : ℕ} {hi : ℚ}
    (upper : ∀A⊆X,mass A < hi) (sub : S⊆X) (pr : ∀q∈X,q.Prime) (hp : p∈X\S)
    (pos : 1 < m) (cal : hi ≤ A (m-1)*mass S) : m ≤ p := by
  obtain ⟨px,ns⟩ := mem_sdiff.mp hp
  by_contra! smaller
  have ppos : (0:ℚ) < p := by exact_mod_cast (pr p px).pos
  have mpos : (0:ℚ) < (m-1:ℕ) := by exact_mod_cast (show 0 < m-1 by omega)
  have ord : (p:ℚ) ≤ (m-1:ℕ) := by exact_mod_cast (show p ≤ m-1 by omega)
  have anti : A (m-1) ≤ A p := by
    have v : (1:ℚ)/(m-1:ℕ) ≤ 1/(p:ℚ) := (div_le_div_iff₀ mpos ppos).mpr (by simpa using ord)
    unfold A
    linarith
  have posS : 0 ≤ mass S := prod_nonneg fun p _ => by unfold A; positivity
  have ru := upper (insert p S) (insert_subset_iff.mpr ⟨px,sub⟩)
  have eq : mass (insert p S)=A p*mass S := prod_insert ns
  rw [eq] at ru
  exact (not_le_of_gt ru) (cal.trans (mul_le_mul_of_nonneg_right anti posS))

set_option maxRecDepth 12000 in
theorem sound {X : Finset ℕ} {lo hi : ℚ} (model : Model X lo hi) (fuel : ℕ)
    (S O : List ℕ) (f : ℕ) (t : Tree) (state : Known X S.toFinset O.toFinset)
    (after : ∀q∈X\S.toFinset,f ≤ q) (checked : validate lo hi fuel S O f t=true) : False := by
  induction fuel generalizing S O f t with
  | zero => simp [validate] at checked
  | succ n ih =>
    obtain ⟨m,h,l,ws,children⟩ := t
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨numeric,census⟩,verified⟩ := checked
    obtain ⟨mBound,cut,room,p2,p257,limit⟩ := numeric
    have existsNext : ∃q∈X\S.toFinset,q < h := by
      by_contra! large
      exact (not_lt_of_ge model.low) ((uniform_cap model.rules model.odd state cut room large).trans_lt limit)
    obtain ⟨q,qr,qh⟩ := existsNext
    let R := X\S.toFinset
    let p := R.min' ⟨q,qr⟩
    have pr : p∈R := R.min'_mem _
    have first (y : ℕ) (hy : y∈R) : p ≤ y := R.min'_le _ hy
    have ph : p < h := (first q qr).trans_lt qh
    have pm : m ≤ p := mBound.elim (fun mf => mf.trans (after p pr))
      (fun weight => min_lower model.high state.sub model.rules.prime pr weight.1 weight.2)
    have ch : h ≤ m ∨ rows (children.map Prod.fst) (catalog O m h) ws=true := by simpa using census
    have pass := ch.resolve_left (by omega)
    have member := allowed model.rules (mem_sdiff.mp pr).1
      (catalog_cover model.rules model.odd state pr first pm ph p2 p257) pass
    obtain ⟨⟨v,child⟩,hr,eq⟩ := List.mem_map.mp member
    dsimp only at eq
    subst v
    have level := List.all_eq_true.mp verified (p,child) hr
    have nextState := extend model.rules model.odd state pr
    have sets : (p::O.filter (fun z => ¬z ∣ p+1)).toFinset = insert p (O.toFinset.filter fun z => ¬z ∣ p+1) := by
      ext x
      simp
    apply ih (p::S) (p::O.filter (fun z => ¬z ∣ p+1)) (p+1) child _ _ level
    · simpa only [sets,List.toFinset_cons] using nextState
    · intro y hy
      rw [List.toFinset_cons] at hy
      obtain ⟨x,ns⟩ := mem_sdiff.mp hy
      have np : y≠p := fun eq => ns (eq ▸ mem_insert_self _ _)
      have yR : y∈R := mem_sdiff.mpr ⟨x,fun ys => ns (mem_insert_of_mem ys)⟩
      have le := first y yR
      omega

end OMA.Weight257Window

/-  Verified divisor witnesses for the dyadic component with 257-weight
186. The 1026 nodes have depth at most sixteen and the largest threshold
is 8796093022209. Each omitted candidate has a proper divisor, lies
outside its interval, or conflicts with the forced prime 5. -/
namespace OMA.Weight257Check186
open Weight257Window

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
def target : ℚ := (257:ℚ)^186/2^1489
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
def need : ℚ := target*(2^256/(2^256+1))
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private def floorMass : ℚ := 6665628/6455705
set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private def ceilMass : ℚ := 841662291605/815155520864

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part17 : Tree := (Tree.step 558396211328 4398046511105 5 [3,13367,3,1511,3,3,7,23,3,3,2399,3,3,5,3,5,3,71,3,7,3,3,13,0,3,0,3,0,3,0,3,3,13,421,3] [(1103798157247,(Tree.step 1103798157248 4398046511105 5 [13367,3,1511,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,3,13,0,3,0,3,13,421,3,0] [(1112176324351,(Tree.step 1112176324352 4398046511105 5 [13367,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,13,421,3,0,17] [(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,13,3,17] []))])),(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,13,3,0,13,3] [(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3] []))])),(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3] []))])),(1112176324351,(Tree.step 1112176324352 4398046511105 5 [13367,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,0,3,3,13,421,3,17] [(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,13,3,17,4421] []))])),(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,13,3,0,13,3,4421] [(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3,4421] []))])),(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part8 : Tree := (Tree.step 277029565364 4398046511105 5 [7,3,13367,3,3,1511,3,3,65537,3,7,11,3,23,3,3,0,3,2399,3,7,3,5,3,3,5,3,71,5,3,7,3,61,3,13,0,3,0,3,0,18583,3,0,3,3,0,3,5,3,13] [(278044081087,(Tree.step 278044081088 4398046511105 5 [7,3,13367,3,3,1511,3,65537,3,7,11,3,23,3,3,0,3,2399,3,7,3,5,3,3,5,3,71,5,3,7,3,18583,3,0,3,3,0,3,5,3,13,619,3,5] [(558396211327,(Tree.step 558396211328 8796093022209 5 [3,13367,3,431,1511,3,459373,3,7,3,23,3,13,3,2399,3,3,67,3,5,3,23,5,3,71,3,3,7,3,5,3,0,3,7,0,3,683,3,13,3,3,5,3,421,3,5] [(1103798157247,(Tree.step 1103798157248 8796093022209 5 [13367,3,431,1511,3,459373,3,7,3,23,3,13,3,2399,3,3,67,5,3,23,3,71,3,7,3,5,3,13,3,3,5,3,421,3,5,0,3] [(2207596314493,(Tree.step 2207596314494 8796093022209 5 [3,431,3,459373,7,3,3,13,2399,3,3,67,3,23,71,3,3,5,13,3,5,3,3,5,5] []))])),(2199006445567,(Tree.step 2199006445568 8796093022209 5 [13367,3,431,3,459373,7,3,3,13,2399,3,3,67,3,23,71,3,3,5,13,3,5,3,3,5,4421,3] []))])),(1103798157247,(Tree.step 1103798157248 4398046511105 5 [13367,3,1511,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,3,13,3,5,0] [(2207596314493,(Tree.step 2207596314494 8796093022209 5 [3,431,3,459373,7,3,3,13,2399,3,3,67,3,23,71,3,3,5,13,3,5,3,5] []))])),(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,13,5,4421] []))])),(558396211327,part17),(1103798157247,(Tree.step 1103798157248 4398046511105 5 [13367,3,1511,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,3,13,0,3,0,3,13,0] [(1112176324351,(Tree.step 1112176324352 4398046511105 5 [13367,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,13,0,17] [(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,13,17] []))])),(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,13,3,0,13] [(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3] []))])),(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3] []))])),(1112176324351,(Tree.step 1112176324352 4398046511105 5 [13367,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,0,3,3,13,17] [(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,13,17,4421] []))])),(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,13,3,0,13,4421] [(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,4421] []))])),(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part48 : Tree := (Tree.step 558396211328 4398046511105 5 [3,13367,3,1511,3,3,7,23,3,3,2399,3,3,5,3,5,3,71,3,7,3,3,13,0,3,0,3,0,3,0,3,3,5,5,3,421,3] [(1103798157247,(Tree.step 1103798157248 4398046511105 5 [13367,3,1511,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,3,13,0,3,0,3,5,5,3,421,3,0] [(1112176324351,(Tree.step 1112176324352 4398046511105 5 [13367,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,5,3,421,3,0,17] [(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,5,3,3,17] []))])),(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,13,3,0,5,3,3] [(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3] []))])),(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3] []))])),(1112176324351,(Tree.step 1112176324352 4398046511105 5 [13367,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,0,3,3,5,3,421,3,17] [(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,5,3,3,17,4421] []))])),(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,13,3,0,5,3,3,4421] [(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3,4421] []))])),(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part7 : Tree := (Tree.step 60597642329 2199023255553 5 [3,223,3,7,3,13367,11,3,82549,3,1511,3,97,3,65537,3,241,3,11,3,23,3,7,3,0,3,3,5,3,7,3,5,5,3,11,3,5,3,5,3,7,3,23,3,61,3,7,3,0,3,0,3,7,3,18583,3,0,661,3,23,3,0,3,5,3,67,3,3,0,3,5] [(277029565363,part8),(278044081087,(Tree.step 278044081088 4398046511105 5 [7,3,13367,3,3,1511,3,65537,3,7,11,3,23,3,3,0,3,2399,3,7,3,5,3,3,5,3,71,5,3,7,3,18583,3,0,3,3,0,3,67,3,5,3,5,3,619,3,5] [(558396211327,(Tree.step 558396211328 4398046511105 5 [3,13367,3,1511,3,3,7,23,3,3,2399,3,3,5,3,5,3,71,3,7,3,3,0,3,0,3,3,5,5,3,3,5,421,3] [(1103798157247,(Tree.step 1103798157248 4398046511105 5 [13367,3,1511,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,3,5,5,3,3,5,421,3,0] [(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,5,3,5,3] []))])),(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,5,3,5,3,4421] []))])),(1103798157247,(Tree.step 1103798157248 4398046511105 5 [13367,3,1511,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,3,5,5,3,3,5,0] [(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,5,3,5] []))])),(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,5,3,5,4421] []))])),(558396211327,part48),(1103798157247,(Tree.step 1103798157248 4398046511105 5 [13367,3,1511,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,3,13,0,3,0,3,5,5,3,0] [(1112176324351,(Tree.step 1112176324352 4398046511105 5 [13367,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,5,3,0,17] [(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,5,3,17] []))])),(2207596314493,(Tree.step 2207596314494 4398046511105 5 [3,3,7,3,2399,3,3,71,3,13,3,0,5,3] [(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3] []))])),(2233041526237,(Tree.step 2233041526238 4398046511105 5 [3,2399,3,3,71,3] []))])),(1112176324351,(Tree.step 1112176324352 4398046511105 5 [13367,3,3,7,23,3,3,2399,3,5,3,3,71,7,3,0,3,3,5,3,17] [(2199006445567,(Tree.step 2199006445568 4398046511105 5 [13367,3,3,7,3,2399,3,3,71,3,5,3,17,4421] []))])),(2199006445567,(Tree.step 2199006445568 2199006445568 5 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part71 : Tree := (Tree.step 2164293632 68719476737 4 [3,7,3,31,3,0,3,13,3,3,84313,3,7,3,29,3,8353,3,73,3,23,3,5,3,66943,3,5,3,2477,3,5,3,0,3,0,3,0,3,157,3,5,3,5,3,59,3,5,9241,3,5,3,17,0,3,181,3] [(4311744511,(Tree.step 4311744512 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,5,3,66943,3,3,2477,3,5,3,0,3,0,3,0,3,3,5,3,3,59,3,5,3,5,3,17,0,3,181,3,7,3,19] [(4328587261,(Tree.step 4328587262 137438953473 4 [7,3,31,3,223,3,13,3,11,3,84313,3,7,3,29,3,8353,3,241,73,3,23,3,5,3,66943,3,5,3,2477,3,5,3,0,3,0,3,3,0,3,7,3,5,3,7,3,3,59,3,5,3,3,5,3,17,3,7,3,19,3,54151,3,23,3] [(8655068671,(Tree.step 8655068672 137438953473 4 [3,31,3,223,13,3,11,84313,3,7,3,3,8353,3,241,73,3,23,3,3,66943,3,5,2477,3,5,3,5,3,7,3,59,3,5,3,5,3,17,3,3,19,3,54151,3,23,3,7,3,11] [])),(17377755067,(Tree.step 17377755068 137438953473 4 [31,3,223,3,11,7,3,8353,3,241,3,23,3,66943,3,5,3,5,3,3,7,3,3,5,3,3,17,3,19,3,23,3,47,3] [])),(34620274687,(Tree.step 34620274688 137438953473 4 [3,223,11,7,3,3,241,23,3,3,5,5,3,7,3,5,3,17,3,3,23,3,11483] []))])),(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,3,66943,3,2477,3,5,5,3,59,3,5,5,3,17,3,181,3,3,19,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,66943,3,3,5,3,3,5,3,17,3,19,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,3,5,5,17,3] []))])),(4328587261,(Tree.step 4328587262 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,5,3,66943,3,3,2477,3,5,0,3,0,3,0,3,3,5,3,3,59,3,5,3,5,3,17,54151,3,23] [(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,3,66943,3,2477,3,5,5,3,59,3,5,5,3,17,54151,3,23,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,66943,3,3,5,3,3,5,3,17,23,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,3,5,5,17,23] []))])),(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,3,66943,3,2477,3,5,5,3,59,3,5,5,3,17,3,181,3,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,66943,3,3,5,3,3,5,3,17,3,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,3,5,5,17,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part92 : Tree := (Tree.step 2164293632 34359738369 4 [3,7,3,31,0,3,13,3,84313,3,3,29,3,8353,73,3,3,5,3,66943,5,3,2477,3,3,0,3,3,0,157,3,5,5,3,59,3,0,3,181] [(4311744511,(Tree.step 4311744512 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,5,3,66943,3,2477,3,3,0,3,3,0,3,5,3,59,3,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,5,3,66943,3,3,2477,3,5,0,3,0,3,0,3,3,5,3,3,59,3,5,7,3,19,54151,3,23] [(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,3,66943,3,2477,3,5,5,3,59,3,5,3,19,54151,3,23,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,66943,3,3,5,3,3,5,19,23,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,3,5,5,23] []))])),(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,3,66943,2477,3,5,59,3,3,181,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,66943,3,3] []))])),(4328587261,(Tree.step 4328587262 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,5,3,66943,3,2477,3,0,3,3,0,3,5,3,59,3,54151,3] [(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,3,66943,2477,3,5,59,3,54151,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,66943,3,3] []))])),(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,3,66943,2477,3,5,59,3,3,181,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,66943,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part69 : Tree := (Tree.step 536866808 17179869185 4 [233,3,0,3,7,3,3,239,3,0,3,7,3,0,3,84313,3,13,3,29,3,73,3,17,3,5,3,3,5,3,2477,13,3,241,3,0,3,3,5,3,157,3,29,3,5,3,59] [(2147483647,(Tree.step 2147483648 34359738369 4 [3,7,3,31,3,0,3,13,0,3,84313,3,3,29,3,8353,73,3,3,5,3,66943,5,3,2477,3,241,3,0,3,3,0,3,157,3,5,5,3,59,3,9241,3,5,3] [(2164293631,part71),(4311744511,(Tree.step 4311744512 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,5,3,66943,3,2477,3,3,0,3,3,0,3,5,3,59,3,3,5,3,7,3] [(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,3,66943,2477,3,5,59,3,5,3,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,66943,3,3,3] []))])),(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,3,66943,2477,3,5,59,3,5,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,66943,3,3,3] []))])),(2164293631,part92),(4311744511,(Tree.step 4311744512 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,5,3,66943,3,2477,3,3,0,3,3,0,3,5,3,59,3,7,3] [(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,3,66943,2477,3,5,59,3,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,66943,3,3] []))])),(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,3,66943,2477,3,5,59,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part109 : Tree := (Tree.step 2147483648 17179869185 4 [3,7,3,3,0,3,0,3,84313,3,29,3,73,3,5,3,5,3,2477,241,3,0,3,3,761,3,3,157,3,9241,3,5] [(2164293631,(Tree.step 2164293632 17179869185 4 [3,7,3,0,3,3,84313,3,29,3,73,3,5,3,5,3,2477,3,0,3,3,761,3,157,3,9241,3,5,0,3] [(4311744511,(Tree.step 4311744512 17179869185 4 [7,3,3,3,84313,29,3,73,5,3,3,2477,3,0,3,761,3,3,3,5,0,3,7] [(4328587261,(Tree.step 4328587262 17179869185 4 [7,3,3,3,84313,29,3,73,5,3,3,2477,0,3,761,3,3,3,5,7,54151] [(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,5,54151] []))])),(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,5,3] []))])),(4328587261,(Tree.step 4328587262 17179869185 4 [7,3,3,3,84313,29,3,73,5,3,3,2477,0,3,761,3,3,3,5,54151] [(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,5,54151] []))])),(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,5,3] []))])),(4311744511,(Tree.step 4311744512 17179869185 4 [7,3,3,3,84313,29,3,73,5,3,3,2477,3,0,3,761,3,3,3,5,7] [(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,5] []))])),(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part6 : Tree := (Tree.step 268290896 8589934593 4 [3,233,3,0,3,7,23,3,239,3,0,3,7,3,0,3,11,3,13,3,29,5,3,17,3,5,3,5,3,3,13,3,241,3,3,0,3,7,3,761,0,3,5,3,157] [(269484013,part7),(536866807,part69),(2147483647,part109),(2164293631,(Tree.step 2164293632 17179869185 4 [3,7,3,0,3,3,84313,3,29,3,73,3,5,3,5,3,2477,3,0,3,3,761,3,157,3,0,3] [(4311744511,(Tree.step 4311744512 17179869185 4 [7,3,3,3,84313,29,3,73,5,3,3,2477,3,0,3,761,3,3,0,3,7] [(4328587261,(Tree.step 4328587262 17179869185 4 [7,3,3,3,84313,29,3,73,5,3,3,2477,0,3,761,3,3,7,54151] [(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,54151] []))])),(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,3] []))])),(4328587261,(Tree.step 4328587262 17179869185 4 [7,3,3,3,84313,29,3,73,5,3,3,2477,0,3,761,3,3,54151] [(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,54151] []))])),(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3,3] []))])),(4311744511,(Tree.step 4311744512 17179869185 4 [7,3,3,3,84313,29,3,73,5,3,3,2477,3,0,3,761,3,3,7] [(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,3,2477,3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part5 : Tree := (Tree.step 89695044 4294967297 3 [7,3,233,3,0,3,3,23,3,239,3,743,3,7,3,0,3,11,3,13,3,7,3,5,3,17,3,3,5,0,3,7,3,41,1489,3,13,3,241,31,3,0,3,7,3] [(134742007,part6),(536866807,(Tree.step 536866808 4294967297 3 [233,3,0,3,3,239,3,7,3,0,3,13,3,3,17,3,3,5,7,3,41,13,3,241,29,3,5] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,3,5,41,241,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3,5,5,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3,5,5] []))])),(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,3,5,41,241,3,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3,5,3,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3,5,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part4 : Tree := (Tree.step 38387476 1073741825 3 [3,7,3,233,3,11,3,23,3,3,743,3,7,223,3,11,3,0,3,11,3,8941,3,6131,3,1499,3,7,3,5,3,3,0,3,7,3,1489,3,13] [(67108351,part5),(134742007,(Tree.step 134742008 2147483649 3 [3,233,3,0,3,23,3,239,743,3,7,3,3,11,3,13,11,3,8941,3,3,1499,3,3,5,3,17,3,1489,3,13,3,0,3,5] [(269484013,(Tree.step 269484014 2147483649 3 [233,3,0,23,3,239,3,7,3,11,3,13,3,8941,3,1499,3,5,3,17,3,3,13,3,5,3] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part3 : Tree := (Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,191,3,2749,3,0,3,31,3,89,3,0,3,11,3,3,6131,3,5,3,7,3,5,23,3,0,3] [(16904431,part4),(67108351,(Tree.step 67108352 536870913 3 [3,7,3,233,11,3,23,3,743,3,223,3,11,3,2749,3,31,3,89,7,3,5,3,0,3,31,3,0] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,3,5,3,0,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,5,0] [(536866807,(Tree.step 536866808 536866808 3 [] []))])),(536866807,(Tree.step 536866808 536866808 3 [] []))])),(536866807,(Tree.step 536866808 536866808 3 [] []))])),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,11,3,3,3,5,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,3,5] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part2 : Tree := (Tree.step 6916635 268435457 3 [47,3,31,3,7,3,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,3,71,3,0,3,11,3,6131,17,3,5,3,7,3] [(16842751,part3),(16904431,(Tree.step 16904432 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,0,3,11,3,3,6131,3,5,3,7,3,5,37,3,1489,3] [(67108351,(Tree.step 67108352 536870913 3 [3,7,3,233,11,3,23,3,743,3,223,3,11,7,3,5,3,1489,3,31,3,0] [(536866807,(Tree.step 536866808 536866808 3 [] []))]))])),(67108351,(Tree.step 67108352 268435457 3 [3,7,3,11,3,3,743,223,3,3,2749,31,3,7,3,31,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part161 : Tree := (Tree.step 19758092390 1099511627777 4 [31,3,223,3,7,3,3,11,3,82549,3,7,3,97,3,65537,3,241,3,11,3,23,3,7,3,0,3,263,3,0,3,0,11,3,7,3,71,3,3,23,3,229,3,13,19,3,11,3,7,3,3011,3,0,7,3,10709,3,0,3,241,3,3109,3,3,61,3,19,3,13,3,7,3,5,3,7,3,5,3,3,5,3,23,3,5,3,17,3,5,3,7,83,3,5,3,3,96097,3,13,3,71,3,233,3,3,11,3,1621,3,1109,3] [(266287972351,(Tree.step 266287972352 1099511627777 4 [3,7,3,82549,3,3,65537,11,3,3,0,3,0,3109,3,3,5,3,3,5,3,7,13,3,1621,3,19,3] [(551903264767,(Tree.step 551903264768 1099511627777 4 [3,3,65537,3,0,3,7,3,3,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,7,3] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,7,3] []))])),(551903264767,(Tree.step 551903264768 1099511627777 4 [3,3,65537,3,0,0,3,13,3,0,3,5,7,3,3,3,3,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,3,5,7,3,3,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,13,3,3,5,7,3,3,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part159 : Tree := (Tree.step 2147483648 68719476737 4 [3,7,3,31,3,3,0,3,13,3,0,3,84313,3,7,3,29,3,8353,3,73,3,23,13,3,227,3,263,3,107,3,11,3,41,3,53,3,23,3,7,3,19,3,41,3,11,3,7,3,105337,3,11,3,47,3,61,241,3,0,3,0,3,0,3,7,3,2543,3,17,3,17,3,5,3,5,9241,3,5,3,17] [(2164293631,(Tree.step 6018606873 274877906945 4 [7,3,31,3,223,3,3,13,3,11,3,84313,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,227,3,263,3,0,107,3,11,3,7,3,3,53,3,23,3,229,7,3,19,3,11,3,3011,11,3,7,3,10709,3,105337,3,241,3,3,47,3,61,3,19,3,0,3,0,3,23,3,0,3,7,3,3,2543,3,17,3,7,3,17,3,5,3,7,3,5,3,23,3,5,3,17,3,5,83,3,3,181,3,96097,3,71,3] [(8655068671,part161),(17377755067,(Tree.step 17377755068 549755813889 4 [31,3,223,3,7,3,11,3,82549,7,3,97,3,8353,3,241,3,11,3,23,3,7,3,3,263,3,0,3,11,3,7,3,71,3,23,3,229,3,19,3,11,3,7,3011,3,7,3,10709,3,3,241,3,3109,3,61,3,19,3,3,7,5,3,7,3,5,5,3,23,3,3,17,3,5,3,83,3,5,3,96097,3,13,71,3,233,47,3,5,3] [(266287972351,(Tree.step 266287972352 549755813889 4 [3,7,82549,3,11,3,3,3109,3,5,5,3,13,3,19] []))])),(34620274687,(Tree.step 34620274688 274877906945 4 [3,223,3,11,3,7,3,97,3,241,3,23,3,7,263,3,0,3,7,3,23,3,229,3,11,3,3011,3,10709,3,241,3,61,3,19,3,3,7,3,5,3,23,17,3,5,83,3,3,96097,3,71,3,11483,3] [(266287972351,(Tree.step 266287972352 266287972352 4 [] []))])),(266287972351,(Tree.step 266287972352 266287972352 4 [] []))])),(4311744511,(Tree.step 4311744512 137438953473 4 [7,3,31,3,223,3,13,3,11,3,84313,3,7,3,29,3,8353,3,241,73,3,23,3,3,227,3,263,3,107,3,11,3,7,3,53,3,23,3,7,3,19,3,11,11,3,7,3,3,105337,3,241,3,47,3,61,3,3,0,3,0,3,3,0,3,7,3,2543,3,17,3,17,3,5,3,7,5,3,3,5,3,17,3,83,7,3,19,3] [(8655068671,(Tree.step 8655068672 137438953473 4 [3,31,3,223,13,3,11,84313,3,7,3,3,8353,3,241,73,3,23,3,227,3,263,3,3,11,3,7,53,3,23,3,3,19,3,11,3,7,3,3,105337,3,241,47,3,61,3,3,5,3,7,5,3,5,3,17,3,83,3,19,3,7,3,11] [])),(17377755067,(Tree.step 17377755068 137438953473 4 [31,3,223,3,11,7,3,8353,3,241,3,23,3,3,263,3,11,3,7,3,23,3,19,3,11,7,3,3,241,3,61,3,5,3,7,5,3,3,17,3,83,19,3,47,3] [])),(34620274687,(Tree.step 34620274688 137438953473 4 [3,223,11,7,3,3,241,23,3,263,3,3,7,23,3,3,11,3,3,241,61,3,3,7,5,3,17,3,83,3,11483] []))])),(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,227,3,263,3,11,3,53,3,23,3,19,3,3,7,3,105337,3,47,3,61,3,5,3,5,5,3,17,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,3,263,11,3,3,23,19,3,7,3,3,61,5,3,5,3,17,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,263,3,23,3,3,61,3,5,17] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part194 : Tree := (Tree.step 266287972352 1099511627777 4 [3,7,3,82549,3,3,65537,11,3,3,0,3,0,3109,3,3,5,3,3,3,0,1621,3,0,3,19,3] [(275951648701,(Tree.step 275951648702 1099511627777 4 [7,3,82549,3,3,65537,11,3,3,0,0,3109,3,5,3,3,3,0,1621,3,19,3,113] [(551903264767,(Tree.step 551903264768 1099511627777 4 [3,3,65537,3,0,3,0,3,3,113] [(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,3,3] [(558396211327,(Tree.step 558396211328 2199023255553 5 [3,13367,1511,3,23,3,3,17,17,7,3,330887,3,31,257,421] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,3,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(551903264767,(Tree.step 551903264768 1099511627777 4 [3,3,65537,3,0,3,0,3,3,3] [(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,3,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,3,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part211 : Tree := (Tree.step 551903264768 1099511627777 4 [3,3,65537,3,0,0,3,13,3,0,3,5,0,7,3,3,113] [(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,0,3,13,3,0,3,5,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,3,5,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,3,5,7,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part210 : Tree := (Tree.step 275951648702 1099511627777 4 [7,3,82549,3,3,65537,11,3,3,0,3,0,71,3,3,13,7,3,3,0,0,3109,3,3,13,7,3,5,3,3,3,5,3,0,3,7,1621,3,1109,3,113] [(551903264767,part211),(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,0,3,13,3,0,13,3,3,5,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,13,3,3,5,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,13,3,3,5,7,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part234 : Tree := (Tree.step 551903264768 1099511627777 4 [3,3,65537,3,0,0,3,13,3,0,3,5,0,7,3,3,3] [(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,0,3,13,3,0,3,5,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,3,5,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,3,5,7,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part193 : Tree := (Tree.step 137975824352 1099511627777 4 [3,7,3,3,82549,3,97,3,65537,3,11,3,7,3,0,0,3,0,3,71,3,229,3,13,3,7,3,3011,3,0,3,0,3,3109,3,19,3,13,3,7,3,3,5,3,3,23,3,5,13,3,0,41,3,7,3,1621,3,1109,3,0,3] [(266287972351,part194),(275951648701,part210),(551903264767,part234),(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,0,3,13,3,0,13,3,3,5,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,13,3,3,5,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,13,3,3,5,7,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part265 : Tree := (Tree.step 551903264768 1099511627777 4 [3,3,65537,3,0,0,3,13,3,0,3,5,7,0,0,7,3,3] [(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,0,3,13,3,0,3,5,0,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,3,5,0,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1069312638727,(Tree.step 1069312638728 1069312638728 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1069312638727,(Tree.step 1069312638728 1069312638728 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,3,5,0,7,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1069312638727,(Tree.step 1069312638728 1069312638728 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1069312638727,(Tree.step 1069312638728 1069312638728 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part192 : Tree := (Tree.step 18752397109 1099511627777 4 [31,3,223,3,7,3,3,11,3,82549,3,7,3,97,3,65537,3,241,3,11,3,23,3,7,3,0,3,263,3,0,3,0,11,3,7,3,71,3,3,23,3,229,3,13,19,3,11,3,7,3,3011,3,0,7,3,10709,3,0,3,241,3,3109,3,3,61,3,19,3,13,3,7,3,5,3,7,3,5,3,3,5,3,23,3,5,19,3,0,3,7,11,3,0,23,3,13,3,0,41,3,7,3,11,3,1621,3,1109,3] [(137975824351,part193),(266287972351,(Tree.step 266287972352 1099511627777 4 [3,7,3,82549,3,3,65537,11,3,3,0,3,0,3109,3,3,5,3,3,3,7,3,0,1621,3,19,3] [(551903264767,(Tree.step 551903264768 1099511627777 4 [3,3,65537,3,0,3,7,0,3,3] [(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,3,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,3,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,3,3] []))])),(551903264767,part265),(554059169407,(Tree.step 554059169408 1099511627777 4 [3,65537,3,0,0,3,13,3,0,13,3,3,5,0,3] [(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,13,3,3,5,0,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1069312638727,(Tree.step 1069312638728 1069312638728 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1069312638727,(Tree.step 1069312638728 1069312638728 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(558396211327,(Tree.step 558396211328 1099511627777 4 [3,0,3,13,3,0,13,3,3,5,0,7,3] [(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1069312638727,(Tree.step 1069312638728 1069312638728 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])),(1065151889407,(Tree.step 1065151889408 1065151889408 4 [] [])),(1069312638727,(Tree.step 1069312638728 1069312638728 4 [] [])),(1081892659447,(Tree.step 1081892659448 1081892659448 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part191 : Tree := (Tree.step 5921863993 274877906945 4 [7,3,31,3,223,3,3,13,3,11,3,84313,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,227,3,263,3,0,107,3,11,3,7,3,3,53,3,23,3,229,7,3,19,3,11,3,3011,11,3,7,3,10709,3,105337,3,241,3,3,47,3,61,3,19,3,0,3,0,3,23,3,0,3,7,3,3,2543,3,17,3,7,3,17,3,5,3,7,3,5,3,23,7,3,19,3,0,11,54151,3,23,3,13,41] [(8655068671,part192),(17377755067,(Tree.step 17377755068 549755813889 4 [31,3,223,3,7,3,11,3,82549,7,3,97,3,8353,3,241,3,11,3,23,3,7,3,3,263,3,0,3,11,3,7,3,71,3,23,3,229,3,19,3,11,3,7,3011,3,7,3,10709,3,3,241,3,3109,3,61,3,19,3,3,7,5,3,7,3,5,5,3,23,3,19,3,0,3,11,3,23,3,13,3,41,3,47,3,5,3] [(137975824351,(Tree.step 137975824352 549755813889 4 [3,7,3,82549,97,3,3,11,7,3,0,3,3,71,229,3,3,7,3011,3,3,3,3109,19,3,3,7,3,5,23,3,13,3,41,3,5,3,0] [(266287972351,(Tree.step 266287972352 549755813889 4 [3,7,82549,3,11,3,3,3109,3,5,3,3,0,19] [(275951648701,(Tree.step 275951648702 549755813889 4 [7,82549,3,11,3,3109,5,3,3,19] []))])),(275951648701,(Tree.step 275951648702 549755813889 4 [7,82549,3,11,3,3,71,3,7,3,3109,3,7,5,3,3,3,3] []))])),(266287972351,(Tree.step 266287972352 549755813889 4 [3,7,82549,3,11,3,3,3109,3,5,3,3,3,19] []))])),(34620274687,(Tree.step 34620274688 274877906945 4 [3,223,3,11,3,7,3,97,3,241,3,23,3,7,263,3,0,3,7,3,23,3,229,3,11,3,3011,3,10709,3,241,3,61,3,19,3,3,7,3,5,3,23,3,0,11,23,3,13,41,11483,3] [(137975824351,(Tree.step 137975824352 274877906945 4 [3,3,97,3,7,0,3,229,3,3011,3,19,3,3,23,13,41,3] [(266287972351,(Tree.step 266287972352 274877906945 4 [3,3] []))])),(266287972351,(Tree.step 266287972352 266287972352 4 [] []))])),(137975824351,(Tree.step 137975824352 274877906945 4 [3,3,97,3,7,0,3,229,3,3011,3,19,3,23,3,7,3,3,23,13,41] [(266287972351,(Tree.step 266287972352 266287972352 4 [] []))])),(266287972351,(Tree.step 266287972352 266287972352 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part190 : Tree := (Tree.step 4311744512 137438953473 4 [7,3,31,3,223,3,13,3,11,3,84313,3,7,3,29,3,8353,3,241,73,3,23,3,3,227,3,263,3,107,3,11,3,7,3,53,3,23,3,7,3,19,3,11,11,3,7,3,3,105337,3,241,3,47,3,61,3,3,0,3,0,3,3,0,3,7,3,2543,3,17,3,17,3,5,3,7,5,3,0,3,181,3,96097,71,7,3,19,3] [(4328587261,part191),(8655068671,(Tree.step 8655068672 137438953473 4 [3,31,3,223,13,3,11,84313,3,7,3,3,8353,3,241,73,3,23,3,227,3,263,3,3,11,3,7,53,3,23,3,3,19,3,11,3,7,3,3,105337,3,241,47,3,61,3,3,5,3,7,5,3,3,181,3,96097,71,3,19,3,7,3,11] [])),(17377755067,(Tree.step 17377755068 137438953473 4 [31,3,223,3,11,7,3,8353,3,241,3,23,3,3,263,3,11,3,7,3,23,3,19,3,11,7,3,3,241,3,61,3,5,3,7,5,3,3,96097,71,19,3,47,3] [])),(34620274687,(Tree.step 34620274688 137438953473 4 [3,223,11,7,3,3,241,23,3,263,3,3,7,23,3,3,11,3,3,241,61,3,3,7,5,3,3,96097,71,3,11483] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part189 : Tree := (Tree.step 2164293632 68719476737 4 [3,7,3,31,3,0,3,13,3,3,84313,3,7,3,29,3,8353,3,73,3,23,13,3,227,3,263,3,107,3,11,3,41,3,53,3,23,3,7,3,19,3,3,11,3,7,3,105337,3,11,3,47,3,61,3,0,3,0,3,0,3,7,3,2543,3,17,3,17,3,5,3,5,0,3,181,3] [(4311744511,part190),(4328587261,(Tree.step 4328587262 137438953473 4 [7,3,31,3,223,3,13,3,11,3,84313,3,7,3,29,3,8353,3,241,73,3,23,3,3,227,3,263,3,107,3,11,3,7,3,53,3,23,3,7,3,19,3,11,11,3,7,3,3,105337,3,241,3,47,3,61,3,0,3,0,3,3,0,3,7,3,2543,3,17,3,17,3,5,3,7,5,3,54151,3,23,3] [(8655068671,(Tree.step 8655068672 137438953473 4 [3,31,3,223,13,3,11,84313,3,7,3,3,8353,3,241,73,3,23,3,227,3,263,3,3,11,3,7,53,3,23,3,3,19,3,11,3,7,3,3,105337,3,241,47,3,61,3,3,5,3,7,5,3,54151,3,23,3,7,3,11] [])),(17377755067,(Tree.step 17377755068 137438953473 4 [31,3,223,3,11,7,3,8353,3,241,3,23,3,3,263,3,11,3,7,3,23,3,19,3,11,7,3,3,241,3,61,3,5,3,7,5,3,23,3,47,3] [])),(34620274687,(Tree.step 34620274688 137438953473 4 [3,223,11,7,3,3,241,23,3,263,3,3,7,23,3,3,11,3,3,241,61,3,3,7,5,3,23,3,11483] []))])),(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,227,3,263,3,11,3,53,3,23,3,19,3,3,7,3,105337,3,47,3,61,3,5,3,5,3,181,3,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,3,263,11,3,3,23,19,3,7,3,3,61,5,3,5,3,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,263,3,23,3,3,61,3,5,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part158 : Tree := (Tree.step 1073733344 34359738369 4 [3,0,3,7,3,31,239,3,0,3,13,3,0,3,84313,3,13,3,29,3,8353,73,3,3,13,3,227,3,7,3,107,3,11,3,41,3,53,3,23,3,7,3,19,3,41,3,11,3,3,105337,3,11,3,47,3,3,241,3,0,3,3,0,3,7,3,2543,3,5,3,17,3,5] [(2147483647,part159),(2164293631,part189),(4311744511,(Tree.step 4311744512 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,3,227,3,263,107,3,11,3,3,53,3,23,7,3,19,3,11,3,7,3,105337,3,3,47,3,61,3,0,3,0,3,0,3,3,2543,3,17,17,3,5,3,5,7,3,19] [(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,227,3,263,3,11,3,53,3,23,3,19,3,3,7,3,105337,3,47,3,61,3,5,3,5,3,19,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,3,263,11,3,3,23,19,3,7,3,3,61,5,3,5,19,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,263,3,23,3,3,61,3,5] []))])),(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,227,3,3,11,53,3,3,19,3,3,105337,47,3,3,5,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part326 : Tree := (Tree.step 2164293632 34359738369 4 [3,7,3,31,0,3,13,3,84313,3,3,29,3,8353,73,3,13,3,227,3,3,107,3,11,41,3,53,3,3,7,3,19,3,11,3,3,105337,11,3,47,3,3,0,3,3,0,7,3,2543,3,5,3,17,3,3,3,5,3,7,9241,3,5,3,0,3,181] [(4311744511,(Tree.step 4311744512 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,3,227,3,263,107,3,11,3,3,53,3,23,7,3,19,3,11,3,7,3,105337,3,3,47,3,61,3,0,3,0,3,0,3,3,2543,3,17,3,17,3,5,3,5,5,3,7,3,3,5,3,17,0,3,181,3,7,3,19] [(4328587261,(Tree.step 4328587262 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,3,227,3,263,107,3,11,3,3,53,3,23,7,3,19,3,11,3,7,3,105337,3,3,47,3,61,0,3,0,3,0,3,3,2543,3,17,3,17,3,5,3,5,5,3,7,3,3,5,3,17,7,3,19,54151,3,23] [(8655068671,(Tree.step 8655068672 137438953473 4 [3,31,3,223,13,3,11,84313,3,7,3,3,8353,3,241,73,3,23,3,227,3,263,3,3,11,3,7,53,3,23,3,3,19,3,11,3,7,3,3,105337,3,241,47,3,61,3,17,3,5,3,3,5,3,3,7,3,5,5,3,17,3,83,3,19,3,54151,3,23,3,7,3,11] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,3,263,11,3,3,23,19,3,7,3,3,61,3,5,5,7,3,3,17,19,23,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,263,3,23,3,3,61,5,3,17,23] []))])),(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,227,3,263,3,11,3,53,3,23,3,19,3,3,7,3,105337,3,47,3,61,17,3,5,3,5,3,7,3,5,3,17,3,181,3,3,19,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,3,263,11,3,3,23,19,3,7,3,3,61,3,5,5,7,3,3,17,3,19,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,263,3,23,3,3,61,5,3,17,3] []))])),(4328587261,(Tree.step 4328587262 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,3,227,3,263,107,3,11,3,3,53,3,23,7,3,19,3,11,3,7,3,105337,3,3,47,3,61,0,3,0,3,0,3,3,2543,3,17,3,17,3,5,3,5,5,3,7,3,3,5,3,17,54151,3,23] [(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,227,3,263,3,11,3,53,3,23,3,19,3,3,7,3,105337,3,47,3,61,17,3,5,3,5,3,7,3,5,3,17,54151,3,23,7,3] [])),(17377755067,(Tree.step 17377755068 68719476737 4 [31,3,3,7,8353,3,3,23,3,263,11,3,3,23,19,3,7,3,3,61,3,5,5,7,3,3,17,23,47] [])),(34620274687,(Tree.step 34620274688 68719476737 4 [3,7,3,23,263,3,23,3,3,61,5,3,17,23] []))])),(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,227,3,263,3,11,3,53,3,23,3,19,3,3,7,3,105337,3,47,3,61,17,3,5,3,5,3,7,3,5,3,17,3,181,3,7,3] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,3,7,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part346 : Tree := (Tree.step 2164293632 34359738369 4 [3,7,3,31,0,3,13,3,84313,3,3,29,3,8353,73,3,13,3,227,3,3,107,3,11,41,3,53,3,3,7,3,19,3,11,3,3,105337,11,3,47,3,3,0,3,3,0,7,3,2543,3,5,3,17,3,3,3,5,3,7,0,3,181] [(4311744511,(Tree.step 4311744512 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,3,227,3,107,3,11,3,53,3,7,3,19,11,3,3,105337,3,47,3,3,0,3,3,0,3,2543,3,3,17,3,3,5,3,7,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,3,227,3,107,3,11,3,53,3,7,3,19,11,3,3,105337,3,47,3,0,3,3,0,3,2543,3,3,17,3,3,5,3,7,7,3,54151,3] [(8655068671,(Tree.step 8655068672 68719476737 4 [3,31,3,13,3,84313,3,7,3,8353,3,73,3,23,227,3,263,3,11,3,53,3,23,3,19,3,3,7,3,105337,3,47,3,61,17,3,5,3,5,3,7,3,3,19,54151,3,23,7,3] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,3,7] []))])),(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,227,3,3,11,53,3,3,19,3,3,105337,47,3,17,3,3,3,7,3,181,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,3,7] []))])),(4328587261,(Tree.step 4328587262 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,3,227,3,107,3,11,3,53,3,7,3,19,11,3,3,105337,3,47,3,0,3,3,0,3,2543,3,3,17,3,3,5,3,7,54151,3] [(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,227,3,3,11,53,3,3,19,3,3,105337,47,3,17,3,3,3,7,54151,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,3,7] []))])),(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,227,3,3,11,53,3,3,19,3,3,105337,47,3,17,3,3,3,7,3,181,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part157 : Tree := (Tree.step 493781528 17179869185 4 [233,3,0,3,7,3,3,239,3,0,3,7,3,0,3,84313,3,13,3,29,3,73,3,79,3,13,3,227,317,3,7,3,107,3,3,131,3,41,3,53,3,23,3,7,3,7,3,41,3,11,3,577,3,11,3,47,13,3,241,3,0,3,5531,3,7,3,2543,3,0,3,5,3,17,607,3,5,3] [(1073733343,part158),(2147483647,(Tree.step 2147483648 34359738369 4 [3,7,3,31,3,0,3,13,0,3,84313,3,3,29,3,8353,73,3,13,3,227,3,3,107,3,11,41,3,53,3,3,7,3,19,41,3,11,3,3,105337,11,3,47,3,241,3,0,3,3,0,7,3,2543,3,5,3,17,3,3,3,5,3,7,9241,3,5,3] [(2164293631,part326),(4311744511,(Tree.step 4311744512 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,3,227,3,107,3,11,3,53,3,7,3,19,11,3,3,105337,3,47,3,3,0,3,3,0,3,2543,3,3,17,3,3,5,3,7,3,5,3,7,3] [(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,227,3,3,11,53,3,3,19,3,3,105337,47,3,17,3,3,3,7,5,3,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,3,7,3] []))])),(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,227,3,3,11,53,3,3,19,3,3,105337,47,3,17,3,3,3,7,5,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,3,7,3] []))])),(2164293631,part346),(4311744511,(Tree.step 4311744512 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,3,227,3,107,3,11,3,53,3,7,3,19,11,3,3,105337,3,47,3,3,0,3,3,0,3,2543,3,3,17,3,3,5,3,7,7,3] [(8655068671,(Tree.step 8655068672 34359738369 4 [3,31,13,84313,3,3,8353,73,3,227,3,3,11,53,3,3,19,3,3,105337,47,3,17,3,3,3,7,3,7] [])),(17377755067,(Tree.step 17377755068 34359738369 4 [31,8353,3,3,11,3,19,3,3,7] []))])),(8655068671,(Tree.step 8655068672 17179869185 4 [3,84313,3,73,227,3,53,3,3,47,17,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part156 : Tree := (Tree.step 31419129 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,19,3,0,3,79,7,3,8837,3,317,3,3,19,3,13,3,131,3,0,3,229,3,7,3,17,3,107,23,3,0,3,7,577,37,3,1489,3,13,5531] [(33554167,part157),(134742007,(Tree.step 134742008 2147483649 3 [3,233,3,0,3,23,3,239,743,3,7,3,3,11,3,13,0,3,79,3,3,317,3,7,13,3,131,3,3,23,3,7,3,31,17,3,107,3,1489,3,13,3,5531,3,0,3,5] [(260046847,(Tree.step 260046848 2147483649 3 [3,233,3,0,23,3,239,3,7,3,11,3,13,3,7,3,31,3,13,3,0,3,5,7,3,5] [(269484013,(Tree.step 269484014 2147483649 3 [233,3,0,23,3,239,3,7,3,11,3,13,7,3,31,3,13,3,7,3,5,5,3] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(269484013,(Tree.step 269484014 2147483649 3 [233,3,0,23,3,239,3,7,3,11,3,13,3,79,3,317,3,7,3,131,3,3,23,7,3,31,3,107,3,3,13,3,5531,3,5,3] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(260046847,(Tree.step 260046848 1073741825 3 [3,233,3,23,3,3,7,11,3,3,7,3,3,7,3,13,7,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part372 : Tree := (Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,0,3,3,317,13,3,11,3,3,1049,5,3,0] [(260046847,(Tree.step 260046848 1073741825 3 [3,233,3,23,3,3,7,11,3,3,7,89,3,0,5,3,0,0,3,7,3] [(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,7,89,3,0,3,0,7,3,5] [(543054877,(Tree.step 543054878 1073741825 3 [3,3,0,3] [(1073733343,(Tree.step 1073733344 1073733344 3 [] []))])),(1073733343,(Tree.step 1073733344 1073733344 3 [] []))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,0,3] [(1073733343,(Tree.step 1073733344 1073733344 3 [] []))])),(1073733343,(Tree.step 1073733344 1073733344 3 [] []))])),(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,7,89,3,0,3,79,317,3,3,131,3,3,0,1049,3,3,0,5] [(543054877,(Tree.step 543054878 1073741825 3 [3,3,79,3,131,3,0] [(1073733343,(Tree.step 1073733344 1073733344 3 [] []))])),(1043996671,(Tree.step 1043996672 1043996672 3 [] [])),(1073733343,(Tree.step 1073733344 1073733344 3 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part155 : Tree := (Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,191,3,2749,3,0,3,31,3,89,3,19,3,0,3,7,3,8837,3,317,3,19,3,13,3,3,17,3,11,3,3,7,3,1049,0,3,229,3,7,17,3,23,3,0,3] [(16904431,part156),(33554167,(Tree.step 33554168 536870913 3 [31,3,7,3,233,3,11,3,23,41,3,743,3,3,223,3,11,191,3,2749,3,3,31,3,89,19,3,0,3,3,8837,3,317,19,3,13,3,17,3,11,3,3,7,3,1049,23,3,0,3,17,3,5,3] [(134742007,part372),(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,89,3,5,3,7] []))])),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,0,3,3,317,13,3,11,3,3,1049,3,7,17,3,0] [(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,89,3,7,0,7] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,7,7] []))])),(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,3,317,3,3,1049,7,3] []))])),(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,89,3,7,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part154 : Tree := (Tree.step 6650857 268435457 3 [47,3,31,3,7,3,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,3,23,3,19,3,0,1777,3,7,3,8837,3,3,1607,3,19,3,13,3,227,3,17,3,11,3,7,3,7,3,0,3,229,3,17] [(16842751,part155),(16904431,(Tree.step 16904432 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,19,3,0,3,7,3,8837,3,317,3,19,3,13,3,0,3,229,3,7,17,3,37,3,1489,3] [(33554167,(Tree.step 33554168 536870913 3 [31,3,7,3,233,3,11,3,23,41,3,743,3,3,223,3,11,19,3,0,3,3,8837,3,317,19,3,13,3,37,3,1489,3,17,3,5,3] [(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,5,3,7] []))])),(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,7,3,7] []))])),(33554167,(Tree.step 33554168 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,191,3,2749,3,31,3,19,3,0,3,8837,3,19,3,13,17,3,11,3,7,3,17,3,5] [(260046847,(Tree.step 260046848 260046848 3 [] []))])),(260046847,(Tree.step 260046848 260046848 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part402 : Tree := (Tree.step 67108352 536870913 3 [3,7,3,233,11,3,23,3,743,3,223,3,11,3,0,3,8837,3,317,3,13,3,3,23,3,83,3,3,0,3,31,3,0] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,0,3,3,317,13,3,23,3,83,3,3,0,0] [(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,3,0,0,7] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3,0,7] [(536866807,(Tree.step 536866808 536866808 3 [] []))])),(536866807,(Tree.step 536866808 536866808 3 [] []))])),(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3,317,3,3,3,0] [(536866807,(Tree.step 536866808 536866808 3 [] []))])),(536866807,(Tree.step 536866808 536866808 3 [] []))])),(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,3,3,0,7] [(536866807,(Tree.step 536866808 536866808 3 [] []))])),(536866807,(Tree.step 536866808 536866808 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part399 : Tree := (Tree.step 6572348 268435457 3 [47,3,31,3,7,3,3,0,3,11,3,7,3,41,3,743,3,223,3,3,23,3,19,3,0,1777,3,7,3,8837,3,3,1607,3,19,3,13,3,71,3,0,3,11,3,6131,0,3,29,3,7,3,7,3,5,3,23,83] [(8126401,(Tree.step 34367902 1073741825 3 [3,7,3,233,3,11,3,23,3,3,743,3,7,223,3,11,3,3,23,3,5,89,3,23,3,11] [])),(16842751,(Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,19,3,0,3,7,3,8837,3,317,3,19,3,13,3,3,0,3,11,3,3,6131,3,29,3,7,3,173,3,5,3,23,3,83,3,23,3,0,3] [(67108351,part402),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,0,3,3,317,13,3,11,3,3,3,173,23,3,83,3,0] [(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,11,3,3,3,0,7] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3,3,7] []))])),(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3,317,3,3,173,3,3] []))])),(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,11,3,3,3,3,7] []))])),(67108351,(Tree.step 67108352 268435457 3 [3,7,3,11,3,3,743,223,3,3,0,8837,3,3,13,3,23,83,31,3] [(260046847,(Tree.step 260046848 260046848 3 [] []))])),(260046847,(Tree.step 260046848 260046848 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part422 : Tree := (Tree.step 8126402 134217729 3 [47,3,31,3,7,3,0,3,11,7,3,41,3,3,223,7,3,191,3,3,0,3,31,0,3,89,3] [(16252801,(Tree.step 16252802 134217729 3 [3,31,3,7,0,3,11,3,41,3,3,223,3,191,3,0,3,31,23,3,139] [(16842751,(Tree.step 16842752 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,191,3,2749,0,3,31,3,23,3,139,3,23,3,0] [(16904431,(Tree.step 16904432 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,23,3,139,3,587,23,3,0,3,37,3,1489,3] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,587,1489,3,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,587,3] []))]))])),(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,3] []))])),(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,23,3,139,3,37,3,1489] []))])),(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,191,3,0,3,31,3,89,3,23,3] [(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,3,89,3,23,23,3,0,37,3,1489] [(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,23,1489] []))]))])),(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,89,3,37,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part1 : Tree := (Tree.step 2572169 67108865 3 [3,47,3,31,3,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,1567,3,23,3,19,3,1777,3,7,3,0,3,1607,3,19,181,3,227,3,17,3,0,3,71,3,0,0,3,29,3] [(4095037,part2),(4194271,part154),(4226107,part399),(8126401,part422),(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,191,3,0,3,31,3,19,3,7,3,8837,3,19,3,3,17,3,3,7,3,0,3,3,29,3,7,23,3] [(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,19,3,7,3,8837,3,19,3,3,0,3,3,29,3,7,23,3,37,3] [(67108351,(Tree.step 67108352 134217729 3 [3,7,11,3,223,3,8837,3,3,3,31] []))])),(67108351,(Tree.step 67108352 134217729 3 [3,7,11,3,223,3,31,3,8837,3,3,7,3,31] []))])),(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,19,3,7,3,8837,3,19,3,3,0,3,3,29,3,7,37,3] [(67108351,(Tree.step 67108352 134217729 3 [3,7,11,3,223,3,8837,3,3,31] []))])),(67108351,(Tree.step 67108352 67108352 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part451 : Tree := (Tree.step 16252862 268435457 3 [3,31,3,7,3,0,3,11,3,3,41,3,743,3,223,3,3,191,3,2749,0,3,31,3,3,5,3,13,3,37,3,23,3] [(16842751,(Tree.step 27304538 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,191,3,2749,3,7,3,31,3,89,3,0,5,3,13,3,5,3,5,3,37,3,23,3,7,3,23,3,0,3,7] [(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,3,7,3,89,3,0,3,5,3,5,3,3,7,3,0,3] [(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,7,89,3,0,5,5,3,7,3,5] [(543054877,(Tree.step 543054878 2147483649 3 [3,0,239,3,3,13,3,0,3,19753,3,17] [(1082142703,(Tree.step 1082142704 2147483649 3 [0,3,13,19753,17] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))]))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,3] []))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,3] []))])),(16904431,(Tree.step 27143978 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,5,3,13,3,5,3,5,3,37,3,23,3,7,3,37,3,1489,3,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part466 : Tree := (Tree.step 269484014 4294967297 3 [233,3,0,3,23,3,239,3,3,7,3,0,11,3,13,3,5,3,367,5,3,0,3,3,13,3,241,5,3,0,3,5,3,7] [(1082142703,(Tree.step 1082142704 4294967297 3 [0,3,3,3,0,13,3,241,0,3,7,5] [(2080366303,(Tree.step 2080366304 4294967297 3 [0,3,3,0,3,241,7,5,5] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,241,7,5,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,5,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,5] []))])),(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,241,3,7,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3] []))])),(2080366303,(Tree.step 2080366304 4294967297 3 [0,3,3,0,3,367,3,241,7,5] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,367,3,241,7,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,5,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,5] []))])),(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,367,3,241,3,7,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part464 : Tree := (Tree.step 65011448 2147483649 3 [3,7,3,233,3,0,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,3,13,3,5,3,3,5,3,0,3,0,3,7,3,3,1489,3,13,3,7,3,5,3,0] [(134742007,(Tree.step 134742008 2147483649 3 [3,233,3,0,3,23,3,239,743,3,7,3,3,11,3,13,3,5,3,3,5,3,0,1489,3,13,3,3,5,3,0,0,3,5] [(269484013,part466),(1082142703,(Tree.step 1082142704 2147483649 3 [0,3,13,0] [(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(1082142703,(Tree.step 1082142704 2147483649 3 [0,3,13,0] [(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part463 : Tree := (Tree.step 25643992 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,5,3,13,3,5,3,5,3,3,0,3,0,3,2063,23,3,0,3,7,37,3,1489,3,13] [(65011447,part464),(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,3,5,3,5,3,0,3,2063,1489,3,13,0,3] [(260045791,(Tree.step 260045792 1073741825 3 [3,233,3,23,3,3,7,11,3,3,5,5,3,3,13,0,3,347,3] [(269484013,(Tree.step 269484014 2147483649 3 [233,3,0,23,3,239,3,7,3,11,3,13,5,3,5,3,0,3,13,3,347,3,13,5,3] [(1082142703,(Tree.step 1082142704 2147483649 3 [0,3,13,13] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))]))])),(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,5,5,3,3,2063,3,13,5] []))])),(260045791,(Tree.step 260045792 1073741825 3 [3,233,3,23,3,3,7,11,3,3,5,5,3,3,7,3,13,347,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part462 : Tree := (Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,191,3,2749,3,0,3,31,3,89,5,3,13,3,3,5,3,0,3,0,3,23,3,0,3] [(16904431,part463),(65011447,(Tree.step 65011448 536870913 3 [3,7,3,233,11,3,23,3,743,3,223,3,11,3,2749,3,31,3,89,3,13,3,3,5,3,0,3,7,3,5] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,3,3,5,3,5,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,5,5] []))]))])),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,3,3,5,0,3,0] [(260045791,(Tree.step 260045792 536870913 3 [3,233,23,3,11,3,89,3,5,0,347] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,5,347] []))])),(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,5,3] []))])),(260045791,(Tree.step 260045792 536870913 3 [3,233,23,3,11,3,89,3,5,3,347] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part450 : Tree := (Tree.step 8126432 268435457 3 [47,3,31,3,7,3,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,7,3,5,3,13,3,0,3,0,3,0] [(16252861,part451),(16842751,part462),(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,5,3,13,3,3,0,3,0,37,3,1489] [(65011447,(Tree.step 65011448 536870913 3 [3,7,3,233,11,3,23,3,743,3,223,3,11,3,13,3,3,5,3,1489,3,7,3,5] [])),(260045791,(Tree.step 260045792 268435457 3 [3] []))])),(65011447,(Tree.step 65011448 268435457 3 [3,7,3,11,3,3,743,223,3,3,2749,31,3,3,13,3,7,3] [])),(260045791,(Tree.step 260045792 260045792 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part442 : Tree := (Tree.step 3564052 134217729 3 [3,47,3,31,3,7,13,3,0,3,11,3,7,3,41,3,3,223,3,7,3,191,3,0,3,0,3,31,3,0,3,0,3,577,3,3,7,3,5,3] [(4226107,(Tree.step 22750449 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,0,3,577,3,37,3,3,0,3,7,5,3,13,3,5,3,5,3,5,3,23,3,5] [(32505727,(Tree.step 75807159 2147483649 3 [7,3,233,3,0,3,23,3,239,743,3,7,3,3,11,3,13,13,3,5,3,3,5,3,0,23,3,5,3,3,5,3,7,3] [(1082142703,(Tree.step 1082142704 2147483649 3 [0,3,13,3] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,17,3,5,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,3,5,9241] []))]))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(261061627,(Tree.step 261061628 1073741825 3 [3,233,3,23,3,3,7,11,3,3,5,5,3,3,5,23,3] []))])),(8126431,part450),(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,191,3,0,3,31,0,3,577,3,5,3,23,3] [(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,0,3,577,3,3,0,5,3,13,3,23,3,0,37,3,1489] [(32505727,(Tree.step 32505728 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,5,3,13,3,23,3,0,37,3,1489,13,3,5] [(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,1489,5] []))])),(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,0,3,1489] [(261061627,(Tree.step 261061628 261061628 3 [] []))])),(261061627,(Tree.step 261061628 261061628 3 [] []))])),(32505727,(Tree.step 32505728 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,191,3,2749,3,31,3,5,3,13,3,23,3,0,13,3,5] [(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,3,5] []))]))])),(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,0,3,577,3,5,3,37,3] [(32505727,(Tree.step 32505728 134217729 3 [31,3,7,3,11,41,3,3,223,5,3,37,3,13,3] []))])),(32505727,(Tree.step 32505728 134217729 3 [31,3,7,3,11,41,3,3,223,191,3,3,31,5,3,13,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part527 : Tree := (Tree.step 16777184 268435457 3 [3,31,3,7,3,0,3,11,3,3,41,3,743,3,223,3,3,191,3,2749,0,3,31,3,3,83,3,17,3,5,3,19,3] [(16842751,(Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,191,3,2749,3,0,3,31,3,89,3,83,3,17,3,3,11,5,3,19,3,5,23,3,0,3] [(16904431,(Tree.step 38356610 1073741825 3 [3,7,3,233,3,11,3,23,3,3,743,3,7,223,3,11,3,83,3,17,3,7,3,11,3,3,19,3,5,3,3,0,3,7,3,1489,3,13] [(134742007,(Tree.step 134742008 2147483649 3 [3,233,3,0,3,23,3,239,743,3,7,3,3,11,3,13,17,3,7,3,3,11,3,19,3,5,3,17,1489,3,13,3,0,3,5] [(269484013,(Tree.step 269484014 2147483649 3 [233,3,0,23,3,239,3,7,3,11,3,13,3,7,3,11,3,19,5,3,17,3,13,3,5,3] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))]))])),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,17,3,3,11,3,5,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,3,11,5] []))]))])),(16904431,(Tree.step 16904432 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,83,3,17,3,3,11,5,3,19,3,5,37,3,1489,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part525 : Tree := (Tree.step 507902 16777217 2 [0,3,7,3,47,3,3,29,3,13,3,0,3,0,3,7,11,3,829,3,7,3,0,3,17,3,19,3,7] [(524287,(Tree.step 4897047 134217729 3 [47,3,31,3,7,3,0,3,11,7,3,41,3,3,223,7,3,191,3,3,0,3,31,3,7,3,83,3,3,0,3,5,3] [(16777183,part527),(16842751,(Tree.step 16842752 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,191,3,2749,0,3,31,3,3,83,3,17,3,3,5,3,7,23,3,0] [(16904431,(Tree.step 16904432 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,83,3,17,3,3,11,3,5,3,7,3,3,23,3,0,3,37,3,1489,3] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,17,3,3,11,7,3,3,1489,3,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3,11,3,3] []))]))])),(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,17,3,7] []))])),(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,3,83,3,17,3,3,5,3,7,37,3,1489] []))])),(528391,(Tree.step 4565813 134217729 3 [47,3,31,3,7,3,0,3,11,7,3,41,3,3,223,7,3,191,3,3,0,3,31,3,7,3,83,3,3,83,3,13] [(16842751,(Tree.step 16842752 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,191,3,2749,0,3,31,3,3,83,3,17,3,83,3,13,3,23,3,0] [(16904431,(Tree.step 16904432 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,83,3,17,3,3,11,83,3,13,3,3257,3,23,3,0,3,37,3,1489,3] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,17,3,3,11,3,3257,3,1489,3,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3,11,3257,3,3] []))]))])),(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,17,3,3] []))])),(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,3,83,3,17,3,83,3,13,3,37,3,1489] []))])),(2113567,(Tree.step 2113568 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,19,3,7,47,3] [(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,3,7,47,3,7] []))])),(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,3,7,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part561 : Tree := (Tree.step 16252862 536870913 3 [3,31,3,7,3,233,0,3,11,3,23,3,41,3,743,3,3,223,3,11,3,191,3,2749,3,0,3,31,3,89,0,3,5,3,7,3,3,83,3,13,3,3257,3,37,3,23,3,7] [(16777183,(Tree.step 27497727 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,191,3,2749,3,7,3,31,3,89,3,0,3,13,3,3257,3,3,83,37,3,23,3,7,3,5,3,19,3,5,3] [(543054877,(Tree.step 543054878 1073741825 3 [3,3,83,3,3] []))])),(16842751,(Tree.step 27323390 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,191,3,2749,3,7,3,31,3,89,3,0,3,5,3,7,3,5,3,5,3,13,3,3257,3,3,83,37,3,23,3,7,3,23,3,0,3,7] [(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,3,7,3,89,3,0,7,3,5,3,5,3,3257,3,3,83,3,7,3,0,3] [(269484013,(Tree.step 269484014 2147483649 3 [233,3,0,23,3,239,3,7,3,11,3,13,7,3,89,3,13,0,3,3,5,3,5,3,3257,3,11,3,83,3,7,3,19753,5,3] [(543054877,(Tree.step 543054878 2147483649 3 [3,0,239,3,3,13,5,3,3,11,83,3,3,19753,3,17] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,5,83,3] []))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,5,83,3] []))])),(16904431,(Tree.step 27162608 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,5,3,7,3,5,3,5,3,13,3,3257,3,3,83,37,3,23,3,7,3,37,3,1489,3,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part577 : Tree := (Tree.step 269484014 4294967297 3 [233,3,0,3,23,3,239,3,3,7,3,0,11,3,13,3,7,3,157,89,3,13,3,0,3,7,3257,3,11,3,3,83,3,41,5,3,17,3,5,3,0,3,5,3,7] [(543054877,(Tree.step 543054878 4294967297 3 [3,0,3,239,3,3,0,3,13,3,11,3,83,3,41,3,17,3,3,0,3,3,7,17,3] [(2080366303,(Tree.step 2080366304 4294967297 3 [0,3,3,0,3,3,41,17,3,7,3,5] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,3,41,3,7,3,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,41,3,3,5,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,41,3,3,5] []))])),(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,3,41,3,3,7,3,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,41,3,3,3,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,41,3,3,3] []))])),(2080366303,(Tree.step 2080366304 4294967297 3 [0,3,3,0,3,157,3,7,3,41,17,3,7,5] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,157,3,7,3,41,3,7,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,7,41,3,5,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,7,41,3,5] []))])),(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,157,3,7,3,41,3,3,7,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,7,41,3,3,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,7,41,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part576 : Tree := (Tree.step 134742008 2147483649 3 [3,233,3,0,3,23,3,239,743,3,7,3,3,11,3,13,3,7,3,3,89,3,13,0,3,3,3257,3,11,3,83,3,3,5,3,17,3,5,3,0,0,3,5] [(269484013,part577),(543054877,(Tree.step 543054878 2147483649 3 [3,0,239,3,3,13,11,83,3,3,17,3,0,5,17] [(2080366303,(Tree.step 2080366304 4294967297 3 [0,3,3,0,3,3,41,17,3,3,3,5] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,3,41,3,3,3,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,41,3,3,5,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,41,3,3,5] []))])),(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,3,41,3,3,3,3,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,41,3,3,3,9241] []))]))])),(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part607 : Tree := (Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,3,7,3,89,3,0,3,3257,3,3,83,0,3,2063,3,5,3,0,3] [(260045791,(Tree.step 260045792 1073741825 3 [3,233,3,23,3,3,7,11,3,3,7,89,3,0,3257,3,3,83,3,5,3,0,3,347,3] [(269484013,(Tree.step 269484014 2147483649 3 [233,3,0,23,3,239,3,7,3,11,3,13,7,3,89,3,13,0,3,3257,3,11,3,83,3,5,3,17,347,3,13,5,3] [(543054877,(Tree.step 543054878 2147483649 3 [3,0,239,3,3,13,11,83,3,3,17,3,13,3,17] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(543054877,(Tree.step 543054878 2147483649 3 [3,0,239,3,3,13,11,83,3,3,17,5,3,13,17] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))]))])),(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,7,89,3,0,3257,3,3,83,3,2063,5,3,5] [(543054877,(Tree.step 543054878 2147483649 3 [3,0,239,3,3,13,11,83,3,2063,3,3,17,3,17] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))]))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,83,2063,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part574 : Tree := (Tree.step 25959498 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,191,3,2749,3,7,3,31,3,89,3,0,3,13,3,3257,3,3,83,3,0,3,0,3,2063,5,3,19,3,5,3,23,3,0,3,7] [(65011447,(Tree.step 65011448 2147483649 3 [3,7,3,233,3,0,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,3,2749,3,7,3,31,3,89,3,13,0,3,13,3,3257,3,11,3,83,3,3,19,3,5,3,17,3,0,3,7,3,7,3,5,3,0] [(134742007,part576),(543054877,(Tree.step 543054878 2147483649 3 [3,0,239,3,3,13,11,83,3,3,17,3,3,0,17] [(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(134742007,part607),(260045791,(Tree.step 260045792 1073741825 3 [3,233,3,23,3,3,7,11,3,3,7,89,3,0,3257,3,3,83,3,5,3,3,7,347,3] [(543054877,(Tree.step 543054878 1073741825 3 [3,3,83,3,3] []))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,83,2063,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part573 : Tree := (Tree.step 16777184 536870913 3 [3,31,3,7,3,233,0,3,11,3,23,3,41,3,743,3,3,223,3,11,3,191,3,2749,3,0,3,31,3,89,83,3,13,3,3257,3,3,0,3,0,3,5,3,19,3,5] [(16842751,part574),(16904431,(Tree.step 25814324 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,13,3,3257,3,3,83,3,0,3,0,3,2063,5,3,19,3,5,3,37,3,1489,3,13] [(65011447,(Tree.step 65011448 2147483649 3 [3,7,3,233,3,0,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,13,3,3257,3,11,3,83,3,3,19,3,5,3,17,3,1489,3,13,3,7,3,5,3,0] [(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(260045791,(Tree.step 260045792 1073741825 3 [3,233,3,23,3,3,7,11,3,3257,3,3,83,3,5,3,3,13,347,3] []))])),(65011447,(Tree.step 65011448 536870913 3 [3,7,3,233,11,3,23,3,743,3,223,3,11,3,2749,3,31,3,89,13,3,3257,3,3,19,3,5,7,3,5] [])),(260045791,(Tree.step 260045792 536870913 3 [3,233,23,3,11,3,89,3257,3,3,5,347] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part632 : Tree := (Tree.step 134742008 2147483649 3 [3,233,3,0,3,23,3,239,743,3,7,3,3,11,3,13,7,3,5,3,3,5,3,3,3257,3,11,3,83,3,1489,3,13,3,3,5,3,0,0,3,5] [(269484013,(Tree.step 269484014 4294967297 3 [233,3,0,3,23,3,239,3,3,7,3,0,11,3,13,3,3,5,3,59,5,3,11,3257,3,11,3,3,83,3,41,3,13,3,241,5,3,0,3,5,3,7] [(2080366303,(Tree.step 2080366304 4294967297 3 [0,3,3,0,3,3,59,11,3,41,241,7,5] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,59,11,3,41,241,7,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,59,41,5,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,59,41,5] []))])),(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,59,11,3,41,241,3,7,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,59,41,3,9241] []))])),(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,59,41,3] []))])),(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part630 : Tree := (Tree.step 25660619 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,5,3,7,3,5,3,5,3,13,3,3257,3,3,83,3,0,3,0,3,2063,23,3,0,3,7,37,3,1489,3,13] [(65011447,(Tree.step 65011448 2147483649 3 [3,7,3,233,3,0,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,5,3,7,3,5,3,3,5,3,13,3,3257,3,11,3,83,3,3,0,3,7,3,3,1489,3,13,3,7,3,5,3,0] [(134742007,part632),(2080366303,(Tree.step 2080366304 2080366304 3 [] [])),(2147483647,(Tree.step 2147483648 2147483648 3 [] []))])),(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,7,3,5,3,5,3,3257,3,3,83,0,3,2063,1489,3,13,0,3] [(260045791,(Tree.step 260045792 1073741825 3 [3,233,3,23,3,3,7,11,3,7,3,5,3,5,3257,3,3,83,3,13,0,3,347,3] [(269484013,(Tree.step 269484014 2147483649 3 [233,3,0,23,3,239,3,7,3,11,3,13,3,5,3,5,3,3257,3,11,3,83,3,3,13,3,347,3,13,5,3] [(2147483647,(Tree.step 2147483648 2147483648 3 [] []))]))])),(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,3,5,5,3257,3,3,83,3,2063,3,13,5] []))])),(260045791,(Tree.step 260045792 1073741825 3 [3,233,3,23,3,3,7,11,3,7,3,5,3,5,3257,3,3,83,3,7,3,13,347,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part629 : Tree := (Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,191,3,2749,3,0,3,31,3,89,3,5,3,7,3,3,83,3,13,3,3257,3,3,0,3,0,3,23,3,0,3] [(16904431,part630),(65011447,(Tree.step 65011448 536870913 3 [3,7,3,233,11,3,23,3,743,3,223,3,11,3,2749,3,31,3,89,5,3,7,3,3,13,3,3257,3,3,0,3,7,3,5] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,7,3,3,3,3257,3,3,5,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,3,3257,3,5] []))]))])),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,7,3,3,3,3257,3,0,3,0] [(260045791,(Tree.step 260045792 536870913 3 [3,233,23,3,11,3,89,7,3,3,3257,3,0,347] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,3,3257,3,347] []))])),(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,3,3257,3,3] []))])),(260045791,(Tree.step 260045792 536870913 3 [3,233,23,3,11,3,89,7,3,3,3257,3,3,347] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part560 : Tree := (Tree.step 8126432 268435457 3 [47,3,31,3,7,3,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,3,0,3,5,3,7,3,83,3,13,3,0,3,0,3,0] [(16252861,part561),(16777183,part573),(16842751,part629),(16904431,(Tree.step 16904432 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,5,3,7,3,3,83,3,13,3,3257,3,3,0,3,0,3,37,3,1489,3] [(65011447,(Tree.step 65011448 536870913 3 [3,7,3,233,11,3,23,3,743,3,223,3,11,5,3,7,3,3,13,3,3257,3,3,1489,3,7,3,5] [])),(260045791,(Tree.step 260045792 536870913 3 [3,233,23,3,11,7,3,3,3257,3,3,347] []))])),(65011447,(Tree.step 65011448 268435457 3 [3,7,3,11,3,3,743,223,3,3,2749,31,3,5,3,7,13,3,7,3] [])),(260045791,(Tree.step 260045792 260045792 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part665 : Tree := (Tree.step 16842752 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,191,3,2749,0,3,31,3,0,3,577,3,3,0,83,3,13,3,5,3,19,3,23,3,0] [(16904431,(Tree.step 16904432 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,0,3,577,3,37,3,0,3,83,3,13,3,3257,3,5,3,19,3,5,23,3,0,3,37,3,1489,3] [(32505727,(Tree.step 32505728 536870913 3 [31,3,7,3,233,3,11,3,23,41,3,743,3,3,223,3,11,3,13,3,3257,3,5,3,19,3,5,23,3,0,3,37,3,1489,3,13,3,5,3] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3257,3,3,5,1489,3,5,3,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3257,3,5,3,3] []))]))])),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,37,0,3,3,3257,3,3,5,1489,3,0] [(261061627,(Tree.step 261061628 536870913 3 [3,233,23,3,11,3257,3,3,5,3,0,23] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3257,3,5,3,23] []))])),(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,37,3,3257,3,5,3] []))])),(261061627,(Tree.step 261061628 536870913 3 [3,233,23,3,11,3257,3,3,5,3,3,23] []))])),(32505727,(Tree.step 32505728 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,191,3,2749,3,31,3,3,13,3,5,3,19,3,23,3,0,13,3,5] [(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,3,3,5] []))])),(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,3,0,3,3] [(261061627,(Tree.step 261061628 261061628 3 [] []))])),(261061627,(Tree.step 261061628 261061628 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part554 : Tree := (Tree.step 3564373 134217729 3 [3,47,3,31,3,7,13,3,0,3,11,3,7,3,41,3,3,223,3,7,3,191,3,0,3,0,3,31,3,0,3,0,3,577,3,5,3,0,3,5,3,29,3,83,3,13] [(4226107,(Tree.step 22763535 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,0,3,577,3,37,3,3,0,3,7,3,5,3,7,3,5,3,5,3,13,3,3257,3,3,83,5,3,23,3,5] [(32505727,(Tree.step 75952647 2147483649 3 [7,3,233,3,0,3,23,3,239,743,3,7,3,3,11,3,13,3,7,3,5,3,3,5,3,3,3257,3,11,3,83,3,23,3,5,3,3,5,3,7,3] [(2147483647,(Tree.step 2147483648 4294967297 3 [3,3,0,3,59,11,3,41,17,3,5,9241] [(2164293631,(Tree.step 2164293632 4294967297 3 [3,3,59,41,3,5,9241] []))]))])),(261061627,(Tree.step 261061628 1073741825 3 [3,233,3,23,3,3,7,11,3,7,3,5,3,5,3257,3,3,83,3,5,23,3] []))])),(8126431,part560),(16777183,(Tree.step 16777184 134217729 3 [3,31,3,7,0,3,11,3,41,3,3,223,3,191,3,0,3,31,0,3,577,3,83,3,13,5,3,19] [(16842751,part665),(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,0,3,577,3,3,0,83,3,13,3,5,3,19,3,37,3,1489] [(32505727,(Tree.step 32505728 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,3,13,3,5,3,19,3,37,3,1489,13,3,5] [])),(261061627,(Tree.step 261061628 261061628 3 [] []))])),(32505727,(Tree.step 32505728 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,191,3,2749,3,31,3,3,13,3,5,3,19,3,13,3,5] []))])),(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,191,3,0,3,31,0,3,577,3,3,5,3,83,3,13,23,3] [(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,0,3,577,3,3,0,3,5,3,7,83,3,13,3,23,3,0,37,3,1489] [(32505727,(Tree.step 32505728 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,3,5,3,7,3,13,3,23,3,0,37,3,1489,13,3,5] [(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,7,3,1489,5] []))])),(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,0,7,3,1489] [(261061627,(Tree.step 261061628 261061628 3 [] []))])),(261061627,(Tree.step 261061628 261061628 3 [] []))])),(32505727,(Tree.step 32505728 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,191,3,2749,3,31,3,3,5,3,7,3,13,3,23,3,0,13,3,5] [(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,7,3,5] []))]))])),(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,0,3,577,3,3,5,3,83,3,13,37,3] [(32505727,(Tree.step 32505728 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,3,5,3,7,3,13,3,37,3,1489,13,3,5] []))])),(32505727,(Tree.step 32505728 134217729 3 [31,3,7,3,11,41,3,3,223,191,3,3,31,3,5,3,3,13,13,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part698 : Tree := (Tree.step 4226108 67108865 3 [47,3,31,3,3,0,3,3,7,3,41,3,0,3,0,3,7,3,5,3,47,3,5,3,7,3,5] [(8126431,(Tree.step 8126432 134217729 3 [47,3,31,3,7,3,0,3,11,7,3,41,3,3,223,7,3,5,3,13,3,5,3,17,7,3,5,3,0,3,0,3] [(16252861,(Tree.step 16252862 134217729 3 [3,31,3,7,0,3,11,3,41,3,3,223,3,5,3,13,5,3,17,3,5,3,37,3,23] [(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,5,3,13,5,3,17,3,5,3,37,3,23,23,3] []))])),(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,5,3,13,5,3,17,3,5,3,3,0,3,23,3] [(65011447,(Tree.step 65011448 134217729 3 [3,7,11,3,223,3,13,17,3,3,7] []))])),(65011447,(Tree.step 65011448 134217729 3 [3,7,11,3,223,3,13,17,3,7] []))])),(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,0,3,5,3,5,3,3,5,23] [(32505727,(Tree.step 32505728 134217729 3 [31,3,7,3,11,41,3,3,223,5,3,13,3,17,5,3,23,3,13,3] []))])),(32505727,(Tree.step 32505728 67108865 3 [31,3,3,41,3,5,3,3,5,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part708 : Tree := (Tree.step 8126432 67108865 3 [47,3,31,3,3,0,3,7,3,41,3,7,3,191,3,0,3,7,3,5,3,3,5,3,0,3,0] [(16252861,(Tree.step 16252862 67108865 3 [3,31,3,0,3,3,41,3,3,191,0,3,3,5,3,5,3,37,3] [(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,191,0,3,5,3,5,3,37,3,23] [(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,5,3,5,3,37,3,23,37] []))])),(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,5,3,5,3,37,3,37] []))])),(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,191,0,3,5,3,5,3,3,0,23] [(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,5,3,5,3,3,0,23,37] [(65011447,(Tree.step 65011448 65011448 3 [] []))])),(65011447,(Tree.step 65011448 65011448 3 [] []))])),(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,5,3,5,3,3,0,37] [(65011447,(Tree.step 65011448 65011448 3 [] []))])),(65011447,(Tree.step 65011448 65011448 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part697 : Tree := (Tree.step 2113568 67108865 3 [3,47,3,31,3,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,0,3,0,3,3,7,3,5,3,47,3,5,3] [(4226107,part698),(8126431,part708),(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,191,0,3,0,3,5,3,5,3,23] [(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,0,3,5,3,5,3,23,37] [(32505727,(Tree.step 32505728 67108865 3 [31,3,3,41,3,5,3,3,23,37,13] []))])),(32505727,(Tree.step 32505728 67108865 3 [31,3,3,41,3,191,3,5,3,3,23,13] []))])),(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,0,3,5,3,5,3,37] [(32505727,(Tree.step 32505728 67108865 3 [31,3,3,41,3,5,3,3,37,13] []))])),(32505727,(Tree.step 32505728 67108865 3 [31,3,3,41,3,191,3,5,3,3,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part696 : Tree := (Tree.step 1048574 33554433 3 [3,7,3,47,3,31,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,587,3,0,3,0,5,3,7,3,5] [(2113567,part697),(4226107,(Tree.step 4226108 33554433 3 [47,3,31,3,0,3,7,3,0,3,0,7,3,5,7,3] [(8126431,(Tree.step 8126432 33554433 3 [47,3,31,3,0,7,3,7,3,5,7,3,0,3] [(16252861,(Tree.step 16252862 33554433 3 [3,31,0,3,3,5,3,37] [(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,5,3,3,5,37,3,23] []))])),(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,5,3,3,5,3,0,23] [(65011447,(Tree.step 65011448 65011448 3 [] []))]))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,0,5,3] [(32505727,(Tree.step 32505728 32505728 3 [] []))])),(32505727,(Tree.step 32505728 32505728 3 [] []))])),(8126431,(Tree.step 8126432 33554433 3 [47,3,31,3,0,7,3,7,3,3,0,7,3,5,0,3] [(16252861,(Tree.step 16252862 33554433 3 [3,31,0,3,3,0,3,5,37] [(16842751,(Tree.step 16842752 33554433 3 [31,3,0,5,37] [(16904431,(Tree.step 16904432 33554433 3 [31,3,5,37] []))])),(16904431,(Tree.step 16904432 33554433 3 [31,3,5,37] []))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,0,5,3] [(16904431,(Tree.step 16904432 33554433 3 [31,3,5,3] []))])),(16904431,(Tree.step 16904432 33554433 3 [31,3,5,3] []))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,0,0,5] [(16904431,(Tree.step 16904432 33554433 3 [31,3,0,5] [(32505727,(Tree.step 32505728 32505728 3 [] []))])),(32505727,(Tree.step 32505728 32505728 3 [] []))])),(16904431,(Tree.step 16904432 33554433 3 [31,3,0,5] [(32505727,(Tree.step 32505728 32505728 3 [] []))])),(32505727,(Tree.step 32505728 32505728 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part752 : Tree := (Tree.step 4226108 16777217 2 [47,3,3,3,7,0,3,3,0,47,3,7] [(8126431,(Tree.step 8126432 33554433 3 [47,3,31,3,0,7,3,3,0,3,3,5,7,3,0,3] [(16252861,(Tree.step 16252862 33554433 3 [3,31,0,3,0,3,5,3,37] [(16777183,(Tree.step 16777184 33554433 3 [3,31,0,3,5,3,37,5] [(16842751,(Tree.step 16842752 33554433 3 [31,3,5,3,37,5] []))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,3,5,3,37] []))])),(16777183,(Tree.step 16777184 33554433 3 [3,31,0,3,5,3,3,5] [(16842751,(Tree.step 16842752 33554433 3 [31,3,5,3,3,5] []))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,3,5,3,3] []))])),(16777183,(Tree.step 16777184 16777184 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part553 : Tree := (Tree.step 524288 16777217 2 [3,7,3,47,3,3,29,3,13,3,0,3,0,3,7,11,3,829,3,7,3,0,3,3,587,3,0,3,0,3,5,3,0] [(528391,part554),(1048573,part696),(2113567,(Tree.step 2113568 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,3,0,3,5,3,0,47,3] [(4226107,part752),(8126431,(Tree.step 8126432 16777217 2 [47,3,3,7,7,3,3,0,3,0] [(16252861,(Tree.step 16252862 16252862 2 [] [])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,0,3,3,0,7] [(8126431,(Tree.step 8126432 16777217 2 [47,3,3,7,3,0,7,0] [(16252861,(Tree.step 16252862 16252862 2 [] [])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(8126431,(Tree.step 8126432 16777217 2 [47,3,3,7,7,3,3,0,0] [(16252861,(Tree.step 16252862 16252862 2 [] [])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(16777183,(Tree.step 16777184 16777184 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part775 : Tree := (Tree.step 528392 16777217 2 [3,7,3,47,3,29,3,13,3,3,0,3,7,3,829,3,7,3,0,3,3,587,3,0,3,11,3,29,3] [(2113567,(Tree.step 2113568 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,3,0,3,29,3,47,3] [(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,0,3,29,3,47,3,7] [(8126431,(Tree.step 8126432 33554433 3 [47,3,31,3,0,7,3,3,83,3,5,7,3,0,3] [(16252861,(Tree.step 16252862 33554433 3 [3,31,0,3,83,5,3,37] [(16842751,(Tree.step 16842752 33554433 3 [31,3,83,5,3,37] []))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,83,5,3,3] []))]))])),(8126431,(Tree.step 8126432 16777217 2 [47,3,3,7,7,3,3,3,0] [(16252861,(Tree.step 16252862 16252862 2 [] []))]))])),(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,0,3,29,3,7] [(8126431,(Tree.step 8126432 16777217 2 [47,3,3,7,3,7,0] [(16252861,(Tree.step 16252862 16252862 2 [] []))]))])),(8126431,(Tree.step 8126432 16777217 2 [47,3,3,7,7,3,3,0] [(16252861,(Tree.step 16252862 16252862 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part441 : Tree := (Tree.step 253952 8388609 2 [3,0,3,7,3,47,0,3,29,3,13,3,0,3,0,3,3,11,3,829,3,3,0,0,3,587,3,0] [(263167,part442),(507901,part525),(524287,part553),(528391,part775),(2113567,(Tree.step 2113568 8388609 2 [3,47,13,3,3,0,3,0,47] [(4226107,(Tree.step 4226108 8388609 2 [47,3,0,47] [(8126431,(Tree.step 8126432 8126432 2 [] []))])),(8126431,(Tree.step 8126432 8126432 2 [] []))])),(4226107,(Tree.step 4226108 8388609 2 [47,3,0] [(8126431,(Tree.step 8126432 8126432 2 [] []))])),(8126431,(Tree.step 8126432 8126432 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part799 : Tree := (Tree.step 5738725 268435457 3 [47,3,31,3,7,3,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,7,3,5,3,13,3,3,0,3,5,3,7,3,83,3,13,3,17,3,5,3,7,3] [(16777183,(Tree.step 16777184 268435457 3 [3,31,3,7,3,0,3,11,3,3,41,3,743,3,223,3,3,191,3,2749,0,3,31,3,3,5,3,13,3,83,3,13,3,5,3,7,3,5,3,19,3] [(16842751,(Tree.step 18090626 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,191,3,2749,3,7,3,31,3,89,3,0,5,3,13,3,5,3,5,3,3,13,3,3257,3,3,83,5,3,7,3,5,3,5,3,19,3,5,3,23,3,0,3,7] [(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,3,7,3,89,3,0,3,5,3,5,3,3,3257,3,3,83,3,5,3,3,5,3,0,3] [(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,7,89,3,0,5,5,3,3257,3,3,83,5,3,5,3,5] [(543054877,(Tree.step 543054878 1073741825 3 [3,3,83,3,3] []))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,83,3,3] []))])),(543054877,(Tree.step 543054878 1073741825 3 [3,3,83,3,3] []))])),(16904431,(Tree.step 18020005 536870913 3 [31,3,7,3,233,3,11,3,23,41,3,743,3,3,223,3,11,5,3,13,3,3,5,3,13,3,3257,3,5,3,7,3,5,5,3,19,3,5,37,3,1489,3] []))])),(16842751,(Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,191,3,2749,3,0,3,31,3,89,5,3,13,3,3,5,3,5,3,7,3,3,83,3,13,3,3257,3,5,3,7,3,5,23,3,0,3] [(16904431,(Tree.step 17944971 1073741825 3 [31,3,7,3,233,3,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,5,3,13,3,5,3,5,3,3,5,3,7,3,5,3,5,3,13,3,3257,3,3,83,5,3,7,3,5,3,23,3,0,3,7,37,3,1489,3,13] [(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,3,5,3,5,3,7,3,5,3,5,3,3257,3,3,83,3,5,3,1489,3,13,0,3] [(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,5,5,3,3,5,5,3257,3,3,83,5,3,3,13,5] []))]))])),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,89,3,3,5,7,3,3,3,3257,3,3,5,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,89,5,3,3257,3,5] []))]))])),(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,5,3,13,3,3,5,3,7,83,3,13,3,5,3,7,3,37,3,1489] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part822 : Tree := (Tree.step 5812848821 274877906945 4 [7,3,31,3,223,3,3,13,3,11,3,84313,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,0,3,47,3,7,3,37,3,23,727,3,5,3,7,3,5,3,29,3,5,3,5,3,4723,3,5,3,3,11,3,5,3,0,5,3,33773,3,5,3,3,101,3,5,3,11,3,7,3,10709,3,105337,3,241,3,3,5,3,17,3,5,7,3,19,3,0,54151,3,23,3,13] [(17314316287,(Tree.step 17314316288 549755813889 4 [31,3,223,3,7,3,11,3,82549,3,7,3,97,3,8353,3,241,3,11,3,23,3,7,3,7,3,5,3,29,3,5,3,17,4723,3,5,3,19,3,5,3,0,3,33773,3,5,3,17,3,5,3,7,7,3,10709,3,105337,3,241,3,3109,3,17,3,5,3,19,3,0,3,3,23,3,13,3,1109,3,5,3] [(137975824351,(Tree.step 137975824352 549755813889 4 [3,7,3,82549,97,3,3,11,7,3,5,3,3,17,3,19,0,3,3,17,7,3,3,3109,5,3,13,3,5,3,0] [(268371374143,(Tree.step 268371374144 549755813889 4 [3,7,82549,3,11,3,3,17,3,17,7,3,3109,5,3,3,3,0,5] [(275951648701,(Tree.step 275951648702 549755813889 4 [7,82549,3,11,3,3,17,17,3109,3,3,3,5] []))])),(275951648701,(Tree.step 275951648702 549755813889 4 [7,82549,3,11,3,3,17,19,3,17,3109,3,3,3] []))])),(268371374143,(Tree.step 268371374144 549755813889 4 [3,7,82549,3,11,3,3,17,3,17,7,3,3109,5,3,3,3,3,5] []))])),(137975824351,(Tree.step 137975824352 274877906945 4 [3,3,97,3,7,3,23,3,5,3,3,0,3,3,5,13] [(268371374143,(Tree.step 268371374144 268371374144 4 [] []))])),(268371374143,(Tree.step 268371374144 268371374144 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part819 : Tree := (Tree.step 2147483648 34359738369 4 [3,7,3,31,3,0,3,13,0,3,84313,3,3,29,3,8353,73,3,3,439,3,0,41,3,7,3,17,3,5,3,3,5,3,29,3,5,3,4723,3,11,3,3,5,3,33773,3,101,41,3,11,3,3,105337,9241,3,5,3] [(2164293631,(Tree.step 2164293632 68719476737 4 [3,7,3,31,3,0,3,13,3,3,84313,3,7,3,29,3,8353,3,73,3,23,439,3,0,3,41,3,7,3,37,3,5,3,7,3,5,3,29,3,3,5,3,4723,3,3,11,3,5,3,5,3,33773,3,3,101,3,3,11,3,7,3,105337,3,9241,3,5,3,17,0,3,181,3] [(4311744511,(Tree.step 4311744512 137438953473 4 [7,3,31,3,223,3,13,3,11,3,84313,3,7,3,29,3,8353,3,241,73,3,23,3,439,3,0,3,47,3,7,3,37,3,727,3,5,3,7,3,5,3,29,3,5,5,3,4723,3,5,3,11,3,5,3,5,3,33773,3,5,3,101,3,5,11,3,7,3,3,105337,3,241,3,5,3,17,3,0,3,181,3,96097,7,3,19,3] [(4328587261,part822),(17314316287,(Tree.step 17314316288 137438953473 4 [31,3,223,3,11,3,7,3,8353,3,241,3,23,3,7,3,29,3,5,4723,3,5,3,5,3,33773,3,5,3,5,7,3,105337,3,241,3,17,3,181,3,96097,19,3,1109,3] []))])),(4328587261,(Tree.step 4328587262 137438953473 4 [7,3,31,3,223,3,13,3,11,3,84313,3,7,3,29,3,8353,3,241,73,3,23,3,3,0,3,47,3,7,3,37,3,727,5,3,7,3,5,3,29,3,5,5,3,4723,3,5,3,11,3,5,3,5,3,33773,3,5,3,101,3,5,11,3,7,3,3,105337,3,241,3,5,3,17,3,54151,3,23,3] [(17314316287,(Tree.step 17314316288 137438953473 4 [31,3,223,3,11,3,7,3,8353,3,241,3,23,3,7,3,29,3,5,4723,3,5,3,5,3,33773,3,5,3,5,7,3,105337,3,241,3,17,3,3,23,3,1109,3] []))])),(17314316287,(Tree.step 17314316288 68719476737 4 [31,3,3,3,7,8353,3,3,23,7,29,3,4723,3,3,5,33773,3,3,7,105337,3,3,17,181,3,1109] []))])),(4311744511,(Tree.step 4311744512 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,439,3,0,3,3,7,3,37,3,5,3,7,5,3,29,3,5,3,4723,3,3,11,3,5,5,3,33773,3,3,101,3,11,3,7,3,105337,3,3,5,3,17,7,3,19] [(17314316287,(Tree.step 17314316288 68719476737 4 [31,3,3,3,7,8353,3,3,23,7,29,3,4723,3,3,5,33773,3,3,7,105337,3,3,17,19,1109] []))])),(17314316287,(Tree.step 17314316288 34359738369 4 [31,3,8353,3,29,4723,3,33773,105337,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part818 : Tree := (Tree.step 639924055 34359738369 4 [3,0,3,7,3,31,239,3,0,3,13,3,0,3,84313,3,13,3,29,3,8353,73,3,11,3,439,3,0,3,41,3,7,3,3,17,3,5,3,3,5,3,29,3,7,3,5,3,4723,3,11,3,3,17,3,5,3,33773,3,101,3,41,3,11,3,3,105337] [(2147483647,part819),(2164293631,(Tree.step 2164293632 34359738369 4 [3,7,3,31,0,3,13,3,84313,3,3,29,3,8353,73,3,439,3,0,41,3,7,3,3,5,3,3,5,3,29,3,5,3,4723,3,11,3,3,5,3,33773,3,101,3,11,3,3,105337,0,3,181] [(4311744511,(Tree.step 4311744512 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,439,3,0,3,3,7,3,37,3,5,3,7,5,3,29,3,5,3,4723,3,3,11,3,5,5,3,33773,3,3,101,3,11,3,7,3,105337,3,0,3,181,3,7,3,19] [(4328587261,(Tree.step 4328587262 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,3,0,3,3,7,3,37,5,3,7,5,3,29,3,5,3,4723,3,3,11,3,5,5,3,33773,3,3,101,3,11,3,7,3,105337,3,7,3,19,54151,3,23] [(17314316287,(Tree.step 17314316288 68719476737 4 [31,3,3,3,7,8353,3,3,23,7,29,3,4723,3,3,5,33773,3,3,7,105337,3,19,3,23,1109] []))])),(17314316287,(Tree.step 17314316288 68719476737 4 [31,3,3,3,7,8353,3,3,23,7,29,3,4723,3,3,5,33773,3,3,7,105337,3,181,3,19,1109] []))])),(4328587261,(Tree.step 4328587262 68719476737 4 [7,3,31,3,3,13,3,3,84313,3,7,29,3,8353,3,73,3,23,3,0,3,3,7,3,37,5,3,7,5,3,29,3,5,3,4723,3,3,11,3,5,5,3,33773,3,3,101,3,11,3,7,3,105337,3,54151,3,23] [(17314316287,(Tree.step 17314316288 68719476737 4 [31,3,3,3,7,8353,3,3,23,7,29,3,4723,3,3,5,33773,3,3,7,105337,3,3,23,1109] []))])),(17314316287,(Tree.step 17314316288 34359738369 4 [31,3,8353,3,29,4723,3,33773,105337,181] []))])),(4311744511,(Tree.step 4311744512 34359738369 4 [7,3,31,3,13,3,84313,3,29,3,8353,73,3,439,3,0,3,7,3,3,5,3,5,3,29,5,3,4723,3,11,3,5,3,33773,3,101,11,3,3,105337,7,3] [(17314316287,(Tree.step 17314316288 34359738369 4 [31,3,8353,3,29,4723,3,33773,105337] []))])),(17314316287,(Tree.step 17314316288 34359738369 4 [31,3,8353,3,29,4723,3,33773,105337] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part817 : Tree := (Tree.step 16777184 536870913 3 [3,31,3,7,3,233,0,3,11,3,23,3,41,3,743,3,3,223,3,11,83,3,13,3,3257,3,3,5,3,23,3,5,3,0,3,5,5,3,19,3,5] [(16842751,part818),(130530823,(Tree.step 130530824 536870913 3 [7,3,233,3,23,743,3,3,11,3,3257,3,23,3,19,3,5,5,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part816 : Tree := (Tree.step 16316354 268435457 3 [3,31,3,7,3,0,3,11,3,3,41,3,743,3,223,3,0,3,5,3,7,83,3,13,3,3,5,3,23,5,3,0,3] [(16777183,part817),(16842751,(Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,5,3,7,3,3,83,3,13,3,3257,3,3,5,3,23,3,5,3,0,3,5,23,3,0,3] [(130530823,(Tree.step 130530824 1073741825 3 [7,3,233,3,3,23,3,743,3,7,3,11,3,3,7,3,5,3,5,3,3257,3,3,83,23,3,5,0,3,7,5,3,0] [(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,7,3,5,3,5,3,3257,3,3,83,23,3,5,5,3,0,0,3] [(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,3,5,5,3257,3,3,83,3,5,3,0,5] [(1044246583,(Tree.step 1044246584 1044246584 3 [] []))])),(1044246583,(Tree.step 1044246584 1044246584 3 [] []))])),(1044246583,(Tree.step 1044246584 1044246584 3 [] []))])),(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,7,3,5,3,5,3,3257,3,3,83,23,3,5,3,5,3,0,3] [(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,3,5,5,3257,3,3,83,3,5,5,3,5] []))]))])),(130530823,(Tree.step 130530824 268435457 3 [7,3,3,743,3,3,7,3,23,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part861 : Tree := (Tree.step 16777184 268435457 3 [3,31,3,7,3,0,3,11,3,3,41,3,743,3,223,3,3,19,3,0,7,3,8837,3,3,19,3,13,3,5,3,13,3,3,5,3,0,83,3,13,3,17,3,19,3,3,5,3,23,83,5,3,19,3] [(16842751,(Tree.step 16842752 536870913 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,3,223,3,11,3,19,3,0,3,7,3,8837,3,317,3,19,3,13,3,5,3,13,3,3,5,3,5,3,0,3,83,3,13,3,3257,3,17,3,19,3,7,3,5,3,23,3,83,3,5,3,19,3,5,23,3,0,3] [(134742007,(Tree.step 134742008 1073741825 3 [3,233,3,3,23,3,743,3,7,3,11,3,0,3,79,3,317,3,13,3,131,3,3,5,3,5,3,0,3,5,3,3257,3,3,83,3,7,3,23,3,5,83,3,5,3,5,3,5,0,3] [(260046847,(Tree.step 260046848 1073741825 3 [3,233,3,23,3,3,7,11,3,3,5,5,3,3257,3,3,83,3,5,3,5,3,0,3,7,3] [(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,5,5,3,3257,3,3,83,3,5,5,3,7,3,5] []))])),(261061663,(Tree.step 261061664 1073741825 3 [3,233,3,23,3,3,7,11,3,3257,3,3,83,3,5,3,5,3,0,3,5,3] [(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,3257,3,3,83,3,5,5,3,5,3,5] []))])),(269484013,(Tree.step 269484014 1073741825 3 [233,3,23,3,3,7,11,3,3,79,317,3,3,131,3,5,5,3,3,5,3257,3,3,83,7,3,3,5,3,5,5,3,5,5] []))])),(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,5,3257,3,3,3,5,3,7] [])),(261061663,(Tree.step 261061664 536870913 3 [3,233,23,3,11,3257,3,3,3,5,3,5] []))])),(260046847,(Tree.step 260046848 260046848 3 [] [])),(261061663,(Tree.step 261061664 261061664 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part873 : Tree := (Tree.step 16842752 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,3,19,3,0,7,3,8837,3,3,19,3,13,5,3,13,3,3,5,3,0,3,5,3,7,0,3,5,3,83,3,13,3,17,3,19,3,3,5,3,23,83,23,3,0] [(32505793,(Tree.step 32505794 536870913 3 [31,3,7,3,233,3,11,3,23,41,3,743,3,3,223,3,11,5,3,13,3,3,5,3,13,3,3257,3,5,3,23,3,23,3,0,3,5,3,127,3] [(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,3,3,5,3,3257,3,23,3,127,3,0] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,5,3257,3,3,3] []))]))])),(134742007,(Tree.step 134742008 536870913 3 [3,233,3,23,743,3,3,11,0,3,3,317,13,3,3,3,5,0,3,7,3,3,3,13,3,3257,3,3,7,23,3,83,3,0] [(260046847,(Tree.step 260046848 536870913 3 [3,233,23,3,11,3,5,7,3,3,3257,3,3,0,7] [(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,5,3,3257,3,3,7] []))])),(261061663,(Tree.step 261061664 261061664 3 [] [])),(269484013,(Tree.step 269484014 536870913 3 [233,23,3,11,3,317,3,5,3,3,13,3257,3,7,3,3] []))])),(260046847,(Tree.step 260046848 268435457 3 [3,7] [])),(261061663,(Tree.step 261061664 261061664 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part815 : Tree := (Tree.step 5499692 268435457 3 [47,3,31,3,7,3,3,0,3,11,3,7,3,41,3,743,3,223,3,3,23,3,19,3,0,1777,3,7,3,8837,3,3,1607,3,19,3,13,7,3,5,3,13,3,0,3,5,3,0,3,0,3,5,3,7,0,3,5,3,3,83,3,13,3,17,3,19,3,7,3,5,3,23,83] [(16316353,part816),(16777183,part861),(16842751,part873),(32505793,(Tree.step 32505794 268435457 3 [31,3,7,3,3,11,3,41,3,743,3,223,3,5,3,13,3,3,13,3,5,3,23,5,3,127] [])),(260046847,(Tree.step 260046848 260046848 3 [] [])),(261061663,(Tree.step 261061664 261061664 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part888 : Tree := (Tree.step 16777184 134217729 3 [3,31,3,7,0,3,11,3,41,3,3,223,3,191,3,0,3,31,83,3,13,5,3,0,5,3,19] [(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,191,3,0,3,31,83,3,13,5,3,0,5,3,19,23,3] [(16904431,(Tree.step 16904432 268435457 3 [31,3,7,3,3,11,3,3,41,3,743,3,223,3,83,3,13,3,5,3,0,3,5,3,19,3,23,3,0,37,3,1489] [(130530823,(Tree.step 130530824 268435457 3 [7,3,3,743,3,3,19,3,0,1489,5] [(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,3,1489,5] []))])),(134742007,(Tree.step 134742008 268435457 3 [3,3,743,3,3,3,3,1489] []))])),(130530823,(Tree.step 130530824 130530824 3 [] []))])),(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,83,3,13,5,3,0,5,3,19,37,3] [(130530823,(Tree.step 130530824 130530824 3 [] []))])),(130530823,(Tree.step 130530824 130530824 3 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part798 : Tree := (Tree.step 2389756 134217729 3 [3,47,3,31,3,7,13,3,0,3,11,3,7,3,41,3,3,223,3,7,3,191,3,0,3,0,3,31,1567,3,23,3,19,3,3,1777,3,7,3,8837,0,3,1607,3,19,3,181,3,227,3,17,3,3,7,3,7,3,5,3,0,3,5,3,5,3,0,3,5,3,0,3,5,29,3,83,3,13,17,3,19] [(4095037,part799),(4226107,part815),(16316353,(Tree.step 16316354 134217729 3 [3,31,3,7,0,3,11,3,41,3,3,223,3,191,3,0,3,31,0,3,5,3,83,3,13,5,3,0] [(16777183,part888),(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,191,3,0,3,31,3,5,3,83,3,13,5,3,0,23,3] [(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,5,3,83,3,13,5,3,0,23,3,37,3] [(130530823,(Tree.step 130530824 130530824 3 [] []))])),(130530823,(Tree.step 130530824 130530824 3 [] []))])),(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,5,3,83,3,13,5,3,0,37,3] [(130530823,(Tree.step 130530824 130530824 3 [] []))])),(130530823,(Tree.step 130530824 130530824 3 [] []))])),(16777183,(Tree.step 16777184 134217729 3 [3,31,3,7,0,3,11,3,41,3,3,223,3,191,3,0,3,31,3,19,3,7,3,8837,3,19,3,3,17,3,3,7,3,5,3,3,5,3,83,3,13,17,3,19,5,3,19] [(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,191,3,0,3,31,3,19,3,7,3,8837,3,19,3,3,17,3,3,7,5,3,3,5,3,83,3,13,17,3,19,5,3,19,23,3] [(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,19,3,7,3,8837,3,19,3,5,3,3,5,3,83,3,13,17,3,19,5,3,19,23,3,37,3] []))])),(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,19,3,7,3,8837,3,19,3,5,3,3,5,3,83,3,13,17,3,19,5,3,19,37,3] []))])),(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,191,3,0,3,31,3,19,3,7,3,8837,3,19,3,3,17,3,3,7,5,3,3,5,3,3,5,3,0,3,5,83,3,13,17,3,19,23,3] [(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,19,3,7,3,8837,3,19,3,5,3,3,5,3,3,5,3,0,3,5,83,3,13,17,3,19,23,3,37,3] [(32505793,(Tree.step 32505794 134217729 3 [31,3,7,3,11,41,3,3,223,5,3,3,13,23,3,37,3,5,3] []))])),(32505793,(Tree.step 32505794 134217729 3 [31,3,7,3,11,41,3,3,223,191,3,3,31,5,3,3,13,23,3,5,3] []))])),(16904431,(Tree.step 16904432 134217729 3 [31,3,7,3,11,3,41,3,3,223,3,19,3,7,3,8837,3,19,3,5,3,3,5,3,3,5,3,0,3,5,83,3,13,17,3,19,37,3] [(32505793,(Tree.step 32505794 134217729 3 [31,3,7,3,11,41,3,3,223,5,3,3,13,37,3,5,3] []))])),(32505793,(Tree.step 32505794 134217729 3 [31,3,7,3,11,41,3,3,223,191,3,3,31,5,3,3,13,5,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part917 : Tree := (Tree.step 2113568 33554433 3 [3,47,3,31,13,3,0,3,7,3,3,7,3,0,3,0,1567,3,23,3,3,1777,3,7,0,3,1607,3,181,3,227,3,3,7,3,0,3,3,7,3,5,47,3,5] [(4095037,(Tree.step 4095038 67108865 3 [3,47,3,31,3,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,7,3,5,3,7,3,5,3,47,3,5,3,17,3,5,3] [(4226107,(Tree.step 4226108 134217729 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,3,223,7,3,5,3,7,3,5,3,13,47,3,5,3,17,17,3,5,3,7,7,3,5,3] [(16842751,(Tree.step 16842752 134217729 3 [31,3,7,3,11,3,41,3,3,223,5,3,5,3,13,5,3,17,5,3,7,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,191,0,3,5,5,3,5,3,5,3,23] [(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,5,5,3,5,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,5,5,3,5,3,5,3,37] []))])),(4226107,(Tree.step 4226108 67108865 3 [47,3,31,3,3,0,3,3,7,3,41,3,3,23,3,19,1777,3,7,3,3,1607,3,19,7,3,5,0,3,5,7,3,5,3,5,47,3,5,3,7,3,5] [(16316353,(Tree.step 16316354 67108865 3 [3,31,3,0,3,3,41,3,3,5,3,5,3,3,5,5,3] [(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,5,3,5,3,3,5,5,3,23] []))])),(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,3,19,7,3,3,19,5,3,5,5,3,5,5,3,3,5,23] []))])),(16316353,(Tree.step 16316354 33554433 3 [3,31,0,3,3,0,3,5,5,5] [(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,191,0,3,5,3,5,3,5,3,23] [(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,5,3,5,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,5,3,5,3,5,3,37] []))])),(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,191,0,3,3,19,7,3,3,19,3,17,3,5,3,5,5,3,5,5,3,23] [(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,3,19,7,3,3,19,5,3,5,5,3,5,5,3,23,37] []))])),(16904431,(Tree.step 16904432 67108865 3 [31,3,3,3,41,3,3,19,7,3,3,19,5,3,5,5,3,5,5,3,37] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part916 : Tree := (Tree.step 1048574 33554433 3 [3,7,3,47,3,31,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,1567,3,23,3,37,3,1777,3,7,0,3,1607,3,3,181,3,227,3,3,5,3,7,3,0,3,5,3,7,3,5] [(2113567,part917),(4095037,(Tree.step 4095038 33554433 3 [3,47,3,31,13,3,0,3,7,3,3,7,3,0,3,0,3,7,3,3,7,3,5,17,3,5] [(4226107,(Tree.step 4226108 33554433 3 [47,3,31,3,0,3,7,3,7,3,7,3,5,17,3,5,7,3] [(16842751,(Tree.step 16842752 67108865 3 [31,3,3,3,41,3,5,5,3,5,3,3,5,23] []))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,0,5,5] [(16904431,(Tree.step 16904432 33554433 3 [31,3,5,5] []))])),(16904431,(Tree.step 16904432 33554433 3 [31,3,5,5] []))])),(4226107,(Tree.step 4226108 33554433 3 [47,3,31,3,0,3,7,3,3,23,3,1777,3,7,3,1607,3,7,3,0,3,7,3,5,7,3] [(16316353,(Tree.step 16316354 33554433 3 [3,31,0,3,3,5,3,5] [(16842751,(Tree.step 16842752 33554433 3 [31,3,5,3,5] []))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,3,7,3,3,5,3] []))])),(16316353,(Tree.step 16316354 16316354 2 [] [])),(16842751,(Tree.step 16842752 33554433 3 [31,3,0,3,7,3,3,3,5] [(16904431,(Tree.step 16904432 33554433 3 [31,3,3,7,3,3,5] []))])),(16904431,(Tree.step 16904432 33554433 3 [31,3,3,7,3,3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part949 : Tree := (Tree.step 2113568 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,1567,3,23,3,1777,3,0,3,1607,181,3,227,3,7,0,5,3,0,47,3] [(4095037,(Tree.step 4095038 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,3,7,5,3,0,47,3,17,3] [(4226107,(Tree.step 4226108 33554433 3 [47,3,31,3,0,3,7,3,7,3,3,0,3,47,3,5,17,3,5,7,3] [(16777183,(Tree.step 16777184 33554433 3 [3,31,0,3,3,5,5,3,5] [(16842751,(Tree.step 16842752 33554433 3 [31,3,5,5,3,5] []))])),(16842751,(Tree.step 16842752 33554433 3 [31,3,3,5,5,3] []))])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,3,23,1777,3,3,1607,7,0,3,0,47,3,7] [(16316353,(Tree.step 16316354 16316354 2 [] [])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(16316353,(Tree.step 16316354 16316354 2 [] [])),(16777183,(Tree.step 16777184 16777184 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part797 : Tree := (Tree.step 524288 16777217 2 [3,7,3,47,3,3,29,3,13,3,0,3,0,3,7,11,3,829,3,7,3,0,3,13,3,1567,3,23,3,37,3,1777,3,0,3,1607,509,3,181,3,227,107,3,5,3,7,0,0,3,5,3,0] [(528391,part798),(1048573,part916),(2113567,part949),(4095037,(Tree.step 4095038 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,3,7,5,3,0,17,3] [(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,7,3,0,17,3,7] [(16777183,(Tree.step 16777184 16777184 2 [] []))])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,3,23,1777,3,3,1607,7,0,3,0,7] [(16316353,(Tree.step 16316354 16316354 2 [] [])),(16777183,(Tree.step 16777184 16777184 2 [] []))])),(16316353,(Tree.step 16316354 16316354 2 [] [])),(16777183,(Tree.step 16777184 16777184 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part970 : Tree := (Tree.step 528392 16777217 2 [3,7,3,47,3,29,3,13,3,3,0,3,7,3,829,3,7,3,0,3,13,3,1567,3,23,3,37,3,1777,3,0,3,1607,509,3,181,3,227,3,5,3,7,0,11,3,29,3] [(2113567,(Tree.step 2113568 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,1567,3,23,3,1777,3,0,3,1607,181,3,227,3,7,0,29,3,47,3] [(4095037,(Tree.step 4095038 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,3,7,29,3,47,3,17,3] [(4226107,(Tree.step 4226108 33554433 3 [47,3,31,3,0,3,7,3,7,3,29,3,83,47,3,5,17,3,5,7,3] [(16842751,(Tree.step 16842752 33554433 3 [31,3,83,5,5,3] []))]))])),(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,3,23,1777,3,3,1607,7,0,29,3,47,3,7] [(16316353,(Tree.step 16316354 16316354 2 [] []))])),(16316353,(Tree.step 16316354 16316354 2 [] []))])),(4095037,(Tree.step 4095038 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,3,7,29,3,17,3] [(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,7,29,3,17,3,7] []))])),(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,3,23,1777,3,3,1607,7,0,29,3,7] [(16316353,(Tree.step 16316354 16316354 2 [] []))])),(16316353,(Tree.step 16316354 16316354 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part796 : Tree := (Tree.step 263168 8388609 2 [0,3,7,3,47,3,29,3,13,3,0,3,0,3,11,3,829,3,3,0,3,13,3,1567,3,7,3,37,3,1777,0,3,3,509,3,181,3,107,3,5,3] [(524287,part797),(528391,part970),(2113567,(Tree.step 2113568 8388609 2 [3,47,13,3,3,0,1567,3,3,1777,0,3,181,3,3,47] [(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,3,47,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,47,17] []))])),(4226107,(Tree.step 4226108 8388609 2 [47,3,3,1777,3,47] []))])),(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,3,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,17] []))])),(4226107,(Tree.step 4226108 8388609 2 [47,3,3,1777,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part991 : Tree := (Tree.step 528392 8388609 2 [3,7,3,47,29,3,13,3,0,3,3,829,3,3,0,13,3,1567,3,3,37,3,1777,0,3,509,3,181,3,0,3,5,3,11,3,29] [(1048573,(Tree.step 1048574 8388609 2 [3,7,3,47,29,3,13,3,0,3,3,829,3,3,0,3,1567,3,37,3,1777,0,3,3,181,3,11,3,29,5,3,7] [(2113567,(Tree.step 2113568 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,1567,3,23,3,1777,3,0,3,1607,181,3,227,29,3,3,7,3,47,3] [(4095037,(Tree.step 4095038 16777217 2 [3,47,3,13,3,3,7,3,7,0,3,29,3,3,7,3,47,3,17,3] [(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,29,3,7,3,47,3,17,3,7] []))])),(4226107,(Tree.step 4226108 16777217 2 [47,3,3,3,7,3,23,1777,3,3,1607,29,3,7,3,47,3,7] []))])),(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,29,3,7,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,29,7,17] []))])),(4226107,(Tree.step 4226108 8388609 2 [47,3,3,1777,3,29,7] []))])),(2113567,(Tree.step 2113568 8388609 2 [3,47,13,3,3,0,1567,3,3,1777,0,3,181,3,5,3,29,47] [(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,5,3,29,47,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,3,29,47,17] []))])),(4226107,(Tree.step 4226108 8388609 2 [47,3,3,1777,3,3,29,47] []))])),(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,5,3,29,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,3,29,17] []))])),(4226107,(Tree.step 4226108 8388609 2 [47,3,3,1777,3,3,29] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def part990 : Tree := (Tree.step 524288 4194305 2 [3,7,3,3,29,3,0,3,0,11,3,829,3,13,3,1567,3,37,3,0,509,3,181,0,3,5] [(528391,part991),(1048573,(Tree.step 1048574 4194305 2 [3,7,3,29,3,3,0,3,829,3,3,1567,37,3,0,3,181,5,3] [(2113567,(Tree.step 2113568 8388609 2 [3,47,13,3,3,0,1567,3,3,1777,0,3,181,3,3,7,47] [(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,3,7,47,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,7,47,17] []))])),(4226107,(Tree.step 4226108 8388609 2 [47,3,3,1777,3,7,47] []))])),(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,3,7,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,7,17] []))]))])),(2113567,(Tree.step 2113568 4194305 2 [3,1567,3,0,181,5] [(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,5,3,47,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,3,47,17] []))]))])),(4095037,(Tree.step 4095038 4095038 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private noncomputable def total : Tree := (Tree.step 124716 4194305 2 [0,3,0,3,7,3,3,0,3,29,3,7,3,0,3,0,7,3,11,3,829,3,3,0,3,13,3,1567,19,3,7,3,37,3,0,11,3,509,3,181] [(131071,part1),(253951,part441),(263167,part796),(524287,part990),(528391,(Tree.step 528392 4194305 2 [3,7,3,29,3,3,0,3,829,3,13,3,1567,3,37,3,0,509,3,181,11,3] [(2113567,(Tree.step 2113568 4194305 2 [3,1567,3,0,181] [(4095037,(Tree.step 4095038 8388609 2 [3,47,13,3,3,0,29,47,17] [(4226107,(Tree.step 4226108 8388609 2 [47,3,29,47,17] []))]))])),(4095037,(Tree.step 4095038 4095038 2 [] []))])),(2113567,(Tree.step 2113568 4194305 2 [3,1567,3,0,181] [(4095037,(Tree.step 4095038 4095038 2 [] []))])),(4095037,(Tree.step 4095038 4095038 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws)=true)
    (checked : ∀z∈cs, validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬ q ∣ z.1+1)) (z.1+1) z.2=true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs)=true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified916 : validate floorMass ceilMass 15 [1048573,524287,263167,31,4111] [1048573,263167,31,4111] 1048574 part916=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified817 : validate floorMass ceilMass 12 [16777183,16316353,4226107,528391,524287,263167,31,4111] [16777183,16316353,4226107,528391] 16777184 part817=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified816 : validate floorMass ceilMass 13 [16316353,4226107,528391,524287,263167,31,4111] [16316353,4226107,528391,524287] 16316354 part816=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified817
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified815 : validate floorMass ceilMass 14 [4226107,528391,524287,263167,31,4111] [4226107,528391,524287,263167,31] 4226108 part815=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified816
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified798 : validate floorMass ceilMass 15 [528391,524287,263167,31,4111] [528391,524287,263167,31,4111] 528392 part798=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact verified815
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified797 : validate floorMass ceilMass 16 [524287,263167,31,4111] [524287,263167,31,4111] 524288 part797=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified798
    · exact verified916
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified796 : validate floorMass ceilMass 17 [263167,31,4111] [263167,31,4111] 263168 part796=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified797
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified696 : validate floorMass ceilMass 15 [1048573,524287,253951,31,4111] [1048573,253951,4111] 1048574 part696=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified574 : validate floorMass ceilMass 12 [16842751,16777183,8126431,528391,524287,253951,31,4111] [16842751,16777183,8126431,528391,4111] 16842752 part574=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified573 : validate floorMass ceilMass 13 [16777183,8126431,528391,524287,253951,31,4111] [16777183,8126431,528391,4111] 16777184 part573=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified574
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified560 : validate floorMass ceilMass 14 [8126431,528391,524287,253951,31,4111] [8126431,528391,524287,4111] 8126432 part560=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact verified573
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified554 : validate floorMass ceilMass 15 [528391,524287,253951,31,4111] [528391,524287,253951,4111] 528392 part554=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact verified560
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified553 : validate floorMass ceilMass 16 [524287,253951,31,4111] [524287,253951,4111] 524288 part553=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified554
    · exact verified696
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified463 : validate floorMass ceilMass 13 [16904431,16842751,8126431,263167,253951,31,4111] [16904431,16842751,8126431,263167] 16904432 part463=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified462 : validate floorMass ceilMass 14 [16842751,8126431,263167,253951,31,4111] [16842751,8126431,263167,4111] 16842752 part462=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified463
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified450 : validate floorMass ceilMass 15 [8126431,263167,253951,31,4111] [8126431,263167,4111] 8126432 part450=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact verified462
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified442 : validate floorMass ceilMass 16 [263167,253951,31,4111] [263167,253951,4111] 263168 part442=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact verified450
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified441 : validate floorMass ceilMass 17 [253951,31,4111] [253951,4111] 253952 part441=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified442
    · decide +kernel
    · exact verified553
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified193 : validate floorMass ceilMass 7 [137975824351,8655068671,4328587261,4311744511,2164293631,1073733343,33554167,16904431,16842751,4194271,131071,31,4111] [137975824351,8655068671,4328587261,1073733343,16842751,31] 137975824352 part193=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified192 : validate floorMass ceilMass 8 [8655068671,4328587261,4311744511,2164293631,1073733343,33554167,16904431,16842751,4194271,131071,31,4111] [8655068671,4328587261,4311744511,1073733343,16842751,31] 8655068672 part192=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified193
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified191 : validate floorMass ceilMass 9 [4328587261,4311744511,2164293631,1073733343,33554167,16904431,16842751,4194271,131071,31,4111] [4328587261,4311744511,1073733343,16904431,16842751,31] 4328587262 part191=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified192
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified190 : validate floorMass ceilMass 10 [4311744511,2164293631,1073733343,33554167,16904431,16842751,4194271,131071,31,4111] [4311744511,2164293631,1073733343,16904431,16842751,31] 4311744512 part190=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified191
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified189 : validate floorMass ceilMass 11 [2164293631,1073733343,33554167,16904431,16842751,4194271,131071,31,4111] [2164293631,1073733343,16904431,16842751,31] 2164293632 part189=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified190
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified158 : validate floorMass ceilMass 12 [1073733343,33554167,16904431,16842751,4194271,131071,31,4111] [1073733343,16904431,16842751,31] 1073733344 part158=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact verified189
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified157 : validate floorMass ceilMass 13 [33554167,16904431,16842751,4194271,131071,31,4111] [33554167,16904431,16842751,31] 33554168 part157=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified158
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified156 : validate floorMass ceilMass 14 [16904431,16842751,4194271,131071,31,4111] [16904431,16842751,4194271,31] 16904432 part156=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified157
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified155 : validate floorMass ceilMass 15 [16842751,4194271,131071,31,4111] [16842751,4194271,31,4111] 16842752 part155=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified156
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified154 : validate floorMass ceilMass 16 [4194271,131071,31,4111] [4194271,31,4111] 4194272 part154=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified155
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified69 : validate floorMass ceilMass 11 [536866807,134742007,67108351,16904431,16842751,4095037,131071,31,4111] [536866807,134742007,16904431,4095037] 536866808 part69=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified7 : validate floorMass ceilMass 11 [269484013,134742007,67108351,16904431,16842751,4095037,131071,31,4111] [269484013,67108351,16904431,4095037] 269484014 part7=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified6 : validate floorMass ceilMass 12 [134742007,67108351,16904431,16842751,4095037,131071,31,4111] [134742007,67108351,16904431,4095037] 134742008 part6=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified7
    · exact verified69
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified5 : validate floorMass ceilMass 13 [67108351,16904431,16842751,4095037,131071,31,4111] [67108351,16904431,16842751,4095037] 67108352 part5=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified6
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified4 : validate floorMass ceilMass 14 [16904431,16842751,4095037,131071,31,4111] [16904431,16842751,4095037,131071] 16904432 part4=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact verified5
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified3 : validate floorMass ceilMass 15 [16842751,4095037,131071,31,4111] [16842751,4095037,131071,4111] 16842752 part3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified4
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified2 : validate floorMass ceilMass 16 [4095037,131071,31,4111] [4095037,131071,4111] 4095038 part2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified3
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem verified1 : validate floorMass ceilMass 17 [131071,31,4111] [131071,31,4111] 131072 part1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified2
    · exact verified154
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem certified : validate floorMass ceilMass 18 [31,4111] [31,4111] 124716 total=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified1
    · exact verified441
    · exact verified796
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
theorem reject {X : Finset ℕ} (model : Model X need target)
    (state : Known X {31,4111} {31,4111}) (after : ∀p∈X\{31,4111},124716≤ p) : False := by
  have lb : floorMass ≤ need := by decide +kernel
  have ub : target ≤ ceilMass := by decide +kernel
  have outer : Model X floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 18 [31,4111] [31,4111] 124716 total _ _ certified
  · simpa using state
  · simpa using after

end OMA.Weight257Check186

namespace OMA.Weight257Check186
open Finset Weight257Bands Weight257SmallCases Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

set_option maxRecDepth 16000 in
theorem as_quota {X : Finset ℕ} (pos : ∀p∈X,0< p) :
    Weight257Window.mass X=Weight257Bands.mass X := by
  apply prod_congr rfl
  intro p hp
  have pp : (0:ℚ)< p := by exact_mod_cast pos p hp
  unfold A quota
  field_simp

set_option maxRecDepth 16000 in
theorem lower_mass {a i : ℕ} {X : Finset ℕ} (ha : 256≤ a) (exp : a=i+1489)
    (pos : ∀p∈X,0< p)
    (eq : (2^a+1)*(∏p∈X,(p+1))=2^i*257^186*(∏p∈X,p)) :
    need ≤ Weight257Window.mass X := by
  have cast := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at cast
  have pp : 0 < (∏p∈X,(p:ℚ)) := prod_pos (fun p hp => by exact_mod_cast pos p hp)
  have big : (2:ℚ)^256≤2^a := pow_le_pow_right₀ (by norm_num) ha
  have goal : (2:ℚ)^a*target=2^i*257^186 := by
    rw [exp,pow_add]
    unfold target
    field_simp
  have eqm : Weight257Window.mass X=(∏p∈X,((p:ℚ)+1))/(∏p∈X,(p:ℚ)) := by
    rw [as_quota pos]
    unfold Weight257Bands.mass quota
    rw [prod_div_distrib]
  have norm : (2^a+1)*Weight257Window.mass X=(2:ℚ)^a*target := by
    rw [eqm,goal,←mul_div_assoc,div_eq_iff pp.ne']
    exact cast
  have val : Weight257Window.mass X=target*((2:ℚ)^a/(2^a+1)) := by
    rw [←mul_div_assoc,eq_div_iff (by positivity)]
    linarith only [norm]
  rw [val]
  apply mul_le_mul_of_nonneg_left _ (show 0≤ target by unfold target;positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [big]
end OMA.Weight257Check186

end

section

open OMA.Weight257ProofTable

namespace OMA.Weight257FastRows
open OMA.Weight257Strong

def row (c k : ℕ) (xs : List ℕ) (w : ℕ) : Prop :=
  let p:=c*k-1
  if w=0 then p∈xs
  else if w=1 then p≤1
  else if w=2 then 3∣ c*k ∧ p≠5
  else if w%2=0 then 1< w/2 ∧ w/2< p ∧ w/2∣ p
  else (w/2).Prime ∧ w/2≠2 ∧ w/2≠257 ∧ w/2< c ∧ w/2∣ c*k

instance (c k : ℕ) (xs : List ℕ) (w : ℕ) : Decidable (row c k xs w) := by
  unfold row
  dsimp only
  repeat first | split | infer_instance

def rows (c : ℕ) (xs : List ℕ) (start : ℕ) (ws : List ℕ) : Bool :=
  (List.range ws.length).all (fun i => decide (row c (start+i) xs (ws[i]?.getD 0)))

theorem lookup {c start k : ℕ} {xs ws : List ℕ} (tab : rows c xs start ws=true)
    (low : start≤ k) (high : k< start+ws.length) : ∃w,row c k xs w := by
  let i:=k-start
  have eq : start+i=k := by dsimp [i]; omega
  have within : i< ws.length := by dsimp [i]; omega
  have h := of_decide_eq_true (List.all_eq_true.mp tab i (List.mem_range.mpr within))
  exact ⟨_,eq ▸ h⟩

theorem window {P : Finset ℕ} (r : Rules P) {p c K : ℕ} (xs : List ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀ d : ℕ, d.Prime → d≠2 → d∉({257}:Finset ℕ) → d∣ p+1 → c≤ d)
    (far : p+1< c*K) (pos : 0< c)
    (table : ∀k< K,∃w,row c k xs w) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have h : k< K := by rwa [eq,Nat.mul_lt_mul_left pos] at far
  obtain ⟨w,hw⟩ := table k h
  have shift : c*k-1=p := by omega
  unfold row at hw
  dsimp only at hw
  rw [shift,←eq] at hw
  split at hw
  · exact hw
  split at hw
  · have bound := (r.prime p hp).two_le
    omega
  split at hw
  · exact (hw.2 (r.three hp hw.1)).elim
  split at hw
  · rcases (Nat.dvd_prime (r.prime p hp)).mp hw.2.2 with h1|hp'
    · omega
    · omega
  · exact (Nat.not_le_of_lt hw.2.2.2.1) (least _ hw.1 hw.2.1 (by simpa using hw.2.2.1) hw.2.2.2.2)|>.elim

end OMA.Weight257FastRows

namespace OMA.Weight257QuotaForest
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxRecDepth 12000 in
structure KnownRange (P : Finset ℕ) (lo hi : ℚ) (cut : ℕ) (yes no : List ℕ) : Prop
    extends Weight257Strong.Known P yes no where
  odd : 2∉P
  lower : lo≤∏p∈P,A p
  strict : ∀S⊆P,(∏p∈S,A p)< hi
  small : ∀p∈P,p< cut → p∈yes

set_option maxRecDepth 12000 in
def smallRoots : Finset ℕ := {3,7,31,127,4111,8191,16447,131071,263167,524287,528391,2113567,16842751}
set_option maxRecDepth 12000 in
private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 0,3 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 2,1 => 13
  | 2,2 => 3
  | 3,1 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 5,1 => 3
  | 6,0 => 3
  | 6,2 => 3
  | 7,1 => 3
  | 7,2 => 7
  | 8,0 => 3
  | 8,1 => 11
  | 8,2 => 3
  | 9,0 => 7
  | 9,1 => 3
  | 10,0 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 12,0 => 3
  | 12,1 => 29
  | 13,1 => 3
  | 14,0 => 3
  | 14,1 => 13
  | 15,0 => 7
  | 15,1 => 3
  | 16,0 => 3
  | 18,0 => 3
  | 20,0 => 3
  | 21,0 => 7
  | 22,0 => 3
  | 23,0 => 47
  | 24,0 => 3
  | 25,0 => 31
  | _, _ => 1
set_option maxRecDepth 3000 in
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<33554432)
    (leaf : ∀ c, c.Prime → c≠2 → c∣ q+1 → c∈({257}:Finset ℕ)) : q∈smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<27 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<4 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 27, ∀ j : Fin 4, let n := 2^k.val*257^j.val-1
      n<33554432 → n∈smallRoots ∨ n≤1 ∨ n=2 ∨ (1< rootDiv k j ∧ rootDiv k j< n ∧ rootDiv k j∣ n) ∨ 3∣ n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 12000 in
private theorem leaves {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (β : ℕ→ℚ) (hB : ∀p∈P,A p≤β p ∧ β p≤ B p)
    (h4 : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) →
      β c≠B c → A c*β p≤β c) :
    ∃L:Finset ℕ,L⊆P ∧ (∀q∈L,∀c:ℕ,c.Prime→c≠2→c∣ q+1→c∈({257}:Finset ℕ)) ∧
      (∏p∈P,A p) ≤ ∏q∈L,β q := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({257}:Finset ℕ)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    r.child hp ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 (by simpa using ((hg p).2.2.1 h).2.2) (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact r.same hp hp' hc.1 hc.2.1 (by simpa using hc.2.2) (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({257}:Finset ℕ) := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  exact ⟨_,Finset.filter_subset _ _,hleaf,hpath⟩

set_option maxRecDepth 12000 in
theorem cap {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤ w p ∧ w p≤ B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣ p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d) → w c≠B c → A c*w p≤ w c)
    (keep : ∀p∈P,p∈smallRoots→p∈R) (ones : ∀p∈R,1≤ w p) :
    (∏p∈P,A p) ≤ (∏p∈R,w p)*(33554432/33554413) := by
  classical
  obtain ⟨L,sub,leaf,ineq⟩ := leaves pr r w bounds steps
  let U := L.filter (fun p => p<33554432)
  let V := L.filter (fun p => ¬p<33554432)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤ w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (33554432/33554413:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=33554432) (L:=3) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  exact ineq.trans (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)

end OMA.Weight257QuotaForest

/- Multiplicatively closed lists of small multipliers. Any divisor of a
successor inside a fixed source belongs to that source, which bounds the
entire coefficient by a finite list of allowable smooth numbers. -/
namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257FastRows

set_option maxRecDepth 12000 in
private theorem smooth {F K : List ℕ} {limit : ℕ}
    (one : 1∈K) (closed : ∀t∈K,∀d∈F,d*t< limit → d*t∈K) {k : ℕ}
    (pos : 0< k) (bound : k< limit) (factors : ∀d : ℕ,d.Prime → d∣ k → d∈F) : k∈K := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases eq : k=1
    · simpa [eq] using one
    let d := k.minFac
    have dp : d.Prime := Nat.minFac_prime eq
    have dv : d∣ k := Nat.minFac_dvd _
    let t := k/d
    have rep : d*t=k := by dsimp [t]; rw [Nat.mul_comm,Nat.div_mul_cancel dv]
    have lower : 0< t := Nat.div_pos (Nat.le_of_dvd pos dv) dp.pos
    have smaller : t< k := Nat.div_lt_self pos dp.one_lt
    have td : t∣ k := ⟨d,by rw [Nat.mul_comm,rep]⟩
    have inK := ih t smaller lower (by omega) (fun r pr h => factors r pr (h.trans td))
    have res := closed t inK d (factors d dp dv) (rep ▸ bound)
    rwa [rep] at res

set_option maxRecDepth 12000 in
theorem sparse_window {P : Finset ℕ} {lo hi : ℚ} {cut : ℕ} {yes no : List ℕ}
    (h : KnownRange P lo hi cut yes no) {p c lim : ℕ} (fs : List ℕ) (ks : List (ℕ×ℕ)) (xs : List ℕ)
    (hp : p∈P) (edge : c∣ p+1)
    (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→c≤ d)
    (range : p+1< c*lim) (positive : 0< c) (small : lim≤ cut)
    (tw : 2∈fs) (z : 257∈fs) (members : ∀q∈yes,c≤ q→q∈fs)
    (one : 1∈ks.map Prod.fst)
    (closed : ∀t∈(ks.map Prod.fst),∀d∈fs,d*t< lim→d*t∈ks.map Prod.fst)
    (cert : ks.all (fun v => decide (row c v.1 xs v.2))=true) : p∈xs := by
  obtain ⟨k,eq⟩ := edge
  have kb : k< lim := by rwa [eq,Nat.mul_lt_mul_left positive] at range
  have kp : 0< k := by by_contra! h'; rw [show k=0 by omega,Nat.mul_zero] at eq; omega
  have good : k∈ks.map Prod.fst := by
    apply smooth one closed kp kb
    intro d pd dk
    by_cases d2 : d=2
    · simpa [d2] using tw
    by_cases dz : d=257
    · simpa [dz] using z
    have dp : d∣ p+1 := eq ▸ (dk.trans (dvd_mul_left _ _))
    have member := h.r.child hp pd d2 dz dp
    have le := Nat.le_of_dvd kp dk
    exact members d (h.small d member (by omega)) (least d pd d2 (by simpa using dz) dp)
  obtain ⟨v,hv,pair⟩ := List.mem_map.mp good
  have check := of_decide_eq_true (List.all_eq_true.mp cert v hv)
  change row c v.1 xs v.2 at check
  rw [pair] at check
  have shift : c*k-1=p := by omega
  unfold row at check
  dsimp only at check
  rw [shift,←eq] at check
  split at check
  · exact check
  split at check
  · have := (h.r.prime p hp).two_le
    omega
  split at check
  · exact (check.2 (h.r.three hp check.1)).elim
  split at check
  · rcases (Nat.dvd_prime (h.r.prime p hp)).mp check.2.2 with v|v <;> omega
  · exact ((not_le_of_gt check.2.2.2.1) (least _ check.1 check.2.1
      (by simpa using check.2.2.1) check.2.2.2.2)).elim
end OMA.Weight257QuotaForest

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow312A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (59260415679821/50000000000000) (59260415693619/50000000000000) 6091 [7,31,223] [3,5,19,607,991,3967,4111,8191]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(7,(11479887871/10000000000)),
  (31,(1290350463/1250000000)),
  (223,(10044901887/10000000000)),
  (16447,(312520831/312500000)),
  (63487,(1250027011/1250000000)),
  (131071,(5000068627/5000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  have cap := h.strict ({7,31,61}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad991 {P} (h : H P) : 991∉P := by
  exact h.lacks 991 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3967 {P} (h : H P) : 3967∉P := by
  exact h.lacks 3967 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7687 {P} (h : H P) : 7687∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad59581 {P} (h : H P) : 59581∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  intro hp
  have cap := h.strict ({7,31,223,1783}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  exact h.lacks 8191 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→7≤ d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→31≤ d) :
    A 31*W tbl p ≤ W tbl 31 := by
  by_cases far : 31*2986 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=92565) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 31)).trans (by decide +kernel)
  · have small := sparse_window (lim:=2986) h [2,31,223,257] [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(223,4),(248,0),(256,6),(257,4),(446,10),(496,6),(512,118),(514,6),(892,6),(961,4),(992,14),(1024,6),(1028,22),(1784,58),(1922,0),(1984,6),(2048,0),(2056,6)] [61,991,3967,7687,59581,63487] hp edge least
      (by omega : p+1<31*2986) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad61 h) hp).elim
    · exact ((bad991 h) hp).elim
    · exact ((bad3967 h) hp).elim
    · exact ((bad7687 h) hp).elim
    · exact ((bad59581 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→223≤ d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*1532 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=341635) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=1532) h [2,223,257] [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14)] [1783] hp edge least
      (by omega : p+1<223*1532) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad1783 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→16447≤ d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*21 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=345386) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 16447)).trans (by decide +kernel)
  · have small := sparse_window (lim:=21) h [2,257] [(1,4),(2,14),(4,6),(8,10),(16,6)] [] hp edge least
      (by omega : p+1<16447*21) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step63487 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 63487∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→63487≤ d) :
    A 63487*W tbl p ≤ W tbl 63487 := by
  by_cases far : 63487*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=380921) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 63487)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,14),(4,6)] [] hp edge least
      (by omega : p+1<63487*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→131071≤ d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=393212) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,22)] [] hp edge least
      (by omega : p+1<131071*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,16447,63487,131071] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step16447 h hp edge least
      · exact step63487 h hp edge least
      · exact step131071 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow312A

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow312B

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (59260415679821/50000000000000) (59260415693619/50000000000000) 23752 [7,31,223,8191] [3,5,19,607,991,3967,4111]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(7,(5739912501/5000000000)),
  (31,(2580686793/2500000000)),
  (223,(2511211719/2500000000)),
  (8191,(5000640949/5000000000)),
  (63487,(5000080661/5000000000)),
  (131071,(10000082489/10000000000)),
  (262111,(5000030519/5000000000)),
  (263167,(10000041809/10000000000)),
  (524221,(5000011443/5000000000)),
  (524287,(10000032421/10000000000)),
  (528391,(625001421/625000000)),
  (1048573,(10000013347/10000000000)),
  (2113567,(5000004271/5000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤ x.2 ∧ x.2≤ B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  have cap := h.strict ({7,31,61}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad991 {P} (h : H P) : 991∉P := by
  exact h.lacks 991 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3967 {P} (h : H P) : 3967∉P := by
  exact h.lacks 3967 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7687 {P} (h : H P) : 7687∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad59581 {P} (h : H P) : 59581∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad123007 {P} (h : H P) : 123007∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  intro hp
  have cap := h.strict ({7,31,223,1783}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16381 {P} (h : H P) : 16381∉P := by
  intro hp
  have cap := h.strict ({7,31,223,8191,16381}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  exact h.lacks 4111 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  intro hp
  have cap := h.strict ({7,31,223,8191,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 31 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→7≤ d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→31≤ d) :
    A 31*W tbl p ≤ W tbl 31 := by
  by_cases far : 31*4000 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=123999) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 31)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4000) h [2,31,223,257,8191] [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(223,4),(248,0),(256,6),(257,4),(446,10),(496,6),(512,118),(514,6),(892,6),(961,4),(992,14),(1024,6),(1028,22),(1784,58),(1922,0),(1984,6),(2048,0),(2056,6),(3568,6),(3844,6),(3968,0)] [61,991,3967,7687,59581,63487,123007] hp edge least
      (by omega : p+1<31*4000) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad61 h) hp).elim
    · exact ((bad991 h) hp).elim
    · exact ((bad3967 h) hp).elim
    · exact ((bad7687 h) hp).elim
    · exact ((bad59581 h) hp).elim
    · decide +kernel
    · exact ((bad123007 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→223≤ d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*23543 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5250088) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=23543) h [2,223,257,8191] [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8191,4),(8192,10),(8224,6),(14272,6),(16382,10),(16384,6),(16448,34)] [1783] hp edge least
      (by omega : p+1<223*23543) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad1783 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→8191≤ d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*41 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=335830) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 8191)).trans (by decide +kernel)
  · have small := sparse_window (lim:=41) h [2,257,8191] [(1,4),(2,0),(4,6),(8,14),(16,6),(32,0)] [16381,262111] hp edge least
      (by omega : p+1<8191*41) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad16381 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step63487 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 63487∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→63487≤ d) :
    A 63487*W tbl p ≤ W tbl 63487 := by
  by_cases far : 63487*83 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5269420) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 63487)).trans (by decide +kernel)
  · have small := sparse_window (lim:=83) h [2,257] [(1,4),(2,14),(4,6),(8,10),(16,6),(32,2102),(64,6)] [] hp edge least
      (by omega : p+1<63487*83) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→131071≤ d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*25 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3276774) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=25) h [2,257] [(1,4),(2,22),(4,6),(8,26),(16,6)] [] hp edge least
      (by omega : p+1<131071*25) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step262111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 262111∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→262111≤ d) :
    A 262111*W tbl p ≤ W tbl 262111 := by
  by_cases far : 262111*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1048443) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 262111)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4) h [2,257] [(1,4),(2,0)] [524221] hp edge least
      (by omega : p+1<262111*4) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→263167≤ d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*20 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5263339) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=20) h [2,257] [(1,4),(2,214),(4,6),(8,10),(16,6)] [] hp edge least
      (by omega : p+1<263167*20) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524221∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→524221≤ d) :
    A 524221*W tbl p ≤ W tbl 524221 := by
  by_cases far : 524221*11 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5766430) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 524221)).trans (by decide +kernel)
  · have small := sparse_window (lim:=11) h [2,257] [(1,4),(2,34),(4,6),(8,82)] [] hp edge least
      (by omega : p+1<524221*11) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→524287≤ d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 524287)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,0)] [1048573] hp edge least
      (by omega : p+1<524287*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→528391≤ d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*10 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5283909) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=10) h [2,257] [(1,4),(2,22),(4,6),(8,58)] [] hp edge least
      (by omega : p+1<528391*10) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→1048573≤ d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=6291437) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 1048573)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,10),(4,6)] [] hp edge least
      (by omega : p+1<1048573*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2113567 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2113567∣ p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣ p+1→2113567≤ d) :
    A 2113567*W tbl p ≤ W tbl 2113567 := by
  by_cases far : 2113567*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=6340700) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤ A 2113567)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,94)] [] hp edge least
      (by omega : p+1<2113567*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,31,8191,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,31,223,8191,63487,131071,262111,263167,524221,524287,528391,1048573,2113567] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step31 h hp edge least
      · exact step223 h hp edge least
      · exact step8191 h hp edge least
      · exact step63487 h hp edge least
      · exact step131071 h hp edge least
      · exact step262111 h hp edge least
      · exact step263167 h hp edge least
      · exact step524221 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least
      · exact step2113567 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow312B

namespace OMA.Weight257QuotaForest
open Finset Weight257Strong Weight257Bands Weight257SmallCases
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1 (dyadic_index)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
structure MassWindow (P : Finset ℕ) (lo hi : ℚ) : Prop where
  r : Rules P
  odd : 2∉P
  lower : lo≤∏p∈P,A p
  strict : ∀S⊆P,(∏p∈S,A p)< hi

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem pack {P : Finset ℕ} {lo hi : ℚ} (s : MassWindow P lo hi) (cut : ℕ) (yes no : List ℕ)
    (has : ∀p∈yes,p∈P) (lacks : ∀p∈no,p∉P)
    (overweight : hi ≤ A (cut-1) * ∏q∈yes.toFinset,A q) : KnownRange P lo hi cut yes no := by
  refine ⟨⟨s.r,has,lacks⟩,s.odd,s.lower,s.strict,?_⟩
  intro p hp hcut
  by_contra missing
  have fresh : p∉yes.toFinset := by simpa using missing
  have sub : yes.toFinset⊆P := fun q hq => has q (List.mem_toFinset.mp hq)
  have q := s.strict (insert p yes.toFinset) (insert_subset_iff.mpr ⟨hp,sub⟩)
  rw [prod_insert fresh] at q
  have pp : (0:ℚ)< p := by exact_mod_cast (s.r.prime p hp).pos
  have le : (p:ℚ)≤↑(cut-1) := by exact_mod_cast (show p≤ cut-1 by omega)
  have cp : (0:ℚ)<↑(cut-1) := pp.trans_le le
  have anti : A (cut-1) ≤ A p := by
    unfold A
    linarith [one_div_le_one_div_of_le pp le]
  have m0 : 0≤∏q∈yes.toFinset,A q := prod_nonneg fun _ _ => by unfold A; positivity
  exact (not_le_of_gt q) (overweight.trans (mul_le_mul_of_nonneg_right anti m0))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem ratio {P : Finset ℕ} {U V : ℕ} (prime : ∀p∈P,p.Prime)
    (positive : 0< U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p)) :
    (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ))=(V:ℚ)/(U:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at numer
  have prodPos : 0<∏p∈P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (prime p hp).pos
  have up : (U:ℚ)≠0 := by exact_mod_cast positive.ne'
  have factor : (∏p∈P,A p)=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (prime p hp).ne_zero
    unfold A
    field_simp
  rw [factor]
  field_simp [prodPos.ne',up]
  linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem range_of_ratio {P : Finset ℕ} {U V : ℕ} {lo hi g : ℚ}
    (r : Rules P) (odd : 2∉P)
    (bound : 4294967296≤ U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p))
    (scale : (V:ℚ)/(U:ℚ)=g) (sl : lo*(4294967297/4294967296)≤ g) (sh : g≤ hi) :
    MassWindow P lo hi := by
  have up : 0< U := by omega
  have uc : (4294967296:ℚ)≤ U := by exact_mod_cast bound
  have mult := (ratio r.prime up eq).trans scale
  have posU : 0<(U:ℚ) := by positivity
  have facL : 1<((U:ℚ)+1)/(U:ℚ) := by rw [lt_div_iff₀ posU]; linarith
  have facH : ((U:ℚ)+1)/(U:ℚ)≤(4294967297/4294967296:ℚ) := by
    rw [div_le_iff₀ posU]; linarith
  have mass_pos : 0<∏p∈P,A p := prod_pos fun _ _ => by unfold A; positivity
  refine ⟨r,odd,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<4294967297/4294967296)).mp
    calc lo*(4294967297/4294967296) ≤ g := sl
       _ = (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ)) := mult.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left facH mass_pos.le
  · intro S hS
    have inclusion : (∏p∈S,A p)≤∏p∈P,A p :=
      prod_le_prod_of_subset_of_one_le hS (fun _ _ => by unfold A; positivity)
        (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine inclusion.trans_lt ((lt_of_lt_of_le ?_ sh))
    rw [←mult]
    simpa using (mul_lt_mul_of_pos_left facL mass_pos)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem scales {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) :
    (↑(2^i*257^j : ℕ):ℚ)/↑(2^a : ℕ)=weight j ∧
    (↑(2^i'*257^j' : ℕ):ℚ)/↑(257^e : ℕ)=2/weight j := by
  obtain ⟨dl,ei,ei'⟩ := dyadic_index (fun p hp => (s.xp p hp).pos)
    (fun p hp => (s.yp p hp).pos) s.left s.right s.two s.odd
  have ae : a=i+(257^j).log2 := by omega
  constructor
  · rw [ae]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add]
    field_simp
  · rw [←s.odd,ei']
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,weight,pow_add,pow_one]
    field_simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem shrink {P Q : Finset ℕ} {U i j : ℕ} (r : Rules P) (sub : Q⊆P)
    (prime : ∀p∈Q,p.Prime) (eq : U*(∏p∈Q,(p+1))=2^i*257^j*(∏p∈Q,p)) : Rules Q where
  prime := prime
  outside := fun d => r.outside (sub d)
  child := fun {_p _c} hp => child prime eq hp
  same := fun {_p _q _c} hp hq => r.same (sub hp) (sub hq)
  square := fun {_p _c} hp => r.square (sub hp)
  three := fun {_p} hp => r.three (sub hp)
  light := fun S hS => r.light S (fun _ h => sub (hS h))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem on_x {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {lo hi : ℚ}
    (r : Rules (X∪Y)) (odd : 2∉X∪Y) (ha : 32≤ a)
    (sl : lo*(4294967297/4294967296)≤ weight j) (sh : weight j≤ hi) : MassWindow X lo hi :=
  range_of_ratio (shrink r subset_union_left s.xp s.left)
    (fun hp => odd (mem_union_left _ hp)) (Nat.pow_le_pow_right (by decide : 0<2) ha)
    s.left (scales s).1 sl sh

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem on_y {a e i j i' j' X Y} (s : Sources a e i j i' j' X Y) {lo hi : ℚ}
    (r : Rules (X∪Y)) (odd : 2∉X∪Y) (he : 32≤ e)
    (sl : lo*(4294967297/4294967296)≤2/weight j) (sh : 2/weight j≤ hi) : MassWindow Y lo hi :=
  range_of_ratio (shrink r subset_union_right s.yp s.right)
    (fun hp => odd (mem_union_right _ hp)) ((by decide : 4294967296≤(257:ℕ)^32).trans
      (Nat.pow_le_pow_right (by decide) he)) s.right (scales s).2 sl sh
end OMA.Weight257QuotaForest

end

section

open scoped BigOperators
namespace OMA.Weight257.SmallExclusions607
def blocks : Finset (ℕ×ℕ) := {(0,1),(10,607),(8,223),(5,31),
  (18,607*223),(15,607*31),(13,223*31),(23,4196191)}

def fixed : Finset ℕ := {3,5,7,19,31,223,607}

def picked (w : ℕ×ℕ) : Finset ℕ :=
  (if 607∣w.2 then {3,5,19,607} else ∅) ∪
  (if 223∣w.2 then {7,223} else ∅) ∪
  (if 31∣w.2 then {31} else ∅)

private theorem partition_data :
    ∀w∈blocks, picked w⊆fixed ∧ 0<w.2 ∧ 0<4196191/w.2 ∧
    (∏p∈picked w,(p+1))*w.2=2^w.1*(∏p∈picked w,p) ∧
    (∏p∈fixed\picked w,(p+1))*(4196191/w.2)=2^(23-w.1)*(∏p∈fixed\picked w,p) := by
  decide +kernel

private theorem attach {s c h t : ℕ} {U B : Finset ℕ} (cp : 0<c) (dis : Disjoint U B)
    (balance : s*2^h*(∏p∈U,(p+1))=t*c*(∏p∈U,p))
    (block : (∏p∈B,(p+1))*c=2^h*(∏p∈B,p)) :
    s*(∏p∈U∪B,(p+1))=t*(∏p∈U∪B,p) := by
  rw [Finset.prod_union dis,Finset.prod_union dis]
  apply Nat.eq_of_mul_eq_mul_left cp
  calc
    _ = s*(∏p∈U,(p+1))*((∏p∈B,(p+1))*c) := by ring
    _ = s*(∏p∈U,(p+1))*(2^h*(∏p∈B,p)) := by rw [block]
    _ = (s*2^h*(∏p∈U,(p+1)))*(∏p∈B,p) := by ring
    _ = (t*c*(∏p∈U,p))*(∏p∈B,p) := by rw [balance]
    _ = _ := by ring

/- The eight possible allocations put complete prime chains on the two sides. -/
theorem restore_exact {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (wm : w∈blocks) (uv : Disjoint U V) (off : 607∉U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(23-w.1)*(∏p∈V,(p+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏p∈V,p)) :
    ∃ X Y : Finset ℕ, X=U∪picked w ∧ Y=V∪(fixed\picked w) ∧ Disjoint X Y ∧ (5∈X ∨ 5∈Y) ∧
      (∀p∈X,p.Prime ∧ p≠2 ∧ p≠257) ∧ (∀p∈Y,p.Prime ∧ p≠2 ∧ p≠257) ∧
      (2^a+1)*(∏p∈X,(p+1))=2^(a-(257^j:ℕ).log2)*257^j*(∏p∈X,p) ∧
      (257^e+1)*(∏p∈Y,(p+1))=2^((257^j:ℕ).log2+1)*257^(e-j)*(∏p∈Y,p) := by
  obtain ⟨sub,wp,dp,bc,cc⟩ := partition_data w wm
  let B := picked w
  let C := fixed\B
  have cert : ∀p∈fixed, p.Prime ∧ p≠2 ∧ p≠257 ∧ p≤607 := by
    intro p hp
    simp only [fixed,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have away (p : ℕ) (mp : p∈U∪V) (mf : p∈fixed) : False := by
    have m := (pr p mp).1
    have n := (cert p mf).2.2.2
    have eq : p=607 := by omega
    exact off (eq ▸ mp)
  have csub (p : ℕ) (mc : p∈C) : p∈fixed := (Finset.mem_sdiff.mp mc).1
  have dub : Disjoint U B := Finset.disjoint_left.mpr (fun p pu pb =>
    away p (Finset.mem_union_left V pu) (sub pb))
  have dvc : Disjoint V C := Finset.disjoint_left.mpr (fun p pv pc =>
    away p (Finset.mem_union_right U pv) (csub p pc))
  have dxy : Disjoint (U∪B) (V∪C) := by
    apply Finset.disjoint_left.mpr
    intro p px py
    rcases Finset.mem_union.mp px with pu|pb <;> rcases Finset.mem_union.mp py with pv|pc
    · exact Finset.disjoint_left.mp uv pu pv
    · exact away p (Finset.mem_union_left V pu) (csub p pc)
    · exact away p (Finset.mem_union_right U pv) (sub pb)
    · exact (Finset.mem_sdiff.mp pc).2 pb
  have pfix (p : ℕ) (mp : p∈fixed) : p.Prime ∧ p≠2 ∧ p≠257 := by
    obtain ⟨a,b,c,_⟩ := cert p mp
    exact ⟨a,b,c⟩
  have pbig (p : ℕ) (mp : p∈U∪V) : p.Prime ∧ p≠2 ∧ p≠257 := by
    obtain ⟨b,a⟩ := pr p mp
    exact ⟨a,by omega,by omega⟩
  refine ⟨U∪B,V∪C,rfl,rfl,dxy,?_,?_,?_,attach wp dub binary bc,attach dp dvc odd cc⟩
  · by_cases mp : 5∈B
    · exact Or.inl (Finset.mem_union_right U mp)
    · exact Or.inr (Finset.mem_union_right V (Finset.mem_sdiff.mpr ⟨by decide,mp⟩))
  · intro p mp
    exact (Finset.mem_union.mp mp).elim (fun m => pbig p (Finset.mem_union_left V m))
      (fun m => pfix p (sub m))
  · intro p mp
    exact (Finset.mem_union.mp mp).elim (fun m => pbig p (Finset.mem_union_right U m))
      (fun m => pfix p (csub p m))

end OMA.Weight257.SmallExclusions607

end

section

namespace OMA.Weight257.SmallExclusions607
open Finset OMA.Weight257Strong OMA.Weight257SmallCases OMA.Weight257Bands
open OMA.Weight257QuotaForest

set_option maxRecDepth 16000 in
private theorem next_floor {S : Finset ℕ} {p M : ℕ} {u : ℚ}
    (pm : 0 < p) (mp : 0 < M) (outside : p∉S) (bound : mass (insert p S)< u)
    (threshold : u≤ quota M*mass S) : M< p := by
  by_contra! order
  have ppos : (0:ℚ)< p := by exact_mod_cast pm
  have mpos : (0:ℚ)< M := by exact_mod_cast mp
  have leq : (p:ℚ)≤ M := by exact_mod_cast order
  have anti : quota M ≤ quota p := by
    unfold quota
    apply (div_le_div_iff₀ mpos ppos).mpr
    nlinarith
  have positive : 0 ≤ mass S := by unfold mass quota; apply prod_nonneg; intros; positivity
  rw [show mass (insert p S)=quota p*mass S from prod_insert outside] at bound
  exact (not_le_of_gt bound) (threshold.trans (mul_le_mul_of_nonneg_right anti positive))

set_option maxRecDepth 16000 in
theorem exclude186 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 186 i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2 ∧ p≠257)
    (ha : 256≤ a) (he : 32≤ e) (ai : a=i+1489)
    (x31 : 31∈X) (ys : ({3,5,7,19,223,607}:Finset ℕ)⊆Y) : False := by
  have uP (p : ℕ) (hp : p∈X∪Y) := And.intro (pr p hp).1 (pr p hp).2.1
  have outside : 257∉X∪Y := fun hp => (pr 257 hp).2.2 rfl
  have caps := source_caps s
  have full := union_balance s
  have rules := buildRules uP outside (s.supp (by decide) : 5∈X∪Y) full
  have n3967 : 3967∉X∪Y := by
    intro hp
    have xpos := (same_side s hp (c:=31) (by decide) (by decide) (by decide) (by decide)).mpr x31
    have sub : ({31,3967}:Finset ℕ)⊆X := insert_subset_iff.mpr ⟨x31,singleton_subset_iff.mpr xpos⟩
    exact (not_le_of_gt (caps.1 _ sub)) (by decide +kernel)
  have has4111 : 4111∈X∪Y := by
    by_contra away
    apply OMA.Weight257Branch10.reject _ uP (by omega) he full
    refine ⟨rules,?_,?_⟩
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact s.supp (by decide) | exact Finset.mem_union_right _ (ys (by decide))
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl <;> assumption
  have x4111 : 4111∈X := by
    apply (mem_union.mp has4111).resolve_right
    intro y4111
    have sub : ({3,5,7,19,223,607,4111}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | exact ys (by decide)
    exact (not_le_of_gt (caps.2 _ sub)) (by decide +kernel)
  have xs : ({31,4111}:Finset ℕ)⊆X := insert_subset_iff.mpr ⟨x31,singleton_subset_iff.mpr x4111⟩
  have inP {p : ℕ} (hp : p∈X) : p∈X∪Y := mem_union_left _ hp
  have rulesX : Rules X := {
    prime := s.xp
    outside := fun h => outside (inP h)
    child := fun {p c} hp => child s.xp s.left hp
    same := fun {p q c} hp hq => rules.same (inP hp) (inP hq)
    square := fun {p c} hp => rules.square (inP hp)
    three := fun {p} hp => rules.three (inP hp)
    light := fun T h => rules.light T (fun _ u => inP (h u)) }
  apply OMA.Weight257Check186.reject
  · refine ⟨rulesX,fun p hp => (pr p (inP hp)).2.1,
      OMA.Weight257Check186.lower_mass ha ai (fun p hp => (s.xp p hp).pos) s.left,?_⟩
    intro T sub
    rw [OMA.Weight257Check186.as_quota (fun p hp => (s.xp p (sub hp)).pos)]
    have lg : (257^186:ℕ).log2=1489 := by decide +kernel
    simpa only [weight,lg,OMA.Weight257Check186.target] using caps.1 T sub
  · exact ⟨xs,fun _ h _ => h⟩
  · intro p hp
    obtain ⟨px,notcore⟩ := mem_sdiff.mp hp
    exact next_floor (s.xp p px).pos (by decide) notcore
      (caps.1 _ (insert_subset_iff.mpr ⟨px,xs⟩)) (by decide +kernel)

end OMA.Weight257.SmallExclusions607

end

section

namespace OMA.Weight257.SmallExclusions607
open Finset OMA.Weight257Strong OMA.Weight257SmallCases OMA.Weight257Bands
open OMA.Weight257QuotaForest

set_option maxRecDepth 16000 in
theorem exclude312 {a e i i' j' : ℕ} {X Y : Finset ℕ} (s : Sources a e i 312 i' j' X Y)
    (pr : ∀p∈X∪Y,p.Prime ∧ p≠2 ∧ p≠257) (he : 32≤ e) (n991 : 991∉X∪Y)
    (xs : ({3,5,19,607}:Finset ℕ)⊆X) (ys : ({7,31,223}:Finset ℕ)⊆Y) : False := by
  have uP (p : ℕ) (hp : p∈X∪Y) := And.intro (pr p hp).1 (pr p hp).2.1
  have outside : 257∉X∪Y := fun hp => (pr 257 hp).2.2 rfl
  have rules := buildRules uP outside (s.supp (by decide) : 5∈X∪Y) (union_balance s)
  have x3 : 3∈X := xs (by decide)
  have x5 : 5∈X := xs (by decide)
  have x19 : 19∈X := xs (by decide)
  have x607 : 607∈X := xs (by decide)
  have y7 : 7∈Y := ys (by decide)
  have y31 : 31∈Y := ys (by decide)
  have y223 : 223∈Y := ys (by decide)
  have n3967y : 3967∉Y := by
    intro y3967
    have sub : ({7,31,223,3967}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  have n4111y : 4111∉Y := by
    intro y4111
    have sub : ({7,31,223,4111}:Finset ℕ)⊆Y := by
      intro p hp
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    exact (not_le_of_gt ((source_caps s).2 _ sub)) (by decide +kernel)
  have n3y := xdis s.dis x3
  have n5y := xdis s.dis x5
  have n19y := xdis s.dis x19
  have n607y := xdis s.dis x607
  have n991y : 991∉Y := fun y => n991 (mem_union_right _ y)
  have win : MassWindow Y (59260415679821/50000000000000) (59260415693619/50000000000000) :=
    on_y s rules (fun h => (uP 2 h).2 rfl) he (by decide +kernel) (by decide +kernel)
  by_cases y8191 : 8191∈Y
  · apply OMA.Weight257QuotaRow312B.reject
    apply pack win 23752 [7,31,223,8191] [3,5,19,607,991,3967,4111]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · decide +kernel
  · apply OMA.Weight257QuotaRow312A.reject
    apply pack win 6091 [7,31,223] [3,5,19,607,991,3967,4111,8191]
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    · intro p hp
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · decide +kernel

end OMA.Weight257.SmallExclusions607

end

section

namespace OMA.Weight257.SmallExclusions607
open Finset OMA.Weight257SmallCases

theorem no_fixed_186_312 {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (da : (257^j:ℕ).log2≤ a) (je : j≤ e) (wm : w∈blocks)
    (uv : Disjoint U V) (off607 : 607∉U∪V) (off991 : 991∉U∪V)
    (pr : ∀p∈U∪V,607≤ p ∧ p.Prime)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (odd : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) :
    (j,w)≠(186,5,31) ∧ (j,w)≠(312,10,607) := by
  obtain ⟨X,Y,xm,ym,dis,_,xp,yp,xb,yb⟩ := restore_exact wm uv off607 pr binary odd
  have rx (p : ℕ) (h : p∈X∪Y) : p.Prime ∧ p≠2 ∧ p≠257 :=
    (mem_union.mp h).elim (xp p) (yp p)
  have supp : OMA.Weight257Bands.fixed⊆X∪Y := by
    have sub : OMA.Weight257Bands.fixed⊆fixed := by decide
    intro p hp
    by_cases hb : p∈picked w
    · exact mem_union_left _ (xm ▸ mem_union_right U hb)
    · exact mem_union_right _ (ym ▸ mem_union_right V (mem_sdiff.mpr ⟨sub hp,hb⟩))
  have n991 : 991∉X∪Y := by
    have sub : picked w⊆fixed := by
      simp only [blocks,mem_insert,mem_singleton] at wm
      rcases wm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    intro h
    rw [xm,ym] at h
    rcases mem_union.mp h with x|y
    · rcases mem_union.mp x with u|b
      · exact off991 (mem_union_left _ u)
      · exact (by decide : 991∉fixed) (sub b)
    · rcases mem_union.mp y with v|c
      · exact off991 (mem_union_right _ v)
      · exact (by decide : 991∉fixed) (mem_sdiff.mp c).1
  have s : Sources a e (a-(257^j:ℕ).log2) j ((257^j:ℕ).log2+1) (e-j) X Y :=
    ⟨fun p hp => (xp p hp).1,fun p hp => (yp p hp).1,dis,supp,xb,yb,by omega,by omega⟩
  constructor
  · intro impossible
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj impossible
    have lg : (257^186:ℕ).log2=1489 := by decide +kernel
    apply exclude186 s rx (by omega) (by omega) (by omega)
    · rw [xm]; exact mem_union_right _ (by decide)
    · rw [ym]
      exact (show ({3,5,7,19,223,607}:Finset ℕ)⊆fixed\picked (5,31) by decide).trans subset_union_right
  · intro impossible
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj impossible
    apply exclude312 s rx (by omega) n991
    · rw [xm]
      exact (show ({3,5,19,607}:Finset ℕ)⊆picked (10,607) by decide).trans subset_union_right
    · rw [ym]
      exact (show ({7,31,223}:Finset ℕ)⊆fixed\picked (10,607) by decide).trans subset_union_right

end OMA.Weight257.SmallExclusions607

end

end

section
/- A single exact source determines every ordinary-prime edge of its own forest. -/
namespace OMA.Weight257Single
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
private theorem ratio {P : Finset ℕ} {U V : ℕ} (prime : ∀p∈P,p.Prime)
    (positive : 0<U) (eq : (U+1)*(∏p∈P,(p+1))=V*(∏p∈P,p)) :
    (∏p∈P,A p)*(((U:ℚ)+1)/(U:ℚ))=(V:ℚ)/(U:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eq
  push_cast at numer
  have prodPos : 0<∏p∈P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (prime p hp).pos
  have up : (U:ℚ)≠0 := by exact_mod_cast positive.ne'
  have factor : (∏p∈P,A p)=(∏p∈P,((p:ℚ)+1))/(∏p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (prime p hp).ne_zero
    unfold A
    field_simp
  rw [factor]
  field_simp [prodPos.ne',up]
  linarith

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem window {P : Finset ℕ} {T i k : ℕ} {lo hi g : ℚ}
    (pr : ∀p∈P,p.Prime) (odd : 2∉P) (off : 257∉P)
    (three : ∀p∈P, ¬3∣p+1 ∨ p=5)
    (bound : 4294967296≤T)
    (eqn : (T+1)*(∏p∈P,(p+1))=2^i*257^k*(∏p∈P,p))
    (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g)
    (sl : lo*(4294967297/4294967296)≤g) (sh : g≤hi) (hiTwo : hi≤2) :
    MassWindow P lo hi := by
  have up : 0<T := by omega
  have uc : (4294967296:ℚ)≤T := by exact_mod_cast bound
  have mult := (ratio pr up eqn).trans scale
  have posU : 0<(T:ℚ) := by positivity
  have facL : 1<((T:ℚ)+1)/(T:ℚ) := by rw [lt_div_iff₀ posU]; linarith
  have facH : ((T:ℚ)+1)/(T:ℚ)≤(4294967297/4294967296:ℚ) := by
    rw [div_le_iff₀ posU]; linarith
  have mass_pos : 0<∏p∈P,A p := prod_pos fun _ _ => by unfold A; positivity
  have lower : lo≤∏p∈P,A p := by
    apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<4294967297/4294967296)).mp
    calc lo*(4294967297/4294967296) ≤ g := sl
       _ = (∏p∈P,A p)*(((T:ℚ)+1)/(T:ℚ)) := mult.symm
       _ ≤ _ := mul_le_mul_of_nonneg_left facH mass_pos.le
  have strict : ∀ S⊆P, (∏p∈S,A p)<hi := by
    intro S hS
    have inclusion : (∏p∈S,A p)≤∏p∈P,A p :=
      prod_le_prod_of_subset_of_one_le hS (fun _ _ => by unfold A; positivity)
        (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine inclusion.trans_lt ((lt_of_lt_of_le ?_ sh))
    rw [←mult]
    simpa using (mul_lt_mul_of_pos_left facL mass_pos)

  have only : ∀ c : ℕ, c.Prime → c ∣ 2^i*257^k → c∈({2,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h | h
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 2)).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)]
  have lifted : (2^0+1)*(T+1)*(∏p∈P,(p+1))=2^(0+1)*(2^i*257^k)*(∏p∈P,p) := by
    calc _ = 2*((T+1)*(∏p∈P,(p+1))) := by ring
         _ = _ := by rw [eqn]; ring
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts (fun p hp => ⟨pr p hp,fun e => odd (e ▸ hp)⟩) only lifted
  exact ⟨⟨pr,off,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simp [h2,h257]) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simp [h2,h257]) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simp [h2,h257]) p hp,
    fun {p} hp h3 => (three p hp).resolve_left (by simpa using h3),
    fun S hS => (strict S hS).trans_le hiTwo⟩,odd,lower,strict⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem dyadic_scale {a d j : ℕ} (da : d≤a) :
    (↑(2^(a-d)*257^j : ℕ):ℚ)/(↑(2^a : ℕ):ℚ)=(257:ℚ)^j/2^d := by
  push_cast
  have den : (2:ℚ)^a=(2:ℚ)^(a-d)*2^d := by rw [←pow_add,Nat.sub_add_cancel da]
  rw [den]
  field_simp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem odd_scale {e j d : ℕ} (je : j≤e) :
    (↑(2^(d+1)*257^(e-j) : ℕ):ℚ)/(↑(257^e : ℕ):ℚ)=(2:ℚ)^(d+1)/257^j := by
  push_cast
  have den : (257:ℚ)^e=(257:ℚ)^(e-j)*257^j := by rw [←pow_add,Nat.sub_add_cancel je]
  rw [den]
  field_simp

end OMA.Weight257Single

end

section
/- Root tail at the first additional Mersenne root, 2147483647. -/
namespace OMA.Weight257SingleHigh
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxRecDepth 16000 in
private def rootDiv : ℕ → ℕ → ℕ
  | 0,1 => 2
  | 0,2 => 2
  | 0,3 => 2
  | 1,1 => 3
  | 1,2 => 7
  | 1,3 => 3
  | 2,1 => 13
  | 2,2 => 3
  | 2,3 => 223
  | 3,1 => 3
  | 3,3 => 3
  | 4,0 => 3
  | 4,2 => 3
  | 4,3 => 11
  | 5,1 => 3
  | 5,3 => 3
  | 6,0 => 3
  | 6,2 => 3
  | 6,3 => 13
  | 7,1 => 3
  | 7,2 => 7
  | 8,0 => 3
  | 8,1 => 11
  | 8,2 => 3
  | 9,0 => 7
  | 9,1 => 3
  | 9,2 => 41
  | 10,0 => 3
  | 10,2 => 3
  | 11,0 => 23
  | 11,1 => 3
  | 11,2 => 743
  | 12,0 => 3
  | 12,1 => 29
  | 12,2 => 3
  | 13,1 => 3
  | 13,2 => 7
  | 14,0 => 3
  | 14,1 => 13
  | 14,2 => 3
  | 15,0 => 7
  | 15,1 => 3
  | 16,0 => 3
  | 17,1 => 3
  | 18,0 => 3
  | 18,1 => 11
  | 19,1 => 3
  | 20,0 => 3
  | 20,1 => 23
  | 21,0 => 7
  | 21,1 => 3
  | 22,0 => 3
  | 22,1 => 239
  | 23,0 => 47
  | 24,0 => 3
  | 25,0 => 31
  | 26,0 => 3
  | 27,0 => 7
  | 28,0 => 3
  | 29,0 => 233
  | 30,0 => 3
  | _, _ => 1
set_option maxRecDepth 3000 in
private theorem finite_roots {q : ℕ} (pr : q.Prime) (odd : q≠2) (sm : q<2147483647)
    (leaf : ∀ c, c.Prime → c≠2 → c∣q+1 → c∈({257}:Finset ℕ)) : q∈OMA.Weight257QuotaForest.smallRoots := by
  obtain ⟨k,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (M:=q+1) (z:=257) (by omega)
    (fun c hc h2 hd => Finset.mem_singleton.mp (leaf c hc h2 hd))
  have kp : 1≤2^k := Nat.one_le_two_pow
  have jp : 1≤257^j := Nat.one_le_pow j 257 (by decide)
  have ksmall : k<33 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<2) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_left (2^k) jp]
  have jsmall : j<4 := by
    by_contra! large
    have w := Nat.pow_le_pow_right (by decide : 0<257) large
    norm_num at w
    nlinarith [Nat.mul_le_mul_right (257^j) kp]
  have valid : ∀ k : Fin 33, ∀ j : Fin 4, let n := 2^k.val*257^j.val-1
      n<2147483647 → n∈OMA.Weight257QuotaForest.smallRoots ∨ n≤1 ∨ n=2 ∨ (1<rootDiv k j ∧ rootDiv k j<n ∧ rootDiv k j∣n) ∨ 3∣n+1 := by decide +kernel
  have val := valid ⟨k,ksmall⟩ ⟨j,jsmall⟩
  have m : 2^k*257^j-1=q := by omega
  dsimp only at val
  rw [m] at val
  obtain yes|low|two|cop|th := val sm
  · exact yes
  · have := pr.two_le; omega
  · exact (odd two).elim
  · obtain ⟨une,lt,div⟩ := cop
    rcases (Nat.dvd_prime pr).mp div with h|h <;> omega
  · have := leaf 3 (by decide) (by decide) th
    norm_num at this

set_option maxRecDepth 16000 in
private theorem leaves {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (β : ℕ→ℚ) (hB : ∀p∈P,A p≤β p ∧ β p≤B p)
    (h4 : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) →
      β c≠B c → A c*β p≤β c) :
    ∃L:Finset ℕ,L⊆P ∧ (∀q∈L,∀c:ℕ,c.Prime→c≠2→c∣q+1→c∈({257}:Finset ℕ)) ∧
      (∏p∈P,A p) ≤ ∏q∈L,β q := by
  classical
  obtain ⟨g, hg⟩ := exists_child ({257}:Finset ℕ)
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    r.child hp ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 (by simpa using ((hg p).2.2.1 h).2.2) (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact r.same hp hp' hc.1 hc.2.1 (by simpa using hc.2.2) (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({257}:Finset ℕ) := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  exact ⟨_,Finset.filter_subset _ _,hleaf,hpath⟩

set_option maxRecDepth 16000 in
theorem cap {P R : Finset ℕ} (pr : ∀p∈P,p.Prime ∧ p≠2) (r : Rules P)
    (w : ℕ→ℚ) (bounds : ∀p∈P,A p≤w p ∧ w p≤B p)
    (steps : ∀ p∈P, ∀ c∈P, c∣p+1 →
      (∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→c≤d) → w c≠B c → A c*w p≤w c)
    (keep : ∀p∈P,p∈OMA.Weight257QuotaForest.smallRoots→p∈R) (ones : ∀p∈R,1≤w p) :
    (∏p∈P,A p) ≤ (∏p∈R,w p)*(2147483647/2147483628) := by
  classical
  obtain ⟨L,sub,leaf,ineq⟩ := leaves pr r w bounds steps
  let U := L.filter (fun p => p<2147483647)
  let V := L.filter (fun p => ¬p<2147483647)
  have vp (p : ℕ) (hp : p∈V) : p∈P := sub (Finset.mem_filter.mp hp).1
  have wpos (p : ℕ) (hp : p∈P) : 0≤w p := by
    apply le_trans _ (bounds p hp).1
    unfold A
    positivity
  have low : ∏p∈U,w p ≤ ∏p∈R,w p := Finset.prod_le_prod_of_subset_of_one_le
    (fun p hp => let v := Finset.mem_filter.mp hp; keep p (sub v.1)
      (finite_roots (pr p (sub v.1)).1 (pr p (sub v.1)).2 v.2 (leaf p v.1)))
    (fun p hp => wpos p (sub (Finset.mem_filter.mp hp).1)) (fun p hp _ => ones p hp)
  have upper : ∏p∈V,w p ≤ (2147483647/2147483628:ℚ) := by
    calc _ ≤ ∏p∈V,OMA.Weight257Roots.beta p := Finset.prod_le_prod
            (fun p hp => wpos p (vp p hp)) (fun p hp => (bounds p (vp p hp)).2)
         _ ≤ _ := by
           have h := OMA.Weight257Roots.combined_threshold V (M:=2147483647) (L:=3) (by decide)
             (by decide) (by decide) (fun p hp => (pr p (vp p hp)).1.two_le)
             (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) (fun p hp => by
               by_cases h : ∃k,p+1=2^k
               · exact Or.inl h
               · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
                   (pr p (vp p hp)).1 (pr p (vp p hp)).2 (leaf p (Finset.mem_filter.mp hp).1) h))
           norm_num at h ⊢
           exact h
  have prodR : 0≤∏p∈R,w p := Finset.prod_nonneg fun p hp => (zero_le_one.trans (ones p hp))
  have sEq : (∏p∈U,w p)*(∏p∈V,w p)=∏p∈L,w p := Finset.prod_filter_mul_prod_filter_not L _ _
  rw [←sEq] at ineq
  exact ineq.trans (mul_le_mul low upper (Finset.prod_nonneg fun p hp => wpos p (vp p hp)) prodR)

end OMA.Weight257SingleHigh

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow391A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (114806055087297/100000000000000) (28701513778507/25000000000000) 14627 [7,223] [16447]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(7,(11479859909/10000000000)),
  (223,(502243871/500000000)),
  (131071,(39062941/39062500)),
  (263167,(1250009027/1250000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  intro hp
  have cap := h.strict ({7,223,1783}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  intro hp
  have cap := h.strict ({3}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.strict ({7,31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  intro hp
  have cap := h.strict ({7,223,4111}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  intro hp
  have cap := h.strict ({7,223,8191}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  exact h.lacks 16447 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*2622 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=584705) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=2622) h [2,223,257] [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6)] [1783] hp edge least
      (by omega : p+1<223*2622) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · exact ((bad1783 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*5 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=655354) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=5) h [2,257] [(1,4),(2,22),(4,6)] [] hp edge least
      (by omega : p+1<131071*5) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=789500) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,214)] [] hp edge least
      (by omega : p+1<263167*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,223,131071,263167] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step223 h hp edge least
      · exact step131071 h hp edge least
      · exact step263167 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow391A

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow391B

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (114806055087297/100000000000000) (28701513778507/25000000000000) 132120 [7,223,16447] [263167]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(7,(717488897/625000000)),
  (223,(5022422279/5000000000)),
  (16447,(2000121903/2000000000)),
  (524287,(312500941/312500000)),
  (528391,(10000020427/10000000000)),
  (1048573,(5000005519/5000000000)),
  (2113567,(10000006233/10000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  intro hp
  have cap := h.strict ({7,223,1783}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad6365311 {P} (h : H P) : 6365311∉P := by
  intro hp
  exact h.r.square (c:=223) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  intro hp
  have cap := h.strict ({3}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.strict ({7,31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  intro hp
  have cap := h.strict ({7,223,4111}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  intro hp
  have cap := h.strict ({7,223,8191}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad131071 {P} (h : H P) : 131071∉P := by
  intro hp
  have cap := h.strict ({7,223,16447,131071}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 16447 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad263167 {P} (h : H P) : 263167∉P := by
  exact h.lacks 263167 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*59714 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=13316221) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=59714) h [2,223,257,16447] [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8192,10),(8224,6),(14272,6),(16384,6),(16447,4),(16448,34),(28544,0),(32768,34),(32894,22),(32896,6),(49729,4),(57088,6),(57311,4)] [1783,6365311] hp edge least
      (by omega : p+1<223*59714) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad1783 h) hp).elim
    · exact ((bad6365311 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*810 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=13322069) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have small := sparse_window (lim:=810) h [2,257,16447] [(1,4),(2,14),(4,6),(8,10),(16,6),(32,34),(64,6),(128,10),(256,6),(257,4),(512,22),(514,6)] [] hp edge least
      (by omega : p+1<16447*810) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2097147) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4) h [2,257] [(1,4),(2,0)] [1048573] hp edge least
      (by omega : p+1<524287*4) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*26 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=13738165) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=26) h [2,257] [(1,4),(2,22),(4,6),(8,58),(16,6)] [] hp edge least
      (by omega : p+1<528391*26) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*13 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=13631448) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have small := sparse_window (lim:=13) h [2,257] [(1,4),(2,10),(4,6),(8,14)] [] hp edge least
      (by omega : p+1<1048573*13) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2113567 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2113567∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2113567≤d) :
    A 2113567*W tbl p ≤ W tbl 2113567 := by
  by_cases far : 2113567*7 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=14794968) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2113567)).trans (by decide +kernel)
  · have small := sparse_window (lim:=7) h [2,257] [(1,4),(2,94),(4,6)] [] hp edge least
      (by omega : p+1<2113567*7) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,16447,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,223,16447,524287,528391,1048573,2113567] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step223 h hp edge least
      · exact step16447 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least
      · exact step2113567 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · exact ((bad131071 h) hp).elim
      · exact ((bad263167 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow391B

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow391C

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (114806055087297/100000000000000) (28701513778507/25000000000000) 265322 [7,223,16447,263167] [524287]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(7,(11479821633/10000000000)),
  (223,(1255605491/1250000000)),
  (16447,(10000608889/10000000000)),
  (263167,(5000019437/5000000000)),
  (528391,(10000019801/10000000000)),
  (2113567,(10000005607/10000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  intro hp
  have cap := h.strict ({7,223,1783}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad6365311 {P} (h : H P) : 6365311∉P := by
  intro hp
  exact h.r.square (c:=223) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad22179133 {P} (h : H P) : 22179133∉P := by
  intro hp
  exact h.r.square (c:=223) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  intro hp
  have cap := h.strict ({3}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.strict ({7,31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  intro hp
  have cap := h.strict ({7,223,4111}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  intro hp
  have cap := h.strict ({7,223,8191}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad131071 {P} (h : H P) : 131071∉P := by
  intro hp
  have cap := h.strict ({7,223,16447,131071}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 16447 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad524287 {P} (h : H P) : 524287∉P := by
  exact h.lacks 524287 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*102528 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=22863743) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=102528) h [2,223,257,16447,263167] [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8192,10),(8224,6),(14272,6),(16384,6),(16447,4),(16448,34),(28544,0),(32768,34),(32894,22),(32896,6),(49729,4),(57088,6),(57311,4),(65536,6),(65788,6),(65792,10),(66049,4),(99458,0)] [1783,6365311,22179133] hp edge least
      (by omega : p+1<223*102528) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl
    · exact ((bad1783 h) hp).elim
    · exact ((bad6365311 h) hp).elim
    · exact ((bad22179133 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*1390 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=22861329) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have small := sparse_window (lim:=1390) h [2,257,16447,263167] [(1,4),(2,14),(4,6),(8,10),(16,6),(32,34),(64,6),(128,10),(256,6),(257,4),(512,22),(514,6),(1024,6),(1028,10)] [] hp edge least
      (by omega : p+1<16447*1390) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*87 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=22895528) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=87) h [2,257,263167] [(1,4),(2,214),(4,6),(8,10),(16,6),(32,14),(64,6)] [] hp edge least
      (by omega : p+1<263167*87) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*44 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=23249203) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=44) h [2,257] [(1,4),(2,22),(4,6),(8,58),(16,6),(32,166)] [] hp edge least
      (by omega : p+1<528391*44) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2113567 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2113567∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2113567≤d) :
    A 2113567*W tbl p ≤ W tbl 2113567 := by
  by_cases far : 2113567*11 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=23249236) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2113567)).trans (by decide +kernel)
  · have small := sparse_window (lim:=11) h [2,257] [(1,4),(2,94),(4,6),(8,10)] [] hp edge least
      (by omega : p+1<2113567*11) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({7,16447,263167,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,223,16447,263167,528391,2113567] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step223 h hp edge least
      · exact step16447 h hp edge least
      · exact step263167 h hp edge least
      · exact step528391 h hp edge least
      · exact step2113567 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · exact ((bad131071 h) hp).elim
      · decide +kernel
      · exact ((bad524287 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow391C

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow391D

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (114806055087297/100000000000000) (28701513778507/25000000000000) 537156 [7,223,16447,263167,524287] []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(7,(5739910659/5000000000)),
  (223,(10044843653/10000000000)),
  (16447,(2000121723/2000000000)),
  (263167,(50000193/50000000)),
  (524287,(2500007303/2500000000)),
  (1048573,(5000005069/5000000000)),
  (2113567,(10000005333/10000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad1783 {P} (h : H P) : 1783∉P := by
  intro hp
  have cap := h.strict ({7,223,1783}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad6365311 {P} (h : H P) : 6365311∉P := by
  intro hp
  exact h.r.square (c:=223) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad22179133 {P} (h : H P) : 22179133∉P := by
  intro hp
  exact h.r.square (c:=223) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  intro hp
  have cap := h.strict ({3}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.strict ({7,31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({7,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 7 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  intro hp
  have cap := h.strict ({7,223,4111}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  intro hp
  have cap := h.strict ({7,223,8191}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad131071 {P} (h : H P) : 131071∉P := by
  intro hp
  have cap := h.strict ({7,223,16447,131071}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 16447 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad528391 {P} (h : H P) : 528391∉P := by
  intro hp
  have cap := h.strict ({7,223,16447,263167,524287,528391}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (h.has 7 (by decide))
    · exact (h.has 223 (by decide))
    · exact (h.has 16447 (by decide))
    · exact (h.has 263167 (by decide))
    · exact (h.has 524287 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step7 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 7∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→7≤d) :
    A 7*W tbl p ≤ W tbl 7 := by
  have eq := h.r.same (c:=7) hp (h.has 223 (by decide)) (by norm_num) (by decide) (by decide) edge (by decide)
  subst p
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step223 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 223∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→223≤d) :
    A 223*W tbl p ≤ W tbl 223 := by
  by_cases far : 223*149234 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=33279181) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 223)).trans (by decide +kernel)
  · have small := sparse_window (lim:=149234) h [2,223,257,16447,263167,524287] [(1,4),(2,10),(4,6),(8,0),(16,6),(32,10),(64,6),(128,34),(223,4),(256,6),(257,4),(446,542),(512,10),(514,6),(892,6),(1024,6),(1028,14),(1784,14),(2048,26),(2056,6),(3568,6),(4096,6),(4112,10),(7136,146),(8192,10),(8224,6),(14272,6),(16384,6),(16447,4),(16448,34),(28544,0),(32768,34),(32894,22),(32896,6),(49729,4),(57088,6),(57311,4),(65536,6),(65788,6),(65792,10),(66049,4),(99458,0),(114176,14),(114622,6),(131072,10),(131576,8506),(131584,6),(132098,278)] [1783,6365311,22179133] hp edge least
      (by omega : p+1<223*149234) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl
    · exact ((bad1783 h) hp).elim
    · exact ((bad6365311 h) hp).elim
    · exact ((bad22179133 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*2023 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=33272280) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have small := sparse_window (lim:=2023) h [2,257,16447,263167,524287] [(1,4),(2,14),(4,6),(8,10),(16,6),(32,34),(64,6),(128,10),(256,6),(257,4),(512,22),(514,6),(1024,6),(1028,10)] [] hp edge least
      (by omega : p+1<16447*2023) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*127 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=33422208) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=127) h [2,257,263167,524287] [(1,4),(2,214),(4,6),(8,10),(16,6),(32,14),(64,6)] [] hp edge least
      (by omega : p+1<263167*127) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2097147) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4) h [2,257,524287] [(1,4),(2,0)] [1048573] hp edge least
      (by omega : p+1<524287*4) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*32 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=33554335) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have small := sparse_window (lim:=32) h [2,257] [(1,4),(2,10),(4,6),(8,14),(16,6)] [] hp edge least
      (by omega : p+1<1048573*32) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2113567 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2113567∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2113567≤d) :
    A 2113567*W tbl p ≤ W tbl 2113567 := by
  by_cases far : 2113567*16 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=33817071) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2113567)).trans (by decide +kernel)
  · have small := sparse_window (lim:=16) h [2,257] [(1,4),(2,94),(4,6),(8,10)] [] hp edge least
      (by omega : p+1<2113567*16) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257SingleHigh.cap (R:=({7,16447,263167,524287,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[7,223,16447,263167,524287,1048573,2113567] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step7 h hp edge least
      · exact step223 h hp edge least
      · exact step16447 h hp edge least
      · exact step263167 h hp edge least
      · exact step524287 h hp edge least
      · exact step1048573 h hp edge least
      · exact step2113567 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · decide +kernel
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · exact ((bad131071 h) hp).elim
      · decide +kernel
      · decide +kernel
      · exact ((bad528391 h) hp).elim
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow391D

end

section
/- The dyadic equation at record (391,8,223) is inconsistent. -/
namespace OMA.Weight257Records
open Finset Weight257QuotaForest Weight257Single

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem no_391 {a : ℕ} {U : Finset ℕ}
    (da : (257^391 : ℕ).log2≤a) (ha : 32≤a)
    (pr : ∀p∈U, 607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (eqn : (2^a+1)*2^8*(∏p∈U,(p+1))=
      2^(a-(257^391 : ℕ).log2)*257^391*223*(∏p∈U,p)) : False := by
  let X := insert 7 (insert 223 U)
  have not7 : 7∉U := fun h => by have := (pr _ h).1; omega
  have not223 : 223∉U := fun h => by have := (pr _ h).1; omega
  have h7 : 7∈X := by simp [X]
  have h223 : 223∈X := by simp [X]
  have fresh : 7∉insert 223 U := by simp [not7]
  have specs (p : ℕ) (h : p∈X) : p.Prime ∧ p≠2 ∧ p≠257 ∧ ¬3∣p+1 := by
    rcases mem_insert.mp h with rfl|h
    · decide
    rcases mem_insert.mp h with rfl|h
    · decide
    obtain ⟨hp,pp,p3⟩ := pr p h
    exact ⟨pp,by omega,by omega,p3⟩
  have source : (2^a+1)*(∏p∈X,(p+1))=2^(a-(257^391:ℕ).log2)*257^391*(∏p∈X,p) := by
    simp only [X, prod_insert fresh,prod_insert not223,Nat.reduceAdd]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<223)
    calc
      _ = ((2^a+1)*2^8*(∏p∈U,(p+1)))*(7*223) := by ring
      _ = _ := by rw [eqn]; generalize (257:ℕ)^391 = z; ring
  have s : MassWindow X (114806055087297/100000000000000) (28701513778507/25000000000000) :=
    window (fun p h => (specs p h).1) (fun h => (specs _ h).2.1 rfl)
      (fun h => (specs _ h).2.2.1 rfl) (fun p h => Or.inl (specs p h).2.2.2)
      (T:=2^a) (Nat.pow_le_pow_right (by decide : 0<2) ha) source (dyadic_scale da)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h1 : 16447∈X
  · by_cases h2 : 263167∈X
    · by_cases h3 : 524287∈X
      · exact Weight257QuotaRow391D.reject (pack s 537156 [7,223,16447,263167,524287] []
          (by intro p mp; simp only [List.mem_cons,List.not_mem_nil,or_false] at mp; rcases mp with rfl|rfl|rfl|rfl|rfl <;> assumption) (by simp) (by decide +kernel))
      · exact Weight257QuotaRow391C.reject (pack s 265322 [7,223,16447,263167] [524287]
          (by intro p mp; simp only [List.mem_cons,List.not_mem_nil,or_false] at mp; rcases mp with rfl|rfl|rfl|rfl <;> assumption) (by simpa using h3) (by decide +kernel))
    · exact Weight257QuotaRow391B.reject (pack s 132120 [7,223,16447] [263167]
        (by intro p mp; simp only [List.mem_cons,List.not_mem_nil,or_false] at mp; rcases mp with rfl|rfl|rfl <;> assumption) (by simpa using h2) (by decide +kernel))
  · exact Weight257QuotaRow391A.reject (pack s 14627 [7,223] [16447]
      (by intro p mp; simp only [List.mem_cons,List.not_mem_nil,or_false] at mp; rcases mp with rfl|rfl <;> assumption) (by simpa using h1) (by decide +kernel))

end OMA.Weight257Records

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow889A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (25003885964153/25000000000000) (1000155438799/1000000000000) 6434 [] [8191]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(16447,(10000659741/10000000000)),
  (131071,(10000130403/10000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  intro hp
  have cap := h.strict ({3}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7 {P} (h : H P) : 7∉P := by
  intro hp
  have cap := h.strict ({7}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.strict ({31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  intro hp
  have cap := h.strict ({4111}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  exact h.lacks 8191 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*24 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=394727) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have small := sparse_window (lim:=24) h [2,257] [(1,4),(2,14),(4,6),(8,10),(16,6)] [] hp edge least
      (by omega : p+1<16447*24) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=393212) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,22)] [] hp edge least
      (by omega : p+1<131071*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[16447,131071] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl
      · exact step16447 h hp edge least
      · exact step131071 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · exact ((bad7 h) hp).elim
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow889A

end

section
/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow889B

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (25003885964153/25000000000000) (1000155438799/1000000000000) 29986 [8191] []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(8191,(10001285143/10000000000)),
  (131071,(5000042867/5000000000)),
  (262111,(5000032141/5000000000)),
  (263167,(5000022527/5000000000)),
  (524221,(1000002613/1000000000)),
  (524287,(2000007133/2000000000)),
  (528391,(500001299/500000000)),
  (1048573,(10000016591/10000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16381 {P} (h : H P) : 16381∉P := by
  intro hp
  have cap := h.strict ({8191,16381}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  intro hp
  have cap := h.strict ({3}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7 {P} (h : H P) : 7∉P := by
  intro hp
  have cap := h.strict ({7}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad31 {P} (h : H P) : 31∉P := by
  intro hp
  have cap := h.strict ({31}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  intro hp
  have cap := h.strict ({4111}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_singleton] at hy
    rcases hy with rfl
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  intro hp
  have cap := h.strict ({8191,16447}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 8191 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step8191 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 8191∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→8191≤d) :
    A 8191*W tbl p ≤ W tbl 8191 := by
  by_cases far : 8191*38 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=311257) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 8191)).trans (by decide +kernel)
  · have small := sparse_window (lim:=38) h [2,257,8191] [(1,4),(2,0),(4,6),(8,14),(16,6),(32,0)] [16381,262111] hp edge least
      (by omega : p+1<8191*38) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl
    · exact ((bad16381 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*17 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2228206) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=17) h [2,257] [(1,4),(2,22),(4,6),(8,26),(16,6)] [] hp edge least
      (by omega : p+1<131071*17) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step262111 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 262111∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→262111≤d) :
    A 262111*W tbl p ≤ W tbl 262111 := by
  by_cases far : 262111*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=786332) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 262111)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,0)] [524221] hp edge least
      (by omega : p+1<262111*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*11 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2894836) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=11) h [2,257] [(1,4),(2,214),(4,6),(8,10)] [] hp edge least
      (by omega : p+1<263167*11) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524221 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524221∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524221≤d) :
    A 524221*W tbl p ≤ W tbl 524221 := by
  by_cases far : 524221*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3145325) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524221)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,34),(4,6)] [] hp edge least
      (by omega : p+1<524221*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=1572860) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,0)] [1048573] hp edge least
      (by omega : p+1<524287*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*6 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3170345) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=6) h [2,257] [(1,4),(2,22),(4,6)] [] hp edge least
      (by omega : p+1<528391*6) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*3 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=3145718) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3) h [2,257] [(1,4),(2,10)] [] hp edge least
      (by omega : p+1<1048573*3) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({8191,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[8191,131071,262111,263167,524221,524287,528391,1048573] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step8191 h hp edge least
      · exact step131071 h hp edge least
      · exact step262111 h hp edge least
      · exact step263167 h hp edge least
      · exact step524221 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · exact ((bad7 h) hp).elim
      · exact ((bad31 h) hp).elim
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · decide +kernel
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow889B

end

section
/- The dyadic equation at record (889,0,1) is already inconsistent on its own. -/
namespace OMA.Weight257Records
open Finset Weight257QuotaForest Weight257Single

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem no_889 {a : ℕ} {U : Finset ℕ}
    (da : (257^889 : ℕ).log2≤a) (ha : 32≤a)
    (pr : ∀p∈U, 607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (eqn : (2^a+1)*(∏p∈U,(p+1))=2^(a-(257^889 : ℕ).log2)*257^889*(∏p∈U,p)) :
    False := by
  have s : MassWindow U (25003885964153/25000000000000) (1000155438799/1000000000000) :=
    window (fun p h => (pr p h).2.1) (fun h => by have := (pr _ h).1; omega)
      (fun h => by have := (pr _ h).1; omega) (fun p h => Or.inl (pr p h).2.2)
      (T:=2^a) (Nat.pow_le_pow_right (by decide : 0<2) ha) eqn (dyadic_scale da)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  by_cases h : 8191∈U
  · exact Weight257QuotaRow889B.reject (pack s 29986 [8191] []
      (by simpa using h) (by simp) (by decide +kernel))
  · exact Weight257QuotaRow889A.reject (pack s 6434 [] [8191]
      (by simp) (by simpa using h) (by decide +kernel))

end OMA.Weight257Records

end

section
/- The companion with j=703 and record (18,607*223) in the registered #53043.H3 is impossible. -/

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow703A

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (5161784857163/5000000000000) (51617848583649/50000000000000) 10437 [31] [3,5,7,19,223,607,991,16447]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(31,(2064556787/2000000000)),
  (63487,(10000196937/10000000000)),
  (131071,(10000118103/10000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  have cap := h.strict ({31,61}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad991 {P} (h : H P) : 991∉P := by
  exact h.lacks 991 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3967 {P} (h : H P) : 3967∉P := by
  intro hp
  have cap := h.strict ({31,3967}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7687 {P} (h : H P) : 7687∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad59581 {P} (h : H P) : 59581∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7 {P} (h : H P) : 7∉P := by
  exact h.lacks 7 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  intro hp
  have cap := h.strict ({31,4111}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  intro hp
  have cap := h.strict ({31,8191}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad16447 {P} (h : H P) : 16447∉P := by
  exact h.lacks 16447 (by decide)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  by_cases far : 31*3277 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=101586) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 31)).trans (by decide +kernel)
  · have small := sparse_window (lim:=3277) h [2,31,257] [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(248,0),(256,6),(257,4),(496,6),(512,118),(514,6),(961,4),(992,14),(1024,6),(1028,22),(1922,0),(1984,6),(2048,0),(2056,6)] [61,991,3967,7687,59581,63487] hp edge least
      (by omega : p+1<31*3277) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad61 h) hp).elim
    · exact ((bad991 h) hp).elim
    · exact ((bad3967 h) hp).elim
    · exact ((bad7687 h) hp).elim
    · exact ((bad59581 h) hp).elim
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step63487 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 63487∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→63487≤d) :
    A 63487*W tbl p ≤ W tbl 63487 := by
  by_cases far : 63487*8 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=507895) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 63487)).trans (by decide +kernel)
  · have small := sparse_window (lim:=8) h [2,257] [(1,4),(2,14),(4,6)] [] hp edge least
      (by omega : p+1<63487*8) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=524283) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4) h [2,257] [(1,4),(2,22)] [] hp edge least
      (by omega : p+1<131071*4) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({31,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[31,63487,131071] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl
      · exact step31 h hp edge least
      · exact step63487 h hp edge least
      · exact step131071 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · exact ((bad7 h) hp).elim
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · exact ((bad16447 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow703A

/- One disjoint branch of the finite 257-support certificate.
All tables are checked by the Lean kernel. -/
open Finset OMA.Weight257Strong OMA.Weight257QuotaForest
namespace OMA.Weight257QuotaRow703B

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev H (P : Finset ℕ) := KnownRange P (5161784857163/5000000000000) (51617848583649/50000000000000) 28561 [31,16447] [3,5,7,19,223,607,991]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private def tbl : List (ℕ×ℚ) := [(31,(10322744669/10000000000)),
  (16447,(10000609399/10000000000)),
  (63487,(5000079449/5000000000)),
  (131071,(156251251/156250000)),
  (263167,(1250004923/1250000000)),
  (524287,(2500007499/2500000000)),
  (528391,(10000020311/10000000000)),
  (1048573,(5000005461/5000000000)),
  (2113567,(10000006117/10000000000)),
  (4194271,(10000003769/10000000000))]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem rows : tbl.all (fun x => decide (A x.1≤x.2 ∧ x.2≤B x.1))=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad61 {P} (h : H P) : 61∉P := by
  intro hp
  have cap := h.strict ({31,61}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad991 {P} (h : H P) : 991∉P := by
  exact h.lacks 991 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3967 {P} (h : H P) : 3967∉P := by
  intro hp
  have cap := h.strict ({31,3967}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7687 {P} (h : H P) : 7687∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad59581 {P} (h : H P) : 59581∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad123007 {P} (h : H P) : 123007∉P := by
  intro hp
  exact h.r.square (c:=31) hp (by norm_num) (by decide) (by decide) (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad3 {P} (h : H P) : 3∉P := by
  exact h.lacks 3 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad7 {P} (h : H P) : 7∉P := by
  exact h.lacks 7 (by decide)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad127 {P} (h : H P) : 127∉P := by
  intro hp
  have cap := h.strict ({31,127}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad4111 {P} (h : H P) : 4111∉P := by
  intro hp
  have cap := h.strict ({31,4111}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem bad8191 {P} (h : H P) : 8191∉P := by
  intro hp
  have cap := h.strict ({31,8191}:Finset ℕ) (by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact (h.has 31 (by decide))
    · exact hp)
  exact (not_le_of_gt cap) (by decide +kernel)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step31 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 31∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→31≤d) :
    A 31*W tbl p ≤ W tbl 31 := by
  by_cases far : 31*4061 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=125890) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 31)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4061) h [2,31,257,16447] [(1,4),(2,0),(4,6),(8,26),(16,6),(31,4),(32,0),(62,34),(64,6),(124,6),(128,0),(248,0),(256,6),(257,4),(496,6),(512,118),(514,6),(961,4),(992,14),(1024,6),(1028,22),(1922,0),(1984,6),(2048,0),(2056,6),(3844,6),(3968,0)] [61,991,3967,7687,59581,63487,123007] hp edge least
      (by omega : p+1<31*4061) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ((bad61 h) hp).elim
    · exact ((bad991 h) hp).elim
    · exact ((bad3967 h) hp).elim
    · exact ((bad7687 h) hp).elim
    · exact ((bad59581 h) hp).elim
    · decide +kernel
    · exact ((bad123007 h) hp).elim
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step16447 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 16447∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→16447≤d) :
    A 16447*W tbl p ≤ W tbl 16447 := by
  by_cases far : 16447*878 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=14440465) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 16447)).trans (by decide +kernel)
  · have small := sparse_window (lim:=878) h [2,257,16447] [(1,4),(2,14),(4,6),(8,10),(16,6),(32,34),(64,6),(128,10),(256,6),(257,4),(512,22),(514,6)] [] hp edge least
      (by omega : p+1<16447*878) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step63487 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 63487∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→63487≤d) :
    A 63487*W tbl p ≤ W tbl 63487 := by
  by_cases far : 63487*228 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=14475035) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 63487)).trans (by decide +kernel)
  · have small := sparse_window (lim:=228) h [2,257] [(1,4),(2,14),(4,6),(8,10),(16,6),(32,2102),(64,6),(128,10)] [] hp edge least
      (by omega : p+1<63487*228) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step131071 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 131071∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→131071≤d) :
    A 131071*W tbl p ≤ W tbl 131071 := by
  by_cases far : 131071*41 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=5373910) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 131071)).trans (by decide +kernel)
  · have small := sparse_window (lim:=41) h [2,257] [(1,4),(2,22),(4,6),(8,26),(16,6),(32,0)] [4194271] hp edge least
      (by omega : p+1<131071*41) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step263167 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 263167∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→263167≤d) :
    A 263167*W tbl p ≤ W tbl 263167 := by
  by_cases far : 263167*55 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=14474184) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 263167)).trans (by decide +kernel)
  · have small := sparse_window (lim:=55) h [2,257] [(1,4),(2,214),(4,6),(8,10),(16,6),(32,14)] [] hp edge least
      (by omega : p+1<263167*55) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step524287 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 524287∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→524287≤d) :
    A 524287*W tbl p ≤ W tbl 524287 := by
  by_cases far : 524287*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=2097147) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 524287)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4) h [2,257] [(1,4),(2,0)] [1048573] hp edge least
      (by omega : p+1<524287*4) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with rfl
    · decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step528391 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 528391∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→528391≤d) :
    A 528391*W tbl p ≤ W tbl 528391 := by
  by_cases far : 528391*28 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=14794947) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 528391)).trans (by decide +kernel)
  · have small := sparse_window (lim:=28) h [2,257] [(1,4),(2,22),(4,6),(8,58),(16,6)] [] hp edge least
      (by omega : p+1<528391*28) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step1048573 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 1048573∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→1048573≤d) :
    A 1048573*W tbl p ≤ W tbl 1048573 := by
  by_cases far : 1048573*14 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=14680021) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 1048573)).trans (by decide +kernel)
  · have small := sparse_window (lim:=14) h [2,257] [(1,4),(2,10),(4,6),(8,14)] [] hp edge least
      (by omega : p+1<1048573*14) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step2113567 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 2113567∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→2113567≤d) :
    A 2113567*W tbl p ≤ W tbl 2113567 := by
  by_cases far : 2113567*7 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=14794968) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 2113567)).trans (by decide +kernel)
  · have small := sparse_window (lim:=7) h [2,257] [(1,4),(2,94),(4,6)] [] hp edge least
      (by omega : p+1<2113567*7) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem step4194271 {P : Finset ℕ} (h : H P) {p : ℕ} (hp : p∈P)
    (edge : 4194271∣p+1) (least : ∀d : ℕ,d.Prime→d≠2→d∉({257}:Finset ℕ)→d∣p+1→4194271≤d) :
    A 4194271*W tbl p ≤ W tbl 4194271 := by
  by_cases far : 4194271*4 ≤ p+1
  · have bound := (W_bounds rows (h.r.prime p hp).two_le).2.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (a:=16777083) (by decide) (by omega))
    exact (mul_le_mul_of_nonneg_left bound (by unfold A; positivity : 0≤A 4194271)).trans (by decide +kernel)
  · have small := sparse_window (lim:=4) h [2,257] [(1,4),(2,14)] [] hp edge least
      (by omega : p+1<4194271*4) (by norm_num) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    simp at small
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reject {P : Finset ℕ} (h : H P) : False := by
  have final := OMA.Weight257QuotaForest.cap (R:=({31,16447,131071,263167,524287,528391,2113567,16842751}:Finset ℕ)) (fun p hp => ⟨h.r.prime p hp,fun eq => h.odd (eq ▸ hp)⟩) h.r (W tbl) (fun p hp => W_bounds rows (h.r.prime p hp).two_le)
    (fun p hp c hc edge least special => by
      have key := W_key special
      change c∈[31,16447,63487,131071,263167,524287,528391,1048573,2113567,4194271] at key
      simp only [List.mem_cons,List.not_mem_nil,or_false] at key
      rcases key with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact step31 h hp edge least
      · exact step16447 h hp edge least
      · exact step63487 h hp edge least
      · exact step131071 h hp edge least
      · exact step263167 h hp edge least
      · exact step524287 h hp edge least
      · exact step528391 h hp edge least
      · exact step1048573 h hp edge least
      · exact step2113567 h hp edge least
      · exact step4194271 h hp edge least)
    (fun p hp hx => by
      simp only [OMA.Weight257QuotaForest.smallRoots,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ((bad3 h) hp).elim
      · exact ((bad7 h) hp).elim
      · decide +kernel
      · exact ((bad127 h) hp).elim
      · exact ((bad4111 h) hp).elim
      · exact ((bad8191 h) hp).elim
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel)
    (by decide +kernel)
  exact (not_lt_of_ge (h.lower.trans final)) (by decide +kernel)
end OMA.Weight257QuotaRow703B

/- The 703 companion with fixed block 607 times 223 cannot occur. -/
namespace OMA.Weight257No703
open Finset OMA.Weight257QuotaForest OMA.Weight257Strong

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev lo : ℚ := 5161784857163/5000000000000
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private abbrev hi : ℚ := 51617848583649/50000000000000

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem rows {Y : Finset ℕ} (window : MassWindow Y lo hi) (h31 : 31∈Y)
    (off : ∀p∈([3,5,7,19,223,607,991]:List ℕ),p∉Y) : False := by
  by_cases close : 16447∈Y
  · apply OMA.Weight257QuotaRow703B.reject
    apply pack window 28561 [31,16447] [3,5,7,19,223,607,991] _ off (by decide +kernel)
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl
    · exact h31
    · exact close
  · apply OMA.Weight257QuotaRow703A.reject
    apply pack window 10437 [31] [3,5,7,19,223,607,991,16447] _ _ (by decide +kernel)
    · intro p hp
      simpa using (List.mem_singleton.mp hp) ▸ h31
    · intro p m
      by_cases e : p=16447
      · exact e ▸ close
      · apply off p
        simp only [List.mem_cons,List.not_mem_nil,or_false] at m ⊢
        tauto

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {e : ℕ} {V : Finset ℕ} (je : 703≤e)
    (p607 : 607∉V) (p991 : 991∉V) (pr : ∀p∈V,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (257^e+1)*2^(23-18)*(∏r∈V,(r+1))=
      2^((257^703:ℕ).log2+1)*257^(e-703)*(4196191/(607*223))*(∏r∈V,r)) : False := by
  let Y := insert 31 V
  have fresh : 31∉V := fun m => by have := (pr 31 m).1;omega
  have h31 : 31∈Y := mem_insert_self _ _
  have outside : ∀p∈([3,5,7,19,223,607,991]:List ℕ), p∉Y := by
    intro p hp m
    obtain sh|old := mem_insert.mp m
    · subst p;exact (by decide : 31∉([3,5,7,19,223,607,991]:List ℕ)) hp
    · have high := (pr p old).1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | exact p607 old | exact p991 old
  have primes : ∀p∈Y,p.Prime := by
    intro p m
    rcases mem_insert.mp m with rfl|old
    · decide
    · exact (pr p old).2.1
  have absent {p : ℕ} (little : p<607) (n31 : p≠31) : p∉Y := by
    intro m
    rcases mem_insert.mp m with e|v
    · exact n31 e
    · exact (Nat.not_lt_of_ge (pr p v).1) little
  have three : ∀p∈Y,¬3∣p+1 ∨ p=5 := by
    intro p m
    rcases mem_insert.mp m with rfl|v
    · exact .inl (by decide)
    · exact .inl (pr p v).2.2
  have eq : (257^e+1)*(∏p∈Y,(p+1))=2^((257^703:ℕ).log2+1)*257^(e-703)*(∏p∈Y,p) := by
    dsimp only [Y]
    rw [prod_insert fresh,prod_insert fresh]
    change (257^e+1)*32*(∏r∈V,(r+1))=2^((257^703:ℕ).log2+1)*257^(e-703)*31*(∏r∈V,r) at bal
    calc _ = (257^e+1)*32*(∏r∈V,(r+1)) := by ring
         _ = _ := bal
         _ = _ := by ring
  let g : ℚ := (2:ℚ)^((257^703:ℕ).log2+1)/257^703
  have scale : ((2^((257^703:ℕ).log2+1)*257^(e-703):ℕ):ℚ)/(257^e:ℕ)=g :=
    OMA.Weight257Single.odd_scale (j:=703) (d:=(257^703:ℕ).log2) je
  have bound : 4294967296≤(257:ℕ)^e :=
    (by decide : 4294967296≤(257:ℕ)^4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  apply rows _ h31 outside
  exact OMA.Weight257Single.window primes (absent (by decide) (by decide)) (absent (by decide) (by decide))
    three bound eq scale (by decide +kernel) (by decide +kernel) (by decide +kernel)

/- Restrict the literal union hypotheses in the accepted H3 to the companion side. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem original {j e : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ} (j703 : j=703) (record : w=(18,607*223))
    (je : j≤e) (no607 : 607∉U∪V) (no991 : 991∉U∪V)
    (pr : ∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1)
    (bal : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) : False := by
  subst j w
  exact reject je (fun m => no607 (mem_union_right _ m)) (fun m => no991 (mem_union_right _ m))
    (fun p m => by obtain ⟨big,pp,nt,_,_⟩ := pr p (mem_union_right _ m);exact ⟨big,pp,nt⟩) bal

end OMA.Weight257No703

end

section
/- # A finite obstruction for the 577 companion index -/

namespace OMA.Weight257Check577
open Finset Weight257Window

def target : ℚ := (2:ℚ)^((257^577:ℕ).log2+1)/257^577
def need : ℚ := target*((2:ℚ)^64/(2^64+1))

private def floorMass : ℚ := 33744096245552803243213/20000000000000000000000
private def ceilMass : ℚ := 843602406138820081126057/500000000000000000000000

private noncomputable def part9 : Tree := (Tree.step 8864946716672 80211635869595 5 [3,7,3,6011,3,11,3,23,3,3,57649,3,27779,7,3,0,3,3,29,3,498101,5,3,0,5,3,4159,3,3,7,3,5,3,3,5,3,3,5,3,79,5,3,7,3,0,3,5,3,11,0,3,1301] [(17729893433341,(Tree.step 17729893433342 91385600556275 5 [7,3,3,11,3,23,3,57649,3,27779,3,0,3,29,3,498101,3,0,3,4159,3,7,3,5,3,5,3,5,3,79,3,7,3,0,3,5,3,11,61,3] [(20937831349243,(Tree.step 20937831349244 103607399087102 5 [7,3,3,11,23,3,3,27779,0,3,3,498101,3,0,4159,3,3,5,3,5,3,3,79,3,11,61,3,5,3] [(35737357524991,(Tree.step 35737357524992 118492257652919 5 [3,11,3,27779,3,3,498101,0,3,5,3,3,79,11,3,5,3,6697837] [(70919540178943,(Tree.step 70919540178944 123795791399592 5 [3,27779,3,498101,79,3,3,6697837] []))])),(70919540178943,(Tree.step 70919540178944 107866416210582 5 [3,27779,3,498101,79,3,3] []))])),(35737357524991,(Tree.step 35737357524992 103476857784133 5 [3,11,3,27779,3,3,498101,0,3,5,3,3,79,7,3,3,5,11,3,6697837] [(70919540178943,(Tree.step 70919540178944 107498612434773 5 [3,27779,3,498101,79,3,5,3,6697837] []))])),(70919540178943,(Tree.step 70919540178944 94683083265399 5 [3,27779,3,498101,79,3,5,3] []))])),(20937831349243,(Tree.step 20937831349244 89475878562950 5 [7,3,3,11,23,3,3,27779,0,3,3,498101,3,0,4159,3,3,5,3,5,3,3,79,3,11,3,1301,5,3] [(35737357524991,(Tree.step 35737357524992 101157515156043 5 [3,11,3,27779,3,3,498101,0,3,5,3,3,79,11,1301,5,3,6697837] [(70919540178943,(Tree.step 70919540178944 104997656782830 5 [3,27779,3,498101,79,1301,3,6697837] []))])),(70919540178943,(Tree.step 70919540178944 92634601799601 5 [3,27779,3,498101,79,1301,3] []))])),(35737357524991,(Tree.step 35737357524992 90007383727465 5 [3,11,3,27779,3,3,498101,0,3,5,3,3,79,7,3,3,5,11,1301,6697837] [(70919540178943,(Tree.step 70919540178944 93034950648857 5 [3,27779,3,498101,79,3,5,1301,6697837] []))])),(70919540178943,(Tree.step 70919540178944 82740874732758 5 [3,27779,3,498101,79,1301] []))])

private noncomputable def part29 : Tree := (Tree.step 8864946716672 64399568491300 5 [3,7,6011,3,3,23,3,57649,3,7,3,0,3,29,3,5,3,5,3,4159,3,7,3,3,5,3,5,3,5,3,7,3,0,3,3,5,3,0,3] [(17729893433341,(Tree.step 17729893433342 71409810099844 5 [7,3,3,11,3,23,3,57649,3,27779,3,0,29,3,3,0,3,4159,3,7,3,5,3,5,3,79,3,7,0,3,5,3,3,11,61,3] [(20937831349243,(Tree.step 20937831349244 78660533616914 5 [7,3,3,11,23,3,3,27779,0,3,3,498101,3,0,4159,3,3,5,3,5,3,3,79,5,3,3,11,61,3,5] [(35737357524991,(Tree.step 35737357524992 88156764523909 5 [3,11,3,27779,3,3,498101,0,3,5,3,3,79,3,11,3,5,3,6697837] [(70919540178943,(Tree.step 70919540178944 91059105989266 5 [3,27779,3,498101,79,3,3,6697837] []))])),(70919540178943,(Tree.step 70919540178944 81091417101344 5 [3,27779,3,498101,79,3] []))])),(35737357524991,(Tree.step 35737357524992 79566802497851 5 [3,11,3,27779,3,3,498101,0,3,5,3,3,79,7,3,3,11,3,6697837] [(70919540178943,(Tree.step 70919540178944 81923533771379 5 [3,27779,3,498101,79,3,6697837] []))])),(70919540178943,(Tree.step 70919540178944 73407512307683 5 [3,27779,3,498101,79,3] []))])),(20937831349243,(Tree.step 20937831349244 70238373649878 5 [7,3,23,3,0,3,3,4159,3,5,3,5,3,3,5] [(35737357524991,(Tree.step 35737357524992 78188332301259 5 [3,11,3,27779,3,3,498101,0,3,5,3,3,79,3,11,1301,5,6697837] [(70919540178943,(Tree.step 70919540178944 80462944442299 5 [3,27779,3,498101,79,1301,6697837] []))]))])),(35737357524991,(Tree.step 35737357524992 71355897175872 5 [3,11,3,27779,3,0,3,3,79,7,3,3,11,1301] [(70919540178943,(Tree.step 70919540178944 73245543642016 5 [3,27779,3,498101,79,1301,6697837] []))]))])

private noncomputable def part7 : Tree := (Tree.step 1454880020107 50920804719871 5 [13367,3,431,3,7,3,459373,3,6011,3,7,3,0,3,23,3,13,3,57649,3,2399,3,7,3,0,3,67,3,29,3,3,7,3,5,3,17,3,5,3,4159,3,5,3,7,3,5,3,509,3,5,3,5,3,11,3,5,3,7,3,0,3,5,3,0,3,5,3] [(8829374758783,(Tree.step 8829374758784 60966736138311 5 [3,7,3,6011,3,0,3,23,3,57649,3,7,3,0,3,29,3,3,5,3,5,3,4159,3,7,3,509,3,5,3,5,3,5,3,7,3,0,3,5,3] [(8864946716671,part9),(20937831349243,(Tree.step 20937831349244 66499075486880 5 [7,3,23,3,0,3,3,4159,3,5,3,3,5] [(35737357524991,(Tree.step 35737357524992 74246322081257 5 [3,11,3,27779,3,3,498101,0,3,5,3,3,79,11,5,6697837] [(70919540178943,(Tree.step 70919540178944 76408282545974 5 [3,27779,3,498101,79,6697837] []))]))])),(35737357524991,(Tree.step 35737357524992 67752957591507 5 [3,7,3] []))])),(8864946716671,part29),(20937831349243,(Tree.step 20937831349244 54723291644077 5 [7,3,23,3,0,3,3,4159,3,5,3,5,3,5] [(35737357524991,(Tree.step 35737357524992 60497107734741 5 [3,5] []))])),(35737357524991,(Tree.step 35737357524992 56115027070890 5 [3,7,3] []))])

private noncomputable def part6 : Tree := (Tree.step 65857043615 2304996534753 5 [3,223,3,7,3,13367,11,3,82549,3,1511,3,3,97,3,65537,3,7,241,3,11,3,23,3,3,7,3,0,3,2399,3,5,3,29,3,5,3,3,0,3,5,3,17,5,3,17,3,0,3,5,3,7,3,3,5,3,179,3,5,3,5,3,7,3,5,3,173,3,5,3] [(68979490303,part7),(139055800063,(Tree.step 139055800064 4378805786634 5 [3,7,3,13367,82549,3,1511,3,3,65537,3,7,3,11,3,23,3,7,3,0,3,2399,3,5,3,7,3,3,179,3,5,3,7,3,5,173,3,5,3,11,5,3,17,3] [(558396211327,(Tree.step 558396211328 5965621446131 5 [3,13367,3,1511,3,459373,3,7,3,23,3,13,3,2399,3,3,67,7,3,5,3,5,3,3,5,3,5,3,11,3,17,3,5,421,3,5] []))])),(558396211327,(Tree.step 558396211328 2762521378038 5 [3,13367,1511,3,3,7,23,3,3,2399,3,5,3,3,17,17,3,7,3,3,5,3,5,5,3,11,421,3] []))])

private noncomputable def part5 : Tree := (Tree.step 17314216958 482249072299 4 [31,3,223,3,3,11,3,82549,3,7,3,97,3,8353,3,241,3,11,3,23,3,7,3,0,3,5,3,11,3,5,3,0,3,5,3,19,3,5,3,7,3,5,3,17,3,5,3,29,3,5,3,0,3,5,3,11,3,157,3,3,0,3,5,3,5,3,101,3,419,3,5,3] [(20367540223,part6),(68979490303,(Tree.step 68979490304 622676608958 4 [223,3,7,11,3,82549,3,3,97,3,65537,241,3,11,3,3,7,3,0,5,3,11,3,0,3,19,3,5,3,5,3,5,3,29,3,3,0,3,5,5,3,3,157,3,3,5,3,7,5,3,19] [(139055800063,(Tree.step 139055800064 727806914580 4 [3,7,82549,3,3,65537,3,11,3,7,3,0,3,11,3,0,3,5,3,5,3,5,3,1237,3,7,3,19,5,3] [(163576807423,(Tree.step 163576807424 849771884738 4 [3,7,82549,3,3,65537,11,3,3,0,3,7,3,19,5,3,5,3] [(558396211327,(Tree.step 558396211328 951295530741 4 [3] []))])),(558396211327,(Tree.step 558396211328 808766608516 4 [3,5,3,1237] []))])),(163576807423,(Tree.step 163576807424 709841253975 4 [3,7,82549,3,3,65537,11,3,3,0,29,3,3,5,5,3,3,7,3,19,5,3] [(558396211327,(Tree.step 558396211328 787948812462 4 [3] []))])),(558396211327,(Tree.step 558396211328 687582664489 4 [3,5,3,1237,53,3] []))])),(139055800063,(Tree.step 139055800064 542994883535 4 [3,82549,3,3,11,7,3,3,11,0,3,3,5,5,3,5,3,101,3,3,5] [(163576807423,(Tree.step 163576807424 608112122350 4 [3,7,82549,3,3,65537,11,3,3,0,5,3,3,179,3,7,5,3,5] [(558396211327,(Tree.step 558396211328 670914461013 4 [3] []))]))])),(163576807423,(Tree.step 163576807424 532931752859 4 [3,82549,3,11,3,29,3,5,5,3,3,5] []))])

private noncomputable def part69 : Tree := (Tree.step 68979490304 530428213106 4 [223,3,11,3,82549,3,97,3,241,3,11,3,7,3,3,11,3,7,3,1511,3,0,5,3,29,3,0,3,5,3,173,3,5,3] [(139055800063,(Tree.step 139055800064 604854573711 4 [3,7,82549,3,3,65537,3,11,3,7,3,0,11,3,3,1151,0,3,173,3,3,19,5,3] [(277027471327,(Tree.step 277027471328 650683108234 4 [7,3,3,65537,11,3,3,0,3,19,5,3,0] [(554054942653,(Tree.step 554054942654 676304166750 4 [65537,3,0,5,3] [(558396211327,(Tree.step 558396211328 749207874255 4 [5] []))])),(558396211327,(Tree.step 558396211328 719716368972 4 [5] []))])),(558396211327,(Tree.step 558396211328 667190364296 4 [5] []))])),(277027471327,(Tree.step 277027471328 565346831050 4 [7,3,3,65537,11,3,3,0,29,3,3,5,5,3,3,19,0] [(554054942653,(Tree.step 554054942654 584588864865 4 [65537,3,0,3,5,3] [(558396211327,(Tree.step 558396211328 644054772480 4 [] []))])),(558396211327,(Tree.step 558396211328 622139649627 4 [] []))]))])

private noncomputable def part61 : Tree := (Tree.step 20367540224 425004468670 4 [31,3,223,3,3,11,3,82549,7,3,97,3,3,241,3,11,23,3,7,3,3,0,3,11,37,3,7,3,3,1511,3,0,3,5,3,29,5,3,0,3,5,3,0,3,5,3,5,3,5,3,173,3] [(68718952447,(Tree.step 68718952448 530927527963 4 [3,223,3,11,3,82549,3,97,3,241,3,11,3,7,3,5,3,29,3,0,3,5,0,3,5,3,5,3,3,173,3,31,3] [(68979490303,(Tree.step 68979490304 706289982327 4 [223,3,7,11,3,82549,3,3,97,3,65537,241,3,11,3,3,7,3,0,5,3,29,3,3,0,3,5,5,3,3,173,3,5,31,3,5,5,3,19] [(139055800063,(Tree.step 139055800064 844687504295 4 [3,7,82549,3,3,65537,3,11,3,7,3,0,173,3,5,3,5,3,19,5,3] [(558396211327,(Tree.step 558396211328 945311719786 4 [5] []))])),(558396211327,(Tree.step 558396211328 783839091929 4 [5] []))])),(139055800063,(Tree.step 139055800064 605503926279 4 [3,7,82549,3,3,65537,3,11,3,7,3,0,5,3,3,179,173,3,3,5,5,3] [(558396211327,(Tree.step 558396211328 667932601623 4 [5] []))]))])),(68979490303,part69),(139055800063,(Tree.step 139055800064 471489689031 4 [3,82549,3,3,11,7,3,11,3,0,5,3,173,3,5] [(277027471327,(Tree.step 277027471328 498879119047 4 [3,11,3,3,5] []))])),(277027471327,(Tree.step 277027471328 447132629987 4 [3,11,3,29,3,5,3] []))])

private noncomputable def part4 : Tree := (Tree.step 8194159626 254018948516 4 [7,3,31,3,223,3,13,3,11,3,84313,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,0,3,5,3,7,3,5,3,0,3,5,3,19,3,3,7,3,5,3,61,3,0,3,163,3,37,3,7,0,3,1511,3,5,3,7,3,5,3,5,3,3,17,3,5,3,11,3,5,3,0,19,3,11,3,157,3,5,3,0,3,3,5,101] [(17314216957,part5),(20367540223,part61),(68718952447,(Tree.step 68718952448 288409348153 4 [3,223,3,11,3,82549,3,97,3,241,3,11,3,7,3,5,3,3,0,19,3,3,5,5,3,29,3,0,3,5,3,157,0,3,5,3,5,3,101,31,3] [(68979490303,(Tree.step 68979490304 333372581736 4 [223,3,11,3,82549,3,97,3,241,3,11,3,7,3,5,3,11,3,0,3,19,3,5,3,5,3,5,3,29,3,0,3,5,3,157,3,31,3,5,3] [(139055800063,(Tree.step 139055800064 361315075230 4 [3,82549,3,3,11,7,3,3,11,0,3,3,5,5,3,3,3,5] [(163576807423,(Tree.step 163576807424 389034951081 4 [3,82549,3,11,3,3,3,5,5] []))])),(163576807423,(Tree.step 163576807424 356831595996 4 [3,82549,3,11,3,29,3,5,3,3,5] []))])),(139055800063,(Tree.step 139055800064 309088941699 4 [3,82549,3,3,11,7,3,3,0,3,5,5,3,101,3,5] [(163576807423,(Tree.step 163576807424 329151970932 4 [3,82549,3,11,3,5,3,3,5,5] []))])),(163576807423,(Tree.step 163576807424 305802018225 4 [3,82549,3,11,3,29,3,5,5,3,3] []))])),(68979490303,(Tree.step 68979490304 288261944151 4 [223,3,11,3,82549,3,97,3,241,3,11,3,7,3,5,3,3,0,19,3,3,5,3,11,3,7,3,1511,3,0,3,5,5,3,5,3,29,3,0,3,5,3,157,5,3] [(139055800063,(Tree.step 139055800064 308919647675 4 [3,82549,3,3,11,7,3,3,0,3,5,11,3,0,5,3,3,5] [(163576807423,(Tree.step 163576807424 328959992619 4 [3,82549,3,11,3,11,3,0,3,5,5] [(277027471327,(Tree.step 277027471328 342062801293 4 [3,11,3,5,5] []))])),(277027471327,(Tree.step 277027471328 320446659750 4 [3,11,3,5] []))])),(163576807423,(Tree.step 163576807424 305636304715 4 [3,82549,3,11,3,11,3,0,29,3,5,3] [(277027471327,(Tree.step 277027471328 316915116880 4 [3,11,3,29,3,5] []))])),(277027471327,(Tree.step 277027471328 298273878689 4 [3,11,3,29,3,5] []))])),(139055800063,(Tree.step 139055800064 269924845814 4 [3,7,3,0,3,5,5,3,101] [(163576807423,(Tree.step 163576807424 285100869003 4 [3,82549,3,11,3,11,3,0,5,3,5] [(277027471327,(Tree.step 277027471328 294890697462 4 [3,11,3,5] []))]))])),(163576807423,(Tree.step 163576807424 267414728821 4 [] []))])

private noncomputable def part105 : Tree := (Tree.step 2147483648 6140879032 4 [3,3,0,0,3,3,29,3,5,5,3,3,0,11,9241] [(2164293631,(Tree.step 2164293632 7195667883 4 [3,0,3,3,29,5,5,3,3,0,11,9241,0] [(4311744511,(Tree.step 4311744512 8038275013 4 [3,29,5,3,0,0] [(4328587261,(Tree.step 4328587262 8488664241 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 8911478194 4 [7,3,84313,3,73,3,11,3,3,7,54151] []))])),(5111775223,(Tree.step 5111775224 8416412816 4 [] []))])),(4328587261,(Tree.step 4328587262 7577374552 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 7933753265 4 [] []))])),(5111775223,(Tree.step 5111775224 7516286508 4 [] []))])),(4311744511,(Tree.step 4311744512 6851857092 4 [3,29,5,3,0] [(5111775223,(Tree.step 5111775224 7141951602 4 [] []))])),(5111775223,(Tree.step 5111775224 6388445780 4 [] []))])

private noncomputable def part104 : Tree := (Tree.step 2147205122 5259532059 4 [0,3,3,0,0,3,3,29,3,5,5,3,3,0,11] [(2147483647,part105),(2164293631,(Tree.step 2164293632 6136482506 4 [3,0,3,3,29,5,5,3,3,0,11,0] [(4311744511,(Tree.step 4311744512 6846715497 4 [3,29,5,3,0,0] [(4328587261,(Tree.step 4328587262 7191411547 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 7511642543 4 [] []))])),(5111775223,(Tree.step 5111775224 7136365597 4 [] []))])),(4328587261,(Tree.step 4328587262 6430559031 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 6702550564 4 [] []))])),(5111775223,(Tree.step 5111775224 6383687758 4 [] []))])),(4311744511,(Tree.step 4311744512 5869129227 4 [3,29,5,3,0] [(5111775223,(Tree.step 5111775224 6094867122 4 [] []))])),(5111775223,(Tree.step 5111775224 5453001777 4 [] []))])

private noncomputable def part128 : Tree := (Tree.step 2147483648 5984919190 4 [3,3,0,0,3,3,29,33601,31,3,3,7069,13,7,3,3,3,5,5,3,3,0,9241] [(2164293631,(Tree.step 2164293632 6928203858 4 [3,0,3,3,29,33601,3,7069,13,3,3,5,5,3,3,0,9241,0] [(4311744511,(Tree.step 4311744512 7676524199 4 [3,29,7069,5,3,0,0] [(4328587261,(Tree.step 4328587262 8062991658 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 8422028870 4 [] []))])),(5111775223,(Tree.step 5111775224 8001275090 4 [] []))])),(4328587261,(Tree.step 4328587262 7260217611 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 7567296968 4 [] []))])),(5111775223,(Tree.step 5111775224 7207299753 4 [] []))])),(4311744511,(Tree.step 4311744512 6626360443 4 [3,29,7069,5,3,0] [(5111775223,(Tree.step 5111775224 6881219866 4 [] []))])),(5111775223,(Tree.step 5111775224 6205069474 4 [] []))])

private noncomputable def part103 : Tree := (Tree.step 638971904 5184362456 4 [3,0,3,239,3,0,3,0,3,13,3,29,19,3,33601,3,31,3,7,3,7069,8941,3,13,3,7,3,0,3,7,3,5,3,5,3,5,3,0] [(2147205121,part104),(2147483647,part128),(2164293631,(Tree.step 2164293632 5980996002 4 [3,0,3,3,29,33601,3,7069,13,3,3,5,5,3,3,0,0] [(4311744511,(Tree.step 4311744512 6621826187 4 [3,29,7069,5,3,0,0] [(4328587261,(Tree.step 4328587262 6924483330 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 7203273519 4 [] []))])),(5111775223,(Tree.step 5111775224 6876330243 4 [] []))])),(4328587261,(Tree.step 4328587262 6242370326 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 6482247802 4 [] []))])),(5111775223,(Tree.step 5111775224 6200852457 4 [] []))])),(4311744511,(Tree.step 4311744512 5741531385 4 [3,29,7069,5,3,0] [(5111775223,(Tree.step 5111775224 5943837486 4 [] []))])),(5111775223,(Tree.step 5111775224 5359711468 4 [] []))])

private noncomputable def part152 : Tree := (Tree.step 2147205122 3972510953 3 [0,3,0,3,3,5,5] [(2147483647,(Tree.step 2147483648 5319525384 4 [3,3,0,0,3,3,29,3,5,5,3,5,3,11,9241] [(2164293631,(Tree.step 2164293632 6150356012 4 [3,0,3,3,29,5,5,3,5,3,11,9241,0] [(4311744511,(Tree.step 4311744512 6817803248 4 [3,29,5,3,3,0] [(4328587261,(Tree.step 4328587262 7139074724 4 [3,29,3,3] []))])),(4328587261,(Tree.step 4328587262 6427084685 4 [3,29,3,3] []))])),(4311744511,(Tree.step 4311744512 5897424611 4 [3,29,5,3,3] []))])),(2164293631,(Tree.step 2164293632 5316225977 4 [3,0,3,3,29,5,5,3,5,3,11,0] [(4311744511,(Tree.step 4311744512 5893615255 4 [3,29,5,3,3,0] [(4328587261,(Tree.step 4328587262 6147246219 4 [3,29,3,3] []))])),(4328587261,(Tree.step 4328587262 5535534296 4 [3,29,3,3] []))]))])

private noncomputable def part151 : Tree := (Tree.step 1272971264 3994691177 3 [0,3,0,3,3,31,3,3,7,0,3,5,5] [(2147205121,part152),(2147483647,(Tree.step 2147483648 5243664126 4 [3,3,0,0,3,3,29,33601,31,3,3,7069,13,7,3,3,3,5,5,3,5,3,9241] [(2164293631,(Tree.step 2164293632 6002128443 4 [3,0,3,3,29,33601,3,7069,13,3,3,5,5,3,5,3,9241,0] [(4311744511,(Tree.step 4311744512 6607921576 4 [3,29,7069,5,3,3,0] [(4328587261,(Tree.step 4328587262 6892289419 4 [3,29,3,3] []))])),(4328587261,(Tree.step 4328587262 6249729374 4 [3,29,3,3] []))])),(4311744511,(Tree.step 4311744512 5774258270 4 [3,29,7069,5,3,3] []))])),(2164293631,(Tree.step 2164293632 5240652317 4 [3,0,3,3,29,33601,3,7069,13,3,3,5,5,3,5,3,0] [(4311744511,(Tree.step 4311744512 5770814877 4 [3,29,7069,5,3,3,0] [(4328587261,(Tree.step 4328587262 5999335867 4 [3,29,3,3] []))])),(4328587261,(Tree.step 4328587262 5440244557 4 [3,29,3,3] []))]))])

private noncomputable def part173 : Tree := (Tree.step 2147205122 3531665779 3 [0,3,0,3,3,5,3,3,5,48817] [(2147483647,(Tree.step 2147483648 4082773697 3 [3,0,3,3,5,3,3,5,48817] [(2164293631,(Tree.step 2164293632 5364888203 4 [3,0,3,3,29,3,5,5,3,3,0,5,5,3,48817,3,11,9241,0] [(4311744511,(Tree.step 4311744512 5912979136 4 [3,29,5,3,0,5,3,3,0] [(4328587261,(Tree.step 4328587262 6153132337 4 [3,29,5,3,0,3,3] [(5131743103,(Tree.step 5131743104 6371404567 4 [] []))])),(5131743103,(Tree.step 5131743104 6114267097 4 [] []))])),(4328587261,(Tree.step 4328587262 5574244773 4 [3,29,5,3,0,3,3] [(5131743103,(Tree.step 5131743104 5763971724 4 [] []))])),(5131743103,(Tree.step 5131743104 5540406943 4 [] []))]))])),(2164293631,(Tree.step 2164293632 4080542024 3 [3,3,5,3,5,48817] []))])

private noncomputable def part185 : Tree := (Tree.step 2164293632 5289543224 4 [3,0,3,3,29,3,5,5,3,3,0,33601,3,7069,23,3,3,5,13,3,0,3,3,5,5,3,48817,3,9241,0] [(2545923103,(Tree.step 2545923104 5302019420 4 [3,0,3,29,33601,3,7069,5,3,9241,0,5] [(4311744511,(Tree.step 4311744512 5841005585 4 [3,29,7069,5,3,0,5] [(4328587261,(Tree.step 4328587262 6075232222 4 [3,29,3,5] []))])),(4328587261,(Tree.step 4328587262 5506404558 4 [3,29,3,5] []))])),(4311744511,(Tree.step 4311744512 5794918994 4 [3,29,5,3,0,7069,3,5,3,5,3,3,0] [(4328587261,(Tree.step 4328587262 6012465476 4 [3,29,5,3,0,3,5,3,3,3] [(5131743103,(Tree.step 5131743104 6209078888 4 [] []))])),(5131743103,(Tree.step 5131743104 5977346001 4 [] []))])),(4328587261,(Tree.step 4328587262 5480905470 4 [3,29,5,3,0,3,5,3,3,3] [(5131743103,(Tree.step 5131743104 5653422020 4 [] []))])),(5131743103,(Tree.step 5131743104 5450047080 4 [] []))])

private noncomputable def part3 : Tree := (Tree.step 132546287 3578749752 3 [7,3,233,3,0,3,23,3,239,3,743,3,7,3,0,3,11,3,13,3,3,5,3,0,3,5,3,0,3,5,3,317,3,5,3,3,7,3,19,3,0,3,251,3,31,7,3,71,3,5,3,23,3,3,11,3,8941,3,6131,3,1499,3,7,19,3,5,3,0,0,3,5,3,7,3,3,5,48817] [(134725567,part4),(638971903,part103),(1272971263,part151),(2147205121,part173),(2147483647,(Tree.step 2147483648 4096697345 3 [3,0,3,3,5,3,31,3,23,3,7,0,3,5,48817] [(2164293631,part185),(2545923103,(Tree.step 2545923104 4038235748 3 [] []))])),(2164293631,(Tree.step 2164293632 4094605308 3 [3,3,5,3,23,3,0,5,48817] [(2545923103,(Tree.step 2545923104 4036052485 3 [] []))])),(2545923103,(Tree.step 2545923104 3495648217 3 [] []))])

private noncomputable def part201 : Tree := (Tree.step 4194272 103195858 3 [3,47,3,31,3,13,3,0,3,11,3,7,3,41,3,3,223,29,3,5,3,23,3,5,3,59,3,5,3,1531,3,11,3,13,3,1231,3,0,3,5,3,7,3,0,3] [(9943873,(Tree.step 9943874 162322353 3 [3,31,3,7,0,3,11,3,3,41,3,743,3,223,3,3,0,3,229,5,3,113,3] [(16842751,(Tree.step 16842752 303690525 3 [31,3,7,3,3,11,3,23,3,41,3,743,3,3,223,3,11,0,3,229,3,5,3,113,3,23,3,0,3] [(33554167,(Tree.step 33554168 476026457 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,3,113,3,5,23,3,0,3,17,3,5] [(134742007,(Tree.step 134742008 554366758 3 [3,233,3,23,3,743,3,7,3,11,3,3,5,5,3,0,3] [(269484013,(Tree.step 269484014 604073331 3 [233,23,3,3,7,11,3,5,3,5] []))]))])),(134742007,(Tree.step 134742008 333782581 3 [3,3,23,743,3,3,11,3,3,5,0] [(269484013,(Tree.step 269484014 351181500 3 [23,3,11,5] []))]))])),(33554167,(Tree.step 33554168 205557548 3 [31,3,7,3,11,3,41,3,743,3,223,3,3,113,3,17,3] []))])),(16842751,(Tree.step 16842752 147633701 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,23,3,59,3,5,3,11,3,1231,3,0,3,5,3,0,3,229,23,3,0] [(33554167,(Tree.step 33554168 176375464 3 [31,3,7,3,11,3,41,3,743,3,223,3,3,23,3,59,3,5,5,3,11,3,1231,3,0,5,3,71,23,3,0,17,3] [(134725567,(Tree.step 134725568 185363147 3 [3,743,3,3,5,3,0] [(134742007,(Tree.step 134742008 195314716 3 [3,743,3,3,5,3] []))])),(134742007,(Tree.step 134742008 185361995 3 [3,743,3,3,5,3,71] []))])),(134725567,(Tree.step 134725568 153878967 3 [3,743,3,0] [(134742007,(Tree.step 134742008 160675086 3 [3,743,3,3,5,3] []))])),(134742007,(Tree.step 134742008 153878173 3 [3,743,3] []))])),(33554167,(Tree.step 33554168 117671850 3 [31,3,3,11,41,3,3,223,3,23,59,3,5,11,1231,3,5,3,17] []))])

private noncomputable def part2 : Tree := (Tree.step 2080394 52009852 3 [7,3,47,3,31,3,13,3,0,3,0,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,3,7,3,1531,3,3,13,3,1231,0,3,5,3,0,3,71,3] [(2113567,part3),(4194271,part201),(9943873,(Tree.step 9943874 60508204 3 [3,31,0,3,3,41,3,71,3,5,3] [(16842751,(Tree.step 16842752 77944499 3 [31,3,3,11,3,41,3,3,223,3,0,3,5,3,23,3] [(67108351,(Tree.step 67108352 81742149 3 [3,11,3,223,113,3] []))]))])),(16842751,(Tree.step 16842752 64086518 3 [31,3,3,41,3,5,3,3,59,3,1231,3,5,3,23] []))])

private noncomputable def part234 : Tree := (Tree.step 636484418 5486463243 4 [3,0,3,239,3,0,3,0,3,13,3,29,43,3,37,3,7,3,7,3,5,3,5,3,23,3,5] [(2147483647,(Tree.step 2147483648 6431434670 4 [3,3,0,0,3,3,29,37,7,3,3,5,5,3,3,5,9241] [(2164293631,(Tree.step 2164293632 7572227205 4 [3,0,3,3,29,37,3,5,5,3,3,5,9241,0] [(4311744511,(Tree.step 4311744512 8482573727 4 [3,29,5,3,5,0] [(4328587261,(Tree.step 4328587262 8985685690 4 [7,3,3,84313,29,3,73,3,13,3,3,11,5,3,7,54151] []))])),(4328587261,(Tree.step 4328587262 7996106382 4 [3,29,3,5] []))])),(4311744511,(Tree.step 4311744512 7192440289 4 [3,29,5,3,5] []))])),(2164293631,(Tree.step 2164293632 6426612422 4 [3,0,3,3,29,37,3,5,5,3,3,5,0] [(4311744511,(Tree.step 4311744512 7186775058 4 [3,29,5,3,5,0] [(4328587261,(Tree.step 4328587262 7567513879 4 [3,29,3,5] []))])),(4328587261,(Tree.step 4328587262 6749886364 4 [3,29,3,5] []))])),(4311744511,(Tree.step 4311744512 6133983624 4 [3,29,5,3,5] []))])

private noncomputable def part247 : Tree := (Tree.step 2147483648 6837689397 4 [3,3,0,0,3,3,29,37,7,3,59,11,3,3,5,5,3,3,0,9241] [(2164293631,(Tree.step 2164293632 8019894444 4 [3,0,3,3,29,37,3,59,3,5,5,3,3,0,9241,0] [(4311744511,(Tree.step 4311744512 8954019236 4 [7,3,3,84313,29,3,73,3,13,3,5,5,3,3,11,0,3,0,3,7] [(4328587261,(Tree.step 4328587262 9484260595 4 [7,3,3,84313,29,3,73,3,13,3,5,3,3,11,0,3,7,54151] [(5111775223,(Tree.step 5111775224 9984959101 4 [7,3,84313,3,73,3,13,3,5,3,11,3,7,54151] []))])),(5111775223,(Tree.step 5111775224 9398983827 4 [7,3,84313,3,73,3,13,3,5,3,11,3,3,7] []))])),(4328587261,(Tree.step 4328587262 8468168845 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 8888892946 4 [7,3,84313,3,73,3,13,3,5,3,11,3,54151] []))])),(5111775223,(Tree.step 5111775224 8396264415 4 [] []))])),(4311744511,(Tree.step 4311744512 7618190168 4 [3,29,5,3,0] [(5111775223,(Tree.step 5111775224 7957004375 4 [] []))])),(5111775223,(Tree.step 5111775224 7126560192 4 [] []))])

private noncomputable def part246 : Tree := (Tree.step 638971904 5858061425 4 [3,0,3,239,3,0,3,0,3,13,3,29,43,3,37,3,7,3,5,3,59,3,11,3,7,3,5,3,5,3,5,3,0] [(2147483647,part247),(2164293631,(Tree.step 2164293632 6832569034 4 [3,0,3,3,29,37,3,59,3,5,5,3,3,0,0] [(4311744511,(Tree.step 4311744512 7612197571 4 [3,29,5,3,0,0] [(4328587261,(Tree.step 4328587262 8014909459 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 8390800725 4 [] []))])),(5111775223,(Tree.step 5111775224 7950467120 4 [] []))])),(4328587261,(Tree.step 4328587262 7175806452 4 [3,29,3,0] [(5111775223,(Tree.step 5111775224 7494618372 4 [] []))])),(5111775223,(Tree.step 5111775224 7120998228 4 [] []))])),(4311744511,(Tree.step 4311744512 6521831511 4 [3,29,5,3,0] [(5111775223,(Tree.step 5111775224 6784118853 4 [] []))])),(5111775223,(Tree.step 5111775224 6082932435 4 [] []))])

private noncomputable def part270 : Tree := (Tree.step 1272971264 5105987652 4 [0,3,3,0,0,3,3,29,3,37,7,3,3,59,11,3,3,5,5,3,5,3] [(2147483647,(Tree.step 2147483648 5886925984 4 [3,3,0,0,3,3,29,37,7,3,59,11,3,3,5,5,3,5,3,9241] [(2164293631,(Tree.step 2164293632 6804575894 4 [3,0,3,3,29,37,3,59,3,5,5,3,5,3,9241,0] [(4311744511,(Tree.step 4311744512 7533074966 4 [3,29,5,3,3,0] [(4328587261,(Tree.step 4328587262 7904883956 4 [3,29,3,3] []))])),(4328587261,(Tree.step 4328587262 7124572715 4 [3,29,3,3] []))])),(4311744511,(Tree.step 4311744512 6513182115 4 [3,29,5,3,3] []))])),(2164293631,(Tree.step 2164293632 5883130175 4 [3,0,3,3,29,37,3,59,3,5,5,3,5,3,0] [(4311744511,(Tree.step 4311744512 6508801375 4 [3,29,5,3,3,0] [(4328587261,(Tree.step 4328587262 6800986926 4 [3,29,3,3] []))])),(4328587261,(Tree.step 4328587262 6135840145 4 [3,29,3,3] []))])),(4311744511,(Tree.step 4311744512 5651286178 4 [3,29,5,3,3] []))])

private noncomputable def part283 : Tree := (Tree.step 2164293632 5903027177 4 [3,0,3,3,29,3,5,5,3,3,0,37,3,5,3,59,3,0,3,5,5,3,48817,3,9241,0] [(2545937671,(Tree.step 2545937672 5960574960 4 [3,0,3,29,37,3,5,3,9241,0,7] [(4311744511,(Tree.step 4311744512 6598228619 4 [3,29,5,3,0,7] [(4328587261,(Tree.step 4328587262 6898683567 4 [3,29,3,7] []))])),(4328587261,(Tree.step 4328587262 6220128773 4 [3,29,3,7] []))])),(4311744511,(Tree.step 4311744512 6494376630 4 [3,29,5,3,0,3,3,5,3,3,0] [(4328587261,(Tree.step 4328587262 6768852796 4 [3,29,5,3,0,3,3,3,3] [(5131743103,(Tree.step 5131743104 7019076479 4 [] []))])),(5131743103,(Tree.step 5131743104 6724373907 4 [] []))])),(4328587261,(Tree.step 4328587262 6142356309 4 [3,29,5,3,0,3,3,3,3] [(5131743103,(Tree.step 5131743104 6359851173 4 [] []))])),(5131743103,(Tree.step 5131743104 6103626651 4 [] []))])

private noncomputable def part300 : Tree := (Tree.step 2164293632 5160424674 4 [3,0,3,3,29,3,5,5,3,3,0,37,3,5,3,59,3,0,3,5,5,3,48817,3,0] [(2545937671,(Tree.step 2545937672 5164910646 4 [3,0,3,29,37,3,5,3,0,7] [(4311744511,(Tree.step 4311744512 5719123195 4 [3,29,5,3,0,7] [(4328587261,(Tree.step 4328587262 5957654078 4 [3,29,3,7] []))])),(4328587261,(Tree.step 4328587262 5371669554 4 [3,29,3,7] []))])),(4311744511,(Tree.step 4311744512 5679146540 4 [3,29,5,3,0,3,3,5,3,3,0] [(4328587261,(Tree.step 4328587262 5900326036 4 [3,29,5,3,0,3,3,3,3] [(5131743103,(Tree.step 5131743104 6100738852 4 [] []))])),(5131743103,(Tree.step 5131743104 5864579531 4 [] []))])),(4328587261,(Tree.step 4328587262 5353839921 4 [3,29,5,3,0,3,3,3,3] [(5131743103,(Tree.step 5131743104 5528624714 4 [] []))])),(5131743103,(Tree.step 5131743104 5322617582 4 [] []))])

private noncomputable def part233 : Tree := (Tree.step 145839199 3937658381 3 [3,233,3,0,23,3,239,3,3,7,3,0,11,3,13,3,3,5,3,0,3,5,3,0,3,5,3,317,3,5,3,17,3,43,3,3,107,3,7,7,3,5,7,3,5,3,3,5,3,11,0,3,0,5,3,7,3,3,5,48817] [(636484417,part234),(638971903,part246),(1272971263,part270),(2147483647,(Tree.step 2147483648 5163344950 4 [3,3,0,0,3,3,29,3,5,5,3,3,0,37,7,3,5,3,59,11,3,0,3,3,5,5,3,48817,3,9241] [(2164293631,part283),(2545937671,(Tree.step 2545937672 5168024850 4 [3,0,3,29,37,3,5,3,9241,7] [(4311744511,(Tree.step 4311744512 5722710254 4 [3,29,5,3,7] []))])),(4311744511,(Tree.step 4311744512 5682481375 4 [3,29,5,3,0,3,3,5,3,3] [(5131743103,(Tree.step 5131743104 5868135764 4 [] []))])),(5131743103,(Tree.step 5131743104 5325724367 4 [] []))])),(2164293631,part300),(2545937671,(Tree.step 2545937672 3867523727 3 [] []))])

private noncomputable def part232 : Tree := (Tree.step 2083374 52084365 3 [7,3,47,3,31,3,13,3,0,3,0,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,3,41,3,1447,3,3,5,3,0,3] [(2113567,part233),(16777183,(Tree.step 16777184 59469190 3 [3,31,0,3,3,41,3,5,3,3,59,3,5] [(16842751,(Tree.step 16842752 74789541 3 [31,3,3,11,3,41,3,3,223,5,3,3,59,3,29,5,3,23,3] []))])),(16842751,(Tree.step 16842752 64191293 3 [31,3,3,41,3,5,3,3,59,3,3,23] []))])

private noncomputable def part231 : Tree := (Tree.step 524222 7958652 2 [0,3,7,3,3,29,3,13,0,3,0,3,3,5,3,29,5,3,7,3,17,3,41] [(524287,part232),(528391,(Tree.step 2020999 50524973 3 [7,3,47,3,31,3,13,3,0,3,0,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,3,41,3,1447,3,3,29,3,83,3] [(2113567,(Tree.step 46144197 1245893321 3 [3,7,3,233,3,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,23,3,5,3,3,5,3,0,5,3,317,3,29,3,17,3,43,3,107,3,7,13,3,3257,3,11,3,83,3,0,17,3,5,3,7,3] [(638971903,(Tree.step 638971904 1342870479 3 [3,239,3,13,43,3,11,3,7,3,5] [])),(641466673,(Tree.step 641466674 1243022302 3 [3,239,3,13,43,3,7,3] []))])),(16842751,(Tree.step 16842752 62007369 3 [31,3,3,41,3,5,3,3,59,3,83,3,23] []))])),(2113567,(Tree.step 2113568 10970604 2 [3,47,13,3,3,7,3,29,3,7,3,5,41,3,47,3] []))])

private noncomputable def part322 : Tree := (Tree.step 524288 8795518 2 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,5,3,29,5,3,7,3,3,13,3,137,0,3,5,3] [(528391,(Tree.step 2020018 54540500 3 [7,3,47,3,31,3,13,3,0,3,0,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,13,3,137,3,761,3,5,3,0,3,3,29,3,83,3] [(2113567,(Tree.step 45638479 1323515911 3 [3,7,3,233,3,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,23,3,5,3,0,3,5,3,0,3,5,3,317,3,5,3,41,3,5197,3,3,29,3,659,11,3,5,5,3,7,3,5,3,5,3,0,3,13,3,3257,3,11,3,83,3,0,3,17,3,5,3,7,3] [(636484417,(Tree.step 636484418 1327420298 3 [3,239,3,13,3,659,11,3,7,3,23] [])),(638971903,(Tree.step 638971904 1425319131 3 [3,239,3,13,3,659,5,3,11,3,7,3,5] [])),(641466673,(Tree.step 641466674 1326624402 3 [3,239,3,13,3,659,5,3,7,3,5] [])),(1272971263,(Tree.step 1272971264 1372730968 3 [] []))])),(16777183,(Tree.step 16777184 62006215 3 [3,31,0,3,3,41,3,5,3,3,59,761,83,3,5] [(16842751,(Tree.step 16842752 77113813 3 [31,3,3,11,3,41,3,3,223,5,3,3,59,761,3,83,3,13,5,3,23,3] []))])),(16842751,(Tree.step 16842752 66563797 3 [31,3,3,41,3,5,3,3,59,761,3,83,3,23] []))])),(1048573,(Tree.step 1048574 14645332 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,29,3,3,7,3,5,13,3,137,5,3,7] [(2113567,(Tree.step 2113568 28102441 3 [3,47,3,13,3,0,3,7,3,3,29,3,5,7,3,5,3,3,137,3,3,7,3,47,3,5] [(16842751,(Tree.step 16842752 32172250 3 [3,5,3,5] []))]))])),(2113567,(Tree.step 2113568 12013916 2 [3,47,13,3,3,7,3,29,3,7,3,5,3,137,5,3,47,3] []))])

private noncomputable def part223 : Tree := (Tree.step 262112 4423825 2 [3,0,3,7,3,0,3,29,3,13,3,0,3,0,3,11,3,5,3,3,5,3,7,0,3,13,3] [(263167,(Tree.step 2019915 50497887 3 [7,3,47,3,31,3,13,3,0,3,0,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,13,3,137,3,761,5,3,7,3,5] [(2113567,(Tree.step 45585910 1230819571 3 [3,7,3,233,3,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,23,3,5,3,3,5,3,0,5,3,317,3,3,41,3,5197,3,3,29,3,659,11,3,3,13,3,5,3,3,5,3,0,11,3,17,3,5,3,7,3] [(638971903,(Tree.step 638971904 1325375274 3 [3,239,3,13,3,659,3,0,7,3,5] [(1082142703,(Tree.step 1082142704 1388353529 3 [3,13,7,3,5] []))])),(1082142703,(Tree.step 1082142704 1284948809 3 [3,13,0,3,5,5,7,3] [(1272971263,(Tree.step 1272971264 1334852986 3 [] []))]))])),(16842751,(Tree.step 16842752 61969597 3 [31,3,3,41,3,5,3,3,59,761,5,23] []))])),(524221,part231),(524287,part322),(528391,(Tree.step 528392 8741281 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,5,3,29,5,3,7,3,3,13,3,137,11,3,29,3] [(2113567,(Tree.step 2113568 11921664 2 [3,47,13,3,3,7,3,29,3,7,3,5,3,137,29,3,47,3] []))])),(2113567,(Tree.step 2113568 5494802 2 [3,13,3,3,29,7,3,3,47] []))])

private noncomputable def part341 : Tree := (Tree.step 1959424 56823311 3 [7,3,47,3,31,3,13,3,0,3,0,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,3,7,3,1531,3,3,13,3,1231,0,3,5,5,3,7,3,5,3,5,3,0,3,3,29,3,83,3] [(2113567,(Tree.step 26867065 832879036 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,23,3,5,3,59,3,5,3,0,5,3,317,3,3,11,3,7,3,1231,3,0,3,251,5,3,71,3,5,5,3,13,3,5,3,5,3,11,3,3,5,3,7,3,3,5,0,3,13,3,3257,3,3,83,0,3,17,3,5,3] [(134725567,(Tree.step 134725568 1040345439 3 [3,233,3,23,3,743,3,7,3,11,3,3,5,3,5,3,0,3,317,3,13,3,5,3,5,3,11,3,7,3,3,5,0,3,3257,3,3,83,0,3,5,3,7,3] [(636484417,(Tree.step 636484418 1027397338 3 [] [])),(638971903,(Tree.step 638971904 1098014402 3 [3,239,3,13,3,0,5,3,11,3,7,3,5] [(1082142703,(Tree.step 1082142704 1135169863 3 [3,13,11,3,7,3] []))])),(641466673,(Tree.step 641466674 1026953367 3 [] []))])),(636484417,(Tree.step 636484418 813483391 3 [] [])),(638971903,(Tree.step 638971904 869436524 3 [] [])),(641466673,(Tree.step 641466674 813205026 3 [] []))])),(9943873,(Tree.step 9943874 65887485 3 [3,31,0,3,3,41,3,3,5,0,3,83,3,5,3] [(16777183,(Tree.step 16777184 77102156 3 [3,31,3,0,3,11,3,41,3,3,223,3,5,3,83,3,13,5,3,5,3] [(16842751,(Tree.step 16842752 99720764 3 [31,3,3,11,3,41,3,3,223,5,3,83,3,13,5,3,113,5,3,23,3] []))])),(16842751,(Tree.step 16842752 82758589 3 [31,3,3,11,3,41,3,3,223,5,3,3,5,83,3,13,5,3,113,23,3] []))])),(16777183,(Tree.step 16777184 64337333 3 [3,31,0,3,3,41,3,5,3,3,59,3,3,1231,3,5,3,5,83,3,5] [(16842751,(Tree.step 16842752 79207623 3 [31,3,3,11,3,41,3,3,223,5,3,3,59,3,11,1231,3,3,5,5,3,83,3,13,5,3,23,3] []))])),(16842751,(Tree.step 16842752 68739004 3 [31,3,3,11,3,41,3,3,223,5,3,3,59,3,11,1231,3,3,5,5,3,3,5,83,3,13,23,3] []))])

private noncomputable def part359 : Tree := (Tree.step 2018480 54498965 3 [7,3,47,3,31,3,13,3,0,3,0,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,5,3,7,3,5,0,3,5,3,29,5,3,7,3,5] [(2096893,(Tree.step 53977101 1457381738 3 [3,7,3,233,3,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,23,3,5,3,0,3,5,3,0,3,5,3,317,3,5,3,13,3,5,3,3,5,3,0,11,3,0,3,13,3,5,3,3,11,53,5,3,13,3,5,3] [(638971903,(Tree.step 638971904 1591853430 3 [3,239,3,13,3,0,3,11,5,3,5] [(1082142703,(Tree.step 1082142704 1683578521 3 [3,13,5] []))])),(1082142703,(Tree.step 1082142704 1533892021 3 [3,13,0,3,5,53] [(1272971263,(Tree.step 1272971264 1605545112 3 [] []))])),(1272971263,(Tree.step 1272971264 1521914648 3 [] [])),(1277938951,(Tree.step 1277938952 1408937713 3 [] []))])),(2113567,(Tree.step 44865942 1301112316 3 [3,7,3,233,3,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,23,3,5,3,0,3,5,3,0,3,5,3,317,3,5,3,13,3,5,3,3,5,3,0,11,3,0,3,5,3,7,3,3,5,71,3,13,3,5,3,3,11,53,17,3,5,3,7,3] [(638971903,(Tree.step 638971904 1399370258 3 [3,239,3,13,3,0,3,5,3,11,7,3,5] [(1082142703,(Tree.step 1082142704 1464682343 3 [3,13,7,3,5] []))])),(1082142703,(Tree.step 1082142704 1357390092 3 [3,13,0,3,5,71,53,7,3] [(1272971263,(Tree.step 1272971264 1409205931 3 [] []))])),(1272971263,(Tree.step 1272971264 1348645397 3 [] [])),(1277938951,(Tree.step 1277938952 1277938952 3 [] []))])),(16842751,(Tree.step 16842752 66506203 3 [31,3,3,41,3,5,3,3,59,5,29,5,23] []))])

private noncomputable def part358 : Tree := (Tree.step 1048448 15871938 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,29,3,3,7,3,5,3,5,3,7,0,3,5,3,0,3,5] [(1048573,part359),(2096893,(Tree.step 2096894 27771986 3 [7,3,47,3,3,13,3,0,0,3,7,3,3,29,3,5,7,3,5,3,5,3,7,3,3,5,3,0,5,3,7] [(2113567,(Tree.step 2113568 58108173 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,3,7,3,5,5,3,0,3,5,3,7,3,47,3,5,3] [(16777183,(Tree.step 16777184 65989408 3 [3,31,0,3,3,41,3,5,3,3,59,3,5,3,5,3,5] [(16842751,(Tree.step 16842752 81559253 3 [31,3,3,11,3,41,3,3,223,5,3,23,3,59,3,5,5,3,3,5,5,3,17,5,3,23,3] []))])),(16842751,(Tree.step 16842752 70503175 3 [31,3,3,11,3,41,3,3,223,5,3,3,59,5,3,3,5,3,5,5,3,17,23,3] []))])),(16777183,(Tree.step 16777184 29585864 3 [3,0,3,5,3,3] [(16842751,(Tree.step 16842752 33988677 3 [31,3,3,41,3,5,3,5,3,5,23] []))])),(16842751,(Tree.step 16842752 31769331 3 [3,5,3] []))])),(2113567,(Tree.step 2113568 29714181 3 [3,47,3,13,3,0,3,7,3,3,29,3,5,7,3,5,3,3,7,3,5,3,0,3,5,3,47,3,5] [(16777183,(Tree.step 16777184 31646942 3 [3,0,3,5,3,3,5] [(16842751,(Tree.step 16842752 36173220 3 [31,3,3,41,3,5,3,5,29,5,3,5,23] []))])),(16842751,(Tree.step 16842752 33820925 3 [31,3,3,41,5,3,5,3,29,5,3,23] []))]))])

private noncomputable def part340 : Tree := (Tree.step 524288 9571812 2 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,5,3,29,5,3,7,3,0,3,7,3,3,13,107,3,5,3,7,0,3,5,3] [(528391,part341),(1048447,part358),(1048573,(Tree.step 1048574 15870683 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,29,3,3,7,3,5,3,7,3,3,13,0,3,5,3,7,5,3,7] [(2113567,(Tree.step 2113568 29710692 3 [3,47,3,13,3,0,3,7,3,3,29,3,5,7,3,5,3,7,3,1531,3,13,3,0,3,3,7,3,3,7,3,47,3,5] [(9943873,(Tree.step 9943874 30838985 3 [3,0,3,3,3,5,5] [(16842751,(Tree.step 16842752 35533010 3 [31,3,3,41,3,5,5,5,3,5,23] []))])),(16842751,(Tree.step 16842752 33816696 3 [31,3,3,5,3,3,1231,3,5,5,5,23] []))])),(9943873,(Tree.step 9943874 15571143 2 [] []))])),(2113567,(Tree.step 2113568 12955008 2 [3,47,13,3,3,7,3,29,3,7,3,5,7,3,3,13,0,3,7,5,3,47,3] [(9943873,(Tree.step 9943874 12573863 2 [] []))]))])

private noncomputable def part395 : Tree := (Tree.step 528392 9513162 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,5,3,29,5,3,7,3,0,3,7,3,3,13,3,5,3,7,11,3,29,3] [(1048447,(Tree.step 1048448 15711319 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,29,3,3,7,3,5,3,5,3,7,11,3,29,3,0,3,5] [(2096893,(Tree.step 2096894 27355151 3 [7,3,47,3,3,13,3,0,0,3,7,3,3,29,3,5,7,3,5,3,5,3,7,3,3,29,3,83,5,3,7] [(2113567,(Tree.step 2113568 56433020 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,29,3,5,3,7,3,5,3,59,3,7,3,5,29,3,83,3,5,3,7,3,47,3,5,3] [(16842751,(Tree.step 16842752 68205194 3 [31,3,3,11,3,41,3,3,223,5,3,3,59,5,3,83,3,13,3,5,5,3,17,23,3] []))])),(16842751,(Tree.step 16842752 31261980 3 [3,5,3,83] []))])),(2113567,(Tree.step 2113568 29269888 3 [3,47,3,13,3,0,3,7,3,3,29,3,5,7,3,5,3,3,7,3,29,3,83,3,5,3,47,3,5] [(16842751,(Tree.step 16842752 33282992 3 [3,5,3,83,5] []))]))])),(2113567,(Tree.step 2113568 12856313 2 [3,47,13,3,3,7,3,29,3,7,3,5,7,3,3,13,0,3,7,29,3,47,3] [(9943873,(Tree.step 9943874 12472848 2 [] []))]))])

private noncomputable def part339 : Tree := (Tree.step 263168 4872124 2 [0,3,7,3,3,29,3,13,3,0,3,0,3,11,3,5,3,3,5,3,7,3,0,3,7,3,107,3,5,3] [(524287,part340),(528391,part395),(1048447,(Tree.step 1048448 6256617 2 [3,7,3,29,3,13,3,0,3,5,3,29,3,7,3,3,5,3,0,3] [(2096893,(Tree.step 2096894 7292803 2 [7,3,3,13,0,3,3,29,7,3,5,3,5] [(2113567,(Tree.step 2113568 9557773 2 [3,47,13,3,3,7,3,29,7,3,3,7,5,3,47,3] []))])),(2113567,(Tree.step 2113568 7976933 2 [3,13,3,3,29,7,3,3,3,47] []))])),(2113567,(Tree.step 2113568 5994105 2 [3,13,3,3,29,7,3,7,3,3,47] []))])

private noncomputable def part411 : Tree := (Tree.step 528392 5336166 2 [3,7,3,29,3,13,3,0,3,3,5,3,29,5,3,7,3,0,3,7,3,0,3,5,11,3,29] [(1048447,(Tree.step 1048448 6852536 2 [3,7,3,29,3,13,3,0,3,5,3,29,3,7,3,0,3,5,11,3,29,0,3] [(1048573,(Tree.step 1048574 9572380 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,29,3,7,3,11,3,29,3,0,3,5,5,3,7] [(2096893,(Tree.step 2096894 11942774 2 [7,3,47,3,13,3,0,3,7,3,29,3,7,3,5,3,29,3,5,3,7,5,3] [(2113567,(Tree.step 2113568 19962589 3 [3,47,3,13,3,0,3,7,3,3,29,3,5,7,3,5,29,3,83,3,7,3,5,3,7,47,3,5] [(16842751,(Tree.step 16842752 22248622 3 [3,5,3,83,5] []))]))])),(2113567,(Tree.step 2113568 12955965 2 [3,47,13,3,3,7,3,29,3,7,3,5,29,3,3,5,3,7,47,3] []))])),(2096893,(Tree.step 2096894 7987425 2 [7,3,3,13,0,3,3,29,7,3,3,5,3,29,5] [(2113567,(Tree.step 2113568 10388992 2 [3,47,13,3,3,7,3,29,3,7,3,5,5,3,29,3,5,3,47,3] []))])),(2113567,(Tree.step 2113568 8670654 2 [3,47,13,3,3,7,3,29,7,3,5,3,29,3,3,5,47,3] []))])),(1048573,(Tree.step 1048574 6852302 2 [3,7,3,29,3,13,3,0,3,5,3,29,3,7,3,3,7,3,11,3,29,5,3] [(2113567,(Tree.step 2113568 8670310 2 [3,47,13,3,3,7,3,29,7,3,7,3,3,13,29,3,3,7,47,3] []))])),(2113567,(Tree.step 2113568 6515373 2 [3,13,3,3,29,7,3,7,3,5,29,47] []))])

private noncomputable def part410 : Tree := (Tree.step 524288 3385600 2 [3,7,3,29,3,0,3,0,3,5,3,5,3,7,0,3,0,3] [(528391,part411),(1048447,(Tree.step 1048448 4000798 2 [3,7,29,3,3,0,5,3,3,7,0,3,0] [(1048573,(Tree.step 1048574 4889089 2 [3,7,3,29,3,13,3,0,3,5,3,3,7,0,3,5,3] [(2096893,(Tree.step 2096894 5499709 2 [7,3,3,13,0,3,3,29,7,3,5,3,5] [(2113567,(Tree.step 2113568 6875418 2 [3,13,3,3,29,7,3,3,5,47] []))])),(2113567,(Tree.step 2113568 6017561 2 [3,13,3,3,29,7,3,3,3,47] []))])),(2096893,(Tree.step 2096894 4400617 2 [7,3,3,13,0,3,3,7,3,5,5] [(2113567,(Tree.step 2113568 5350173 2 [3,13,3,3,29,7,3,5,5,47] []))])),(2113567,(Tree.step 2113568 4815926 2 [3,13,3,3,7,5,3,47] []))])),(1048573,(Tree.step 1048574 4000711 2 [3,7,29,3,3,0,5,3,3,7,3,5] [(2113567,(Tree.step 2113568 4815810 2 [3,13,3,3,7,7,3,3,47] []))])),(2113567,(Tree.step 2113568 4014235 2 [3,7] []))])

private noncomputable def part1 : Tree := (Tree.step 123303 2342764 2 [0,3,0,3,7,3,0,3,29,3,7,3,0,3,0,3,11,3,5,3,5,3,3,0,3,0,3] [(131071,part2),(262111,part223),(263167,part339),(524287,part410),(528391,(Tree.step 528392 3377533 2 [3,7,29,3,3,0,3,5,3,5,3,7,0,3,11,3] [(1048447,(Tree.step 1048448 3989538 2 [3,7,29,3,3,0,5,3,3,7,11,3,0] [(2096893,(Tree.step 2096894 4386998 2 [7,3,3,13,0,3,3,7,3,29,5] [(2113567,(Tree.step 2113568 5331800 2 [3,13,3,3,29,7,3,29,5,47] []))])),(2113567,(Tree.step 2113568 4801033 2 [3,13,3,3,7,29,3,47] []))])),(2113567,(Tree.step 2113568 4003883 2 [3,7] []))])),(1048447,(Tree.step 1048448 2655006 2 [3,7,29,3,3,0,5,3,3,7,0] [(2096893,(Tree.step 2096894 2844567 2 [7,3,0,3,7] [(2113567,(Tree.step 2113568 3383675 2 [3,7] []))])),(2113567,(Tree.step 2113568 3142224 2 [3,7] []))])),(2113567,(Tree.step 2113568 2749788 2 [3,7] []))])

private noncomputable def part459 : Tree := (Tree.step 1048574 27602165 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,5,3,11,3,3,5,3,0,3,71,89,3,5,3,7,5,3,7,3] [(2113567,(Tree.step 2113568 57419984 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,11,3,5,3,5,3,0,3,71,3,3,5,3,7,3,3,7,3,5,47,3,5,3] [(4194271,(Tree.step 4194272 108764849 3 [3,47,3,31,3,13,3,0,3,11,3,7,3,41,3,3,223,3,11,3,5,3,3,5,3,17,5,3,7,3,5,3,3,7,3,5,3,47,3,5,3,17,7,3,0,3] [(16842751,(Tree.step 16842752 149572358 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,7,5,3,17,3,7,3,5,3,5,3,13,5,3,17,3,0,3,229,23,3,0] [(33554167,(Tree.step 33554168 174692184 3 [31,3,7,3,11,3,41,3,743,3,223,3,5,3,7,3,17,3,3,5,3,3,109,5,3,13,3,17,3,23,3,0,17,3] [(134742007,(Tree.step 134742008 182317120 3 [3,743,3,3,3,109,3] []))])),(134742007,(Tree.step 134742008 155127238 3 [3,743,3,3,3] []))])),(33554167,(Tree.step 33554168 122451889 3 [31,3,3,11,41,3,3,223,5,3,3,17,3,5,3,5,3,3,17,17] []))])),(16842751,(Tree.step 16842752 69556954 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,3,0,3,7,3,5,3,5,3,17,23,3] [(67108351,(Tree.step 67108352 71963043 3 [3,11,3,223,3,17,3,17,3] []))]))])),(4194271,(Tree.step 4194272 36498135 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,11,3,5,3,5,3,5,3,7,3,7,3,5,7,3,0] [(16842751,(Tree.step 16842752 42622542 3 [31,3,3,41,3,5,5,3,7,3,5,0,23] [(33554167,(Tree.step 33554168 44575021 3 [31,3,41,3,5,3,3,5,23] []))])),(33554167,(Tree.step 33554168 38030243 3 [31,3,41,3,5,3,5] []))])),(16842751,(Tree.step 16842752 31562514 3 [3,5,7] []))])

private noncomputable def part455 : Tree := (Tree.step 524288 11905624 2 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,17,3,5,3,11,3,13,3,0,3,3,89,3,5,3,0,3,5,3] [(528391,(Tree.step 25429202 737446878 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,5,3,7,3,5,3,17,3,5,3,3,0,3,11,3,3,6131,3,1499,3,5,3,37,3,3,109,3,5,3,5,3,7,3,3,5,3,13,3,3257,3,3,83] [(67108351,(Tree.step 67108352 1187376548 3 [3,7,3,233,3,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,3,7,3,5,3,17,3,5,3,23,5,3,37,3,3,109,3,5,5,3,7,3,5,3,5,3,13,3,3257,3,11,3,83,3,31,3,0,3] [(536866807,(Tree.step 536866808 1285407872 3 [233,3,3,239,7,3,3,13,5,3,3,23,3,5,5,3,3,5,5,3,3,11,83,3,29] []))]))])),(1048573,part459),(2113567,(Tree.step 2113568 19880350 3 [3,47,3,13,3,0,3,7,3,3,11,3,3,5,0,3,71,3,5,3,5,3,0,47,3,5] [(4194271,(Tree.step 4194272 23764521 3 [3,47,3,13,3,0,3,7,3,3,11,3,3,5,5,3,7,5,3,0,47,3,5,7,3] [(16777183,(Tree.step 16777184 24984884 3 [3,0,3,3,5,7,5] [(16842751,(Tree.step 16842752 28147807 3 [3,5,7,5] []))])),(16842751,(Tree.step 16842752 26702641 3 [3,5,7,5] []))])),(16777183,(Tree.step 16777184 20727284 3 [3,0,3,3,5,7,5] [(16842751,(Tree.step 16842752 23138655 3 [3,5,7,5] []))])),(16842751,(Tree.step 16842752 22153076 3 [3,5,7,5] []))])),(4194271,(Tree.step 4194272 13581823 2 [3,47,13,3,3,7,3,11,3,5,3,5,3,7] []))])

private noncomputable def part449 : Tree := (Tree.step 260470 5469879 2 [3,0,3,7,3,0,3,29,3,13,3,0,3,0,3,3,17,3,5,3,11,3,13,3,0,5,3,89,3,5] [(263167,(Tree.step 25412873 686147590 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,5,3,7,3,5,3,17,3,5,3,3,0,3,11,3,3,6131,3,1499,3,5,3,37,3,3,109,3,5,5,3,13,3,5,3,5,3] [(67108351,(Tree.step 67108352 1104345977 3 [3,7,3,233,3,11,3,23,3,239,3,743,3,7,3,223,3,11,3,13,3,7,3,5,3,17,3,5,3,23,5,3,37,3,3,109,3,5,3,13,3,5,3,3,5,3,0,31,3,0,3] [(536866807,(Tree.step 536866808 1195420188 3 [233,3,3,239,7,3,3,13,5,3,3,23,3,5,5,3,3,0,29] [(1082142703,(Tree.step 1082142704 1246416096 3 [3,13] []))])),(1082142703,(Tree.step 1082142704 1147726550 3 [3,13] []))]))])),(524287,part455),(528391,(Tree.step 528392 11815021 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,5,3,11,3,13,3,0,3,3,89,3,5,3,11,3,29,3] [(2113567,(Tree.step 2113568 19680482 3 [3,47,3,13,3,0,3,7,3,3,11,3,3,5,0,3,71,3,5,3,29,3,83,47,3,5] [(4194271,(Tree.step 4194272 23479484 3 [3,47,3,13,3,0,3,7,3,3,11,3,3,5,5,3,7,29,3,83,47,3,5,7,3] [(16842751,(Tree.step 16842752 26366190 3 [3,5,7,83,5] []))])),(16842751,(Tree.step 16842752 21921009 3 [3,5,7,83,5] []))])),(4194271,(Tree.step 4194272 13464038 2 [3,47,13,3,3,7,3,11,3,5,3,29,3,7] []))])),(2113567,(Tree.step 2113568 6832884 2 [3,13,3,3,0,3,5,47] [(4194271,(Tree.step 4194272 7353752 2 [3,13,3,3,5,47] []))])),(4194271,(Tree.step 4194272 5832058 2 [3,13,3,3,5] []))])

private noncomputable def part494 : Tree := (Tree.step 528392 10092884 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,5,3,11,3,5,3,11,3,5,3,13,3,0,3,3,5,3,7,0,3,5,3,11,3,29,3] [(1048573,(Tree.step 1048574 15684213 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,5,3,11,3,3,11,3,5,3,3,0,3,3,5,3,7,11,3,29,3,5,3,7] [(2113567,(Tree.step 2113568 26435047 3 [3,47,3,13,3,0,3,7,3,3,11,3,3,5,11,3,5,3,3,13,0,3,71,3,7,3,29,3,83,3,7,3,47,3,5] [(4194271,(Tree.step 4194272 32675777 3 [3,47,3,13,3,0,3,7,3,3,11,3,3,5,3,5,3,3,13,3,7,3,29,3,83,3,7,3,47,3,5,7,3] [(16842751,(Tree.step 16842752 36820798 3 [31,3,3,41,3,5,5,3,3,13,5,83,3,5,5,3,0,23] [(33554167,(Tree.step 33554168 38012606 3 [31,3,41,3,5,3,5,3,5,3,23] []))]))])),(16842751,(Tree.step 16842752 29437242 3 [3,5,3,13,83,5] []))])),(4194271,(Tree.step 4194272 20902787 3 [3,47,3,13,3,0,3,7,3,3,11,3,3,5,3,5,3,3,13,3,7,3,29,3,83,3,7,3,7,3] [(16842751,(Tree.step 16842752 23179314 3 [3,5,3,13,83] []))]))])),(2113567,(Tree.step 2113568 13169733 2 [3,47,13,3,3,7,3,11,3,11,3,5,3,0,3,3,7,5,3,29,3,47,3] [(4194271,(Tree.step 4194272 14768802 2 [3,47,13,3,3,7,3,11,3,3,5,3,3,7,5,3,29,3,47,3,7] []))])),(4194271,(Tree.step 4194272 11080415 2 [3,47,13,3,3,7,3,11,3,3,5,3,3,7,5,3,29,3,7] []))])

private noncomputable def part492 : Tree := (Tree.step 263168 3552107 2 [0,3,7,3,29,3,3,0,3,0,17,3,5,3,5,3,11,3,13,3,107,3,5] [(524287,(Tree.step 524288 5473232 2 [3,7,3,3,29,3,13,0,3,0,3,17,3,5,3,5,3,11,3,13,3,0,107,3,5,3,0,3,5] [(528391,part494),(1048573,(Tree.step 1048574 6917523 2 [3,7,3,29,3,13,3,0,3,3,5,3,3,11,3,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 8596324 2 [3,47,13,3,3,7,3,11,3,11,3,0,3,3,7,3,7,47,3] [(4194271,(Tree.step 4194272 9302463 2 [3,47,13,3,3,7,3,11,3,3,3,7,3,7,47,3,7] []))])),(4194271,(Tree.step 4194272 7406112 2 [3,13,3,3,3,3,3] []))])),(2113567,(Tree.step 2113568 6594127 2 [3,13,3,3,11,3,0,3,5,47] [(4194271,(Tree.step 4194272 7001834 2 [3,13,3,3,3,3,5,47] []))])),(4194271,(Tree.step 4194272 5774652 2 [3,13,3,3,3,3,5] []))])),(528391,(Tree.step 528392 5455538 2 [3,7,3,29,3,13,3,0,3,3,5,3,5,3,11,3,13,3,0,3,5,3,11,3,29] [(2113567,(Tree.step 2113568 6570355 2 [3,13,3,3,11,3,0,3,29,47] [(4194271,(Tree.step 4194272 6975037 2 [3,13,3,3,3,3,29,47] []))])),(4194271,(Tree.step 4194272 5754959 2 [3,13,3,3,3,3,29] []))])),(2113567,(Tree.step 2113568 4165348 2 [11] []))])

private noncomputable def part518 : Tree := (Tree.step 524288 2748719 2 [3,7,3,29,3,0,3,0,17,3,5,5,3,11,13,3,0,3] [(528391,(Tree.step 528392 3861000 2 [3,7,29,3,3,0,3,5,5,3,11,13,3,0,3,11,3] [(1048573,(Tree.step 1048574 4527893 2 [3,7,3,29,3,13,3,0,3,3,5,3,3,11,3,0,11,3,29,5,3] [(2113567,(Tree.step 2113568 5348441 2 [3,13,3,3,11,3,0,29,3,47] [(4194271,(Tree.step 4194272 5613562 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4732239 2 [3,13,3,3,29,3] []))])),(2113567,(Tree.step 2113568 4498594 2 [3,13,3,3,11,0,5,29,47] [(4194271,(Tree.step 4194272 4684690 2 [3,13,3,3,5,29,47] []))]))])),(1048573,(Tree.step 1048574 3102297 2 [3,7,29,3,3,0,3,5,3,11,3,5] [(2113567,(Tree.step 2113568 3601926 2 [11] []))])),(2113567,(Tree.step 2113568 3166800 2 [11] []))])

private noncomputable def part448 : Tree := (Tree.step 131072 2043821 2 [3,0,3,3,0,3,29,7,3,0,3,5,3,17,3,0,3,5,3,11,3,13] [(155383,part449),(263167,part492),(524287,part518),(528391,(Tree.step 528392 2743861 2 [3,7,29,3,3,0,3,5,5,3,11,13,3,11,3] [(2113567,(Tree.step 2113568 3160868 2 [11] []))]))])

private noncomputable def part532 : Tree := (Tree.step 263168 2738384 2 [0,3,7,3,29,3,3,0,3,0,17,3,5,5,3,89,3,107,3,5] [(524287,(Tree.step 524288 3992074 2 [3,7,3,29,3,0,3,0,17,3,5,3,89,3,107,3,5,0,3] [(528391,(Tree.step 528392 6461811 2 [3,7,3,29,3,13,3,0,3,3,5,3,3,89,3,5,3,5,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 8575715 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,5,3,11,3,89,3,5,3,5,3,7,11,3,29,3,5,3,7] [(2113567,(Tree.step 2113568 11056168 2 [3,47,13,3,3,7,3,11,3,3,5,3,3,7,29,3,3,7,47,3] []))])),(2113567,(Tree.step 2113568 7951112 2 [3,13,3,3,3,5,3,5,29,47] []))])),(1048573,(Tree.step 1048574 4783951 2 [3,7,3,29,3,13,3,0,3,3,5,3,89,3,3,5,3,5,3] [(2113567,(Tree.step 2113568 5767533 2 [3,13,3,3,3,5,3,3,47] []))])),(2113567,(Tree.step 2113568 4727431 2 [3,13,3,3,3,3,5,47] []))])),(528391,(Tree.step 528392 3981836 2 [3,7,29,3,3,0,3,5,3,89,3,3,5,11,3] [(2113567,(Tree.step 2113568 4714225 2 [3,13,3,3,3,3,29,47] []))])),(2113567,(Tree.step 2113568 3196385 2 [3] []))])

private noncomputable def part531 : Tree := (Tree.step 155384 1656699 2 [3,0,3,0,3,29,3,0,3,3,17,3,5,3,89] [(263167,part532),(524287,(Tree.step 524288 2196363 2 [3,7,3,29,3,0,3,0,17,3,5,3,89,0,3] [(528391,(Tree.step 528392 2999191 2 [3,7,29,3,3,0,3,5,3,89,3,0,3,11,3] [(1048573,(Tree.step 1048574 3425136 2 [3,7,29,3,3,0,3,5,89,3,11,3,5] [(2113567,(Tree.step 2113568 4005171 2 [3] []))])),(2113567,(Tree.step 2113568 3474343 2 [3] []))])),(1048573,(Tree.step 1048574 2439708 2 [3,7,29,3,3,0,3,5,89,5] [(2113567,(Tree.step 2113568 2827478 2 [3] []))])),(2113567,(Tree.step 2113568 2530773 2 [3] []))])),(528391,(Tree.step 528392 2192966 2 [3,7,29,3,3,0,3,5,3,89,11,3] [(2113567,(Tree.step 2113568 2526655 2 [3] []))]))])

private noncomputable def part447 : Tree := (Tree.step 55852 1061203 2 [3,0,3,0,3,11,3,0,3,29,7,3,0,3,3,5,3,17,3,3,0,3,5] [(131071,part448),(155383,part531),(263167,(Tree.step 263168 1488896 2 [0,3,3,29,3,0,3,17,3,3,5,3,107,3] [(524287,(Tree.step 524288 1885698 2 [3,3,29,0,3,17,3,5,3,107,3,0] [(528391,(Tree.step 528392 2426111 2 [3,7,29,3,3,0,3,5,5,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 2673544 2 [3,7,29,3,3,0,3,5,3,11,3,5,11,3,5] [(2113567,(Tree.step 2113568 3041310 2 [11] []))])),(2113567,(Tree.step 2113568 2746295 2 [11] []))])),(1048573,(Tree.step 1048574 2045643 2 [3,29,3,3,3,3] []))])),(528391,(Tree.step 528392 1883410 2 [3,29,3,3,5,3,3,11] []))])),(524287,(Tree.step 524288 1312754 2 [3,3,29,0,3,17,3,5,3,0] [(528391,(Tree.step 528392 1630698 2 [3,29,3,3,5,3,0,11] [(1048573,(Tree.step 1048574 1748954 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1395976 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1311540 2 [3,29,3,3,5,3,11] []))])

private noncomputable def part446 : Tree := (Tree.step 16448 273828 2 [7,3,0,3,3,11,3,0,7,3,0,3,5,3,7,3,5,3] [(19423,part447),(131071,(Tree.step 131072 340038 2 [3,3,0,7,3,3,11,3,5,3,11] [(263167,(Tree.step 263168 396837 2 [3,11,3] []))])),(263167,(Tree.step 263168 320184 2 [3,11,3] []))])

private noncomputable def total : Tree := (Tree.step 7681 130588 2 [0,3,7,3,3,0,3,11,3,0,3,5] [(8191,part1),(16447,part446),(19423,(Tree.step 19424 216007 2 [7,3,0,3,11,3,7,5,3,0] [(131071,(Tree.step 131072 267332 2 [3,3,0,7,3,0,11] [(155383,(Tree.step 155384 293948 2 [3,0,3,11] [(263167,(Tree.step 263168 345180 2 [3,5] []))])),(263167,(Tree.step 263168 312160 2 [3,3] []))])),(155383,(Tree.step 155384 235242 2 [] []))]))])

private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws)=true)
    (checked : ∀z∈cs, validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬ q ∣ z.1+1)) (z.1+1) z.2=true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs)=true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

private theorem verified449 : validate floorMass ceilMass 12 [155383,131071,19423,16447,607,19,5,3] [155383,131071,16447] 155384 part449=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified448 : validate floorMass ceilMass 13 [131071,19423,16447,607,19,5,3] [131071,19423,16447] 131072 part448=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified449
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified447 : validate floorMass ceilMass 14 [19423,16447,607,19,5,3] [19423,16447] 19424 part447=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified448
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified446 : validate floorMass ceilMass 15 [16447,607,19,5,3] [16447,607] 16448 part446=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified447
    · decide +kernel
    · decide +kernel

private theorem verified340 : validate floorMass ceilMass 13 [524287,263167,8191,607,19,5,3] [524287,263167,8191,607] 524288 part340=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified339 : validate floorMass ceilMass 14 [263167,8191,607,19,5,3] [263167,8191,607] 263168 part339=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified340
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified233 : validate floorMass ceilMass 11 [2113567,524287,524221,262111,8191,607,19,5,3] [2113567,524287,524221,607] 2113568 part233=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified232 : validate floorMass ceilMass 12 [524287,524221,262111,8191,607,19,5,3] [524287,524221,607] 524288 part232=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified233
    · decide +kernel
    · decide +kernel

private theorem verified231 : validate floorMass ceilMass 13 [524221,262111,8191,607,19,5,3] [524221,607] 524222 part231=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified232
    · decide +kernel
    · decide +kernel

private theorem verified223 : validate floorMass ceilMass 14 [262111,8191,607,19,5,3] [262111,607] 262112 part223=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact verified231
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified103 : validate floorMass ceilMass 12 [638971903,2113567,131071,8191,607,19,5,3] [638971903,2113567,131071,8191] 638971904 part103=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified7 : validate floorMass ceilMass 9 [68979490303,20367540223,17314216957,134725567,2113567,131071,8191,607,19,5,3] [68979490303,20367540223,17314216957,2113567] 68979490304 part7=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified6 : validate floorMass ceilMass 10 [20367540223,17314216957,134725567,2113567,131071,8191,607,19,5,3] [20367540223,17314216957,134725567,2113567] 20367540224 part6=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified7
    · decide +kernel
    · decide +kernel

private theorem verified5 : validate floorMass ceilMass 11 [17314216957,134725567,2113567,131071,8191,607,19,5,3] [17314216957,134725567,2113567,607] 17314216958 part5=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified6
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified4 : validate floorMass ceilMass 12 [134725567,2113567,131071,8191,607,19,5,3] [134725567,2113567,131071,607] 134725568 part4=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified5
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified3 : validate floorMass ceilMass 13 [2113567,131071,8191,607,19,5,3] [2113567,131071,8191,607] 2113568 part3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified4
    · exact verified103
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified2 : validate floorMass ceilMass 14 [131071,8191,607,19,5,3] [131071,8191,607] 131072 part2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact verified3
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem verified1 : validate floorMass ceilMass 15 [8191,607,19,5,3] [8191,607] 8192 part1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact verified2
    · exact verified223
    · exact verified339
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

private theorem certified : validate floorMass ceilMass 16 [607,19,5,3] [607] 608 total=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact verified1
    · exact verified446
    · decide +kernel

theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {607,19,5,3} {607}) (after : ∀p∈Y\{607,19,5,3},608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 16 [607,19,5,3] [607] 608 total _ _ certified
  · simpa using state
  · simpa using after

end OMA.Weight257Check577

end

section
/- Restore the four ordinary primes on the companion side of H3 at index 577
and construct the exact source data used by its finite search. The single-source
argument follows the quota factorization in OMA.Weight257Single.window, with a
two-to-the-64th power lower bound for the raw seed. -/

namespace OMA.Weight257Raw577
open Finset
open OMA.Weight257Strong (A)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Weight257Window (Model Known mass)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem factor_ratio {Y : Finset ℕ} {T K : ℕ} (pr : ∀p∈Y,p.Prime)
    (tp : 0<T) (eqn : (T+1)*(∏p∈Y,(p+1))=K*(∏p∈Y,p)) :
    mass Y * (((T:ℚ)+1)/(T:ℚ)) = (K:ℚ)/(T:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eqn
  push_cast at numer
  have pos : 0<∏p∈Y,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have nz : (T:ℚ)≠0 := by exact_mod_cast tp.ne'
  have split : mass Y=(∏p∈Y,((p:ℚ)+1))/(∏p∈Y,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (pr p hp).ne_zero
    unfold A
    field_simp
  rw [split]
  field_simp [pos.ne',nz]
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem window64 {Y : Finset ℕ} {T i k : ℕ} {g : ℚ}
    (pr : ∀p∈Y,p.Prime) (odd : ∀p∈Y,p≠2) (off : 257∉Y)
    (three : ∀p∈Y,¬3∣p+1 ∨ p=5)
    (large : 2^64≤T) (eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p))
    (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2) :
    Model Y (g*((2:ℚ)^64/(2^64+1))) g := by
  have tp : 0<T := lt_of_lt_of_le (by decide) large
  have castLarge : (18446744073709551616:ℚ)≤T := by exact_mod_cast large
  have tpos : (0:ℚ)<T := by exact_mod_cast tp
  have factor := (factor_ratio pr tp eqn).trans scale
  have fLo : (1:ℚ)<((T:ℚ)+1)/(T:ℚ) := by rw [lt_div_iff₀ tpos]; linarith
  have fHi : ((T:ℚ)+1)/(T:ℚ)≤(18446744073709551617/18446744073709551616:ℚ) := by
    rw [div_le_iff₀ tpos]
    linarith
  have pos : 0 < mass Y := prod_pos fun _ _ => by unfold A; positivity
  have low : g*((2:ℚ)^64/(2^64+1))≤ mass Y := by
    apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<18446744073709551617/18446744073709551616)).mp
    rw [mul_assoc, show (2:ℚ)^64/(2^64+1)*(18446744073709551617/18446744073709551616)=1 by norm_num,
      mul_one, ←factor]
    exact mul_le_mul_of_nonneg_left fHi pos.le
  have high : ∀S⊆Y,mass S<g := by
    intro S sub
    have mono : mass S≤ mass Y := prod_le_prod_of_subset_of_one_le sub
      (fun _ _ => by unfold A; positivity)
      (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine mono.trans_lt ?_
    rw [←factor]
    simpa using mul_lt_mul_of_pos_left fLo pos
  have only : ∀c : ℕ, c.Prime → c∣2^i*257^k → c∈({2,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 2)).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)]
  have eq2 : (2^0+1)*(T+1)*(∏p∈Y,(p+1))=2^(0+1)*(2^i*257^k)*(∏p∈Y,p) := by
    calc _ = 2*((T+1)*(∏p∈Y,(p+1))) := by ring
         _ = _ := by rw [eqn]; ring
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts (fun p hp => ⟨pr p hp,odd p hp⟩) only eq2
  exact ⟨⟨pr,off,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simp [h2,h257]) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simp [h2,h257]) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simp [h2,h257]) p hp,
    fun {p} hp h3 => (three p hp).resolve_left (by simpa using h3),
    fun S hS => (high S hS).trans_le g2⟩,odd,low,high⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem odd_scale {e j d : ℕ} (je : j≤e) :
    (↑(2^(d+1)*257^(e-j) : ℕ):ℚ)/(↑(257^e : ℕ):ℚ)=(2:ℚ)^(d+1)/257^j := by
  push_cast
  have den : (257:ℚ)^e=(257:ℚ)^(e-j)*257^j := by rw [←pow_add,Nat.sub_add_cancel je]
  rw [den]
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem disjoint_core {V : Finset ℕ} (big : ∀p∈V,607≤p) (off : 607∉V) :
    Disjoint V ({607,19,5,3}:Finset ℕ) := by
  apply disjoint_left.mpr
  intro p hv hc
  have n := big p hv
  simp only [mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl <;> first | exact off hv | omega

/- Restoring the four rows multiplies the stripped balance by 285. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem companion {e : ℕ} {V : Finset ℕ} (big : ∀p∈V,607≤p) (off : 607∉V)
    (bal : (257^e+1)*2^(23-13)*(∏r∈V,(r+1))=
      2^((257^577:ℕ).log2+1)*257^(e-577)*(4196191/(223*31))*(∏r∈V,r)) :
    let Y := V ∪ ({607,19,5,3}:Finset ℕ)
    (257^e+1)*(∏p∈Y,(p+1))=2^((257^577:ℕ).log2+1)*257^(e-577)*(∏p∈Y,p) := by
  dsimp only
  rw [prod_union (disjoint_core big off),prod_union (disjoint_core big off)]
  have shift : (∏p∈({607,19,5,3}:Finset ℕ),(p+1))=291840 := by decide +kernel
  have bare : (∏p∈({607,19,5,3}:Finset ℕ),p)=172995 := by decide +kernel
  rw [shift,bare]
  change (257^e+1)*1024*(∏r∈V,(r+1))=
    2^((257^577:ℕ).log2+1)*257^(e-577)*607*(∏r∈V,r) at bal
  calc _ = ((257^e+1)*1024*(∏r∈V,(r+1)))*285 := by ring
       _ = _ := (congrArg (fun n : ℕ => n*285) bal).trans (by ring)

/- All constituents of the 577 finite search, with no dyadic source assumption. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem bridge {e : ℕ} {V : Finset ℕ} (je : 577≤e) (off : 607∉V)
    (pr : ∀p∈V,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (257^e+1)*2^(23-13)*(∏r∈V,(r+1))=
      2^((257^577:ℕ).log2+1)*257^(e-577)*(4196191/(223*31))*(∏r∈V,r)) :
    let Y := V ∪ ({607,19,5,3}:Finset ℕ)
    let target := (2:ℚ)^((257^577:ℕ).log2+1)/257^577
    Model Y (target*((2:ℚ)^64/(2^64+1))) target ∧
      Known Y {607,19,5,3} {607} ∧ (∀p∈Y\{607,19,5,3},608≤p) := by
  let F : Finset ℕ := {607,19,5,3}
  let Y := V ∪ F
  let g := (2:ℚ)^((257^577:ℕ).log2+1)/257^577
  change Model Y (g*((2:ℚ)^64/(2^64+1))) g ∧ Known Y F {607} ∧ (∀p∈Y\F,608≤p)
  have core : ∀p∈F,p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5) := by decide +kernel
  have allp (p : ℕ) (hp : p∈Y) : p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5) := by
    rcases mem_union.mp hp with v|f
    · obtain ⟨n,prime,three⟩ := pr p v
      exact ⟨prime,by omega,by omega,Or.inl three⟩
    · exact core p f
  have scale : (↑(2^((257^577:ℕ).log2+1)*257^(e-577) : ℕ):ℚ) / (↑(257^e : ℕ):ℚ)=g :=
    odd_scale (j:=577) (d:=(257^577:ℕ).log2) je
  have model : Model Y (g*((2:ℚ)^64/(2^64+1))) g :=
    window64 (fun p h => (allp p h).1) (fun p h => (allp p h).2.1)
      (fun h => (allp 257 h).2.2.1 rfl) (fun p h => (allp p h).2.2.2)
      ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega)))
      (companion (fun p h => (pr p h).1) off bal) scale (by decide +kernel)
  have sub : F⊆Y := fun _ h => mem_union_right _ h
  have state : Known Y F {607} := by
    refine ⟨sub,?_⟩
    intro p c hp hc dv
    have incompatible {d q : ℕ} (mem : q∈F) (prime : d.Prime) (two : d≠2) (z : d≠257)
        (edge : d∣p+1) (previous : d∣q+1) : False := by
      have same := model.rules.same (mem_sdiff.mp hp).1 (sub mem) prime two z edge previous
      exact (mem_sdiff.mp hp).2 (same ▸ mem)
    change c∈({607,19,5,3}:Finset ℕ) at hc
    simp only [mem_insert,mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl
    · exact mem_singleton_self _
    · exact (incompatible (q:=607) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · exact (incompatible (q:=19) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
    · exact (incompatible (q:=5) (by decide) (by decide) (by decide) (by decide) dv (by decide)).elim
  refine ⟨model,state,?_⟩
  intro p hp
  obtain ⟨py,pf⟩ := mem_sdiff.mp hp
  have pv : p∈V := (mem_union.mp py).resolve_right pf
  have n := (pr p pv).1
  have ne : p≠607 := fun eq => off (eq ▸ pv)
  omega

/- The literal fixed-index and companion-record hypotheses of the 607 branch. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem original {j e : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (j577 : j=577) (record : w=(13,223*31)) (je : j≤e) (no607 : 607∉U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (bal : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) :
    let Y := V ∪ ({607,19,5,3}:Finset ℕ)
    let target := (2:ℚ)^((257^577:ℕ).log2+1)/257^577
    Model Y (target*((2:ℚ)^64/(2^64+1))) target ∧
      Known Y {607,19,5,3} {607} ∧ (∀p∈Y\{607,19,5,3},608≤p) := by
  subst j w
  apply bridge je (fun h => no607 (mem_union_right _ h)) _ bal
  intro p h
  obtain ⟨big,pp,nt,_,_⟩ := pr p (mem_union_right _ h)
  exact ⟨big,pp,nt⟩

end OMA.Weight257Raw577

end

section
/- The companion balance and the finite source search exclude the 577 record. -/
namespace OMA.Weight257Raw577
open Finset

theorem no_577 {j e : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (j577 : j=577) (record : w=(13,223*31)) (je : j≤e) (no607 : 607∉U∪V)
    (pr : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (bal : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) : False := by
  obtain ⟨model,state,after⟩ := original j577 record je no607 pr bal
  exact OMA.Weight257Check577.reject model state after

end OMA.Weight257Raw577

end
namespace OMA.Weight257LowAllocations
open Finset

/-- The two source equations exclude every allocation in the six small records. -/
theorem no_small_allocations {a e j : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (record : (j,w) ∈ ({(186,5,31),(312,10,607),(391,8,223),
      (577,13,223*31),(703,18,607*223),(889,0,1)} : Finset (ℕ×(ℕ×ℕ))))
    (da : (257^j:ℕ).log2 ≤ a) (ha : 488 ≤ a) (je : j ≤ e)
    (uv : Disjoint U V) (no607 : 607 ∉ U∪V) (no991 : 991 ∉ U∪V)
    (pr : ∀p∈U∪V, 607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (wm : w ∈ OMA.Weight257.SmallExclusions607.blocks)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1)) =
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (companion : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1)) =
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) : False := by
  have early := OMA.Weight257.SmallExclusions607.no_fixed_186_312 da je wm uv no607 no991
    (fun p m => ⟨(pr p m).1, (pr p m).2.1⟩) binary companion
  have upr (p : ℕ) (m : p∈U) : 607≤p ∧ p.Prime ∧ ¬3∣p+1 := by
    obtain ⟨large,prime,three,_,_⟩ := pr p (mem_union_left _ m)
    exact ⟨large,prime,three⟩
  simp only [mem_insert,mem_singleton] at record
  rcases record with h|h|h|h|h|h
  · exact early.1 h
  · exact early.2 h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact OMA.Weight257Records.no_391 da (by omega) upr binary
  · exact OMA.Weight257Raw577.no_577 (congrArg Prod.fst h) (congrArg Prod.snd h)
      je no607 pr companion
  · exact OMA.Weight257No703.original (congrArg Prod.fst h) (congrArg Prod.snd h)
      je no607 no991 pr companion
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    apply OMA.Weight257Records.no_889 da (by omega) upr
    simpa only [pow_zero,mul_one] using binary

end OMA.Weight257LowAllocations

/-- None of the six reconstructed small allocations have any solutions. -/
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1.H3 := by
  intro V
  refine ⟨0, ?_⟩
  intro a U record _ _ da ha _ _ je uv no607 no991 pr _ wm binary companion
  exact (OMA.Weight257LowAllocations.no_small_allocations record da ha je uv no607 no991 pr
    wm binary companion).elim
