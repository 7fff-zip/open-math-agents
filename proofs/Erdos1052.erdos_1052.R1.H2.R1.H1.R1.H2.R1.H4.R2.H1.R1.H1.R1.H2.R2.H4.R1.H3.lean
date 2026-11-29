import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1
-- Credit: @RGerhardt-Pressmind

/-!
# Eight exclusions for the 991 companion branch

At indices 845, 889, 933, 1209, 1253, 1458, 1600, and 1778, a finite
prime-forest bound contradicts the exact mass of one of the two sources.
`OMA.Weight257.Eight991.reject` is the statement for the raw balances.

The source estimates and finite-tree verifier use the accepted Erdős 1052
reductions and the public work in `Weight257CompanionRecords.lean` and
`Weight257No186.lean` at `RGerhardt-Pressmind/open-math-agents`. The eight
numerical trees are for the 991 companion branch.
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

end

section

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
structure Rules (P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime
  outside : 257∉P
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∣ q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣ p+1
  three : ∀{p}, p∈P → 3∣ p+1 → p=5
  light : ∀ S ⊆ P, (∏p∈S,A p)<2

end OMA.Weight257Strong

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

end

section

/- A raw source adapter for the 991 branch. The restored
fixed factors control the initial spent children. The single-source estimate is
the argument from OMA.Weight257Raw577, applied to either dyadic or odd source. -/
namespace OMA.Weight257Finite991
open Finset
open OMA.Weight257Strong (A)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Weight257Window (Model Known mass)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
private theorem factor_ratio {Y : Finset ℕ} {T K : ℕ} (pr : ∀p∈Y,p.Prime)
    (tp : 0< T) (eqn : (T+1)*(∏p∈Y,(p+1))=K*(∏p∈Y,p)) :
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
    (three : ∀p∈Y,¬3∣ p+1 ∨ p=5)
    (large : 2^64≤ T) (eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p))
    (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2) :
    Model Y (g*((2:ℚ)^64/(2^64+1))) g := by
  have tp : 0< T := lt_of_lt_of_le (by decide) large
  have castLarge : (18446744073709551616:ℚ)≤ T := by exact_mod_cast large
  have tpos : (0:ℚ)< T := by exact_mod_cast tp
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
  have high : ∀S⊆Y,mass S< g := by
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
theorem odd_scale {e j d : ℕ} (je : j≤ e) :
    (↑(2^(d+1)*257^(e-j) : ℕ):ℚ)/(↑(257^e : ℕ):ℚ)=(2:ℚ)^(d+1)/257^j := by
  push_cast
  have den : (257:ℚ)^e=(257:ℚ)^(e-j)*257^j := by rw [←pow_add,Nat.sub_add_cancel je]
  rw [den]
  field_simp

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem dyadic_scale {a d j : ℕ} (da : d≤ a) :
    (↑(2^(a-d)*257^j : ℕ):ℚ)/(↑(2^a : ℕ):ℚ)=(257:ℚ)^j/2^d := by
  push_cast
  have den : (2:ℚ)^a=(2:ℚ)^(a-d)*2^d := by rw [←pow_add,Nat.sub_add_cancel da]
  rw [den]
  field_simp

/- Reinsert the exact fixed prime rows of one source. For an unknown prime,
the only usable fixed children are in O, since all the others already divide
some restored row. Any admissible mass-window certificate can then be used. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem exclude_with_subset {P F O : Finset ℕ} {T i k u v b : ℕ} {g : ℚ}
    (cert : ∀{Y : Finset ℕ}, P⊆Y → Model Y (g*((2:ℚ)^64/(2^64+1))) g →
      Known Y F O → (∀p∈Y\F,608≤ p) → False)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1) (off : 607∉P) (off991 : 991∉P) (off1783 : 1783∉P)
    (core : ∀p∈F,(p≤607 ∨ p=991 ∨ p=1783) ∧ p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣ p+1 ∨ p=5))
    (used : ∀c∈F,c∈O ∨ ∃q∈F,c∣ q+1)
    (shift : (∏p∈F,(p+1))=2^u*b) (bare : (∏p∈F,p)=v*b)
    (large : 2^64≤ T) (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2)
    (raw : (T+1)*2^u*(∏r∈P,(r+1))=2^i*257^k*v*(∏r∈P,r)) : False := by
  let Y := P ∪ F
  have dis : Disjoint P F := disjoint_left.mpr (by
    intro p px pf
    rcases (core p pf).1 with small|rfl|rfl
    · have same := le_antisymm small (pr p px).1
      exact off (same ▸ px)
    · exact off991 px
    · exact off1783 px)
  have eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p) := by
    dsimp only [Y]
    rw [prod_union dis,prod_union dis,shift,bare]
    calc _ = ((T+1)*2^u*(∏r∈P,(r+1)))*b := by ring
         _ = _ := (congrArg (fun n : ℕ => n*b) raw).trans (by ring)
  have allp (p : ℕ) (hp : p∈Y) : p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣ p+1 ∨ p=5) := by
    rcases mem_union.mp hp with old|f
    · obtain ⟨n,prime,three⟩ := pr p old
      exact ⟨prime,by omega,by omega,Or.inl three⟩
    · exact (core p f).2
  have model : Model Y (g*((2:ℚ)^64/(2^64+1))) g :=
    window64 (fun p hp => (allp p hp).1) (fun p hp => (allp p hp).2.1)
      (fun h => (allp 257 h).2.2.1 rfl) (fun p hp => (allp p hp).2.2.2)
      large eqn scale g2
  have sub : F⊆Y := fun _ h => mem_union_right _ h
  apply cert (fun _ m => mem_union_left F m) model
  · refine ⟨sub,?_⟩
    intro p c hp hc dv
    rcases used c hc with done | ⟨q,hq,edge⟩
    · exact done
    · have cdata := (core c hc).2
      have same := model.rules.same (mem_sdiff.mp hp).1 (sub hq) cdata.1 cdata.2.1 cdata.2.2.1 dv edge
      exact ((mem_sdiff.mp hp).2 (same ▸ hq)).elim
  · intro p hp
    obtain ⟨py,pf⟩ := mem_sdiff.mp hp
    have pp : p∈P := (mem_union.mp py).resolve_right pf
    have n := (pr p pp).1
    have ne : p≠607 := fun same => off (same ▸ pp)
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem exclude {P F O : Finset ℕ} {T i k u v b : ℕ} {g : ℚ}
    (cert : ∀{Y : Finset ℕ}, Model Y (g*((2:ℚ)^64/(2^64+1))) g →
      Known Y F O → (∀p∈Y\F,608≤ p) → False)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1) (off : 607∉P) (off991 : 991∉P) (off1783 : 1783∉P)
    (core : ∀p∈F,(p≤607 ∨ p=991 ∨ p=1783) ∧ p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣ p+1 ∨ p=5))
    (used : ∀c∈F,c∈O ∨ ∃q∈F,c∣ q+1)
    (shift : (∏p∈F,(p+1))=2^u*b) (bare : (∏p∈F,p)=v*b)
    (large : 2^64≤ T) (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2)
    (raw : (T+1)*2^u*(∏r∈P,(r+1))=2^i*257^k*v*(∏r∈P,r)) : False :=
  exclude_with_subset (fun _ => cert) pr off off991 off1783 core used shift bare large scale g2 raw

end OMA.Weight257Finite991

end

section

/- Arithmetic witnesses for the 991 source at index 845. -/

namespace OMA.Weight257.Foundation991J845
open Finset OMA.Weight257Window

def target : ℚ := (2:ℚ)^((257^845:ℕ).log2+1)/257^845
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 1123526096989/946567769395
private def ceilMass : ℚ := 203798469217/171699672068


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node5 : Tree := (Tree.step 15522893025 512255470249 4 [3,31,3,223,3,13,3,11,3,82549,3,7,3,97,3,8353,3,241,3,11,3,23,3,7,3,3,5,3,17,3,5,3,11,3,5,3,17,3,5,3,3,5,3,11,3,17,3,5,3,17,3,5,3,7723,3,5,3,146801,3,3,23,3,29,3,7,3,0,3,373,3,7,3,154669,3,1913,3,30559,3,71,3,0,3,5,3,19,3,5,3,7,3,5,3,5,3,13,3,19,3,0,3] [(58125671623,(Tree.step 58125671624 656544878353 4 [3,223,3,7,11,3,82549,3,3,97,3,65537,241,3,11,3,3,7,3,0,3,5,3,7,5,3,7723,3,3,146801,3,5,3,7,3,5,3,3,5,3,13,3,0,3,7,5,3,41] [(137975824351,(Tree.step 137975824352 775596581470 4 [3,7,3,82549,3,97,3,65537,3,11,3,7,3,0,3,7,3,7723,3,146801,3,5,3,5,3,5,3,13,3,41,0,3] [(275951648701,(Tree.step 275951648702 852927528905 4 [7,82549,3,3,65537,11,3,3,0,7,7723,3,3,5,3,3,3,13,41,113] [(558396211327,(Tree.step 558396211328 955011270102 4 [3] []))])),(558396211327,(Tree.step 558396211328 864363337916 4 [] []))])),(558396211327,(Tree.step 558396211328 726455642256 4 [] []))])),(120584404111,(Tree.step 120584404112 552308665900 4 [223,3,7,3,82549,3,97,3,3,11,7,3,154669,3,11,3,71,3,103,3,5,3,5,3,0,3,7,11,3] [(137975824351,(Tree.step 137975824352 634201181678 4 [3,7,3,82549,3,97,3,65537,3,11,3,7,3,0,3,11,71,3,103,5,3,5,3,13,11,3,0,3] [(275951648701,(Tree.step 275951648702 684983493267 4 [7,82549,3,3,65537,11,3,3,0,11,3,103,3,3,13,3,113] [(558396211327,(Tree.step 558396211328 759218955538 4 [] []))])),(558396211327,(Tree.step 558396211328 700792498208 4 [] []))]))])),(137975824351,(Tree.step 137975824352 577192150711 4 [3,7,3,82549,3,97,3,65537,3,11,3,7,3,0,17,3,3,5,5,3,3,11,3,7,3,7723,3,146801,3,5,3,29,3,3,373,3,11,71,3,103,5,3,3,5,5,3,5,3,13,13,0,3] [(275951648701,(Tree.step 275951648702 616252121177 4 [7,82549,3,3,65537,11,3,3,0,3,5,3,11,7,7723,3,3,5,3,3,373,11,3,103,3,5,3,3,13,13,113] [(558396211327,(Tree.step 558396211328 676215233776 4 [] []))])),(558396211327,(Tree.step 558396211328 631968678313 4 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node26 : Tree := (Tree.step 2164293632 16110446588 4 [3,7,0,3,3,102679,3,29,3,73,3,11,3,3,1951,3,0,3,9241,3,0,3] [(4172790781,(Tree.step 4172790782 18245021542 4 [3,7,3,0,3,13,3,102679,3,29,3,8353,73,3,3,11,3,3,105337,1951,3,9241,3,5,0,3,181,0,3] [(4311744511,(Tree.step 4311744512 22197024819 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,5,0,3,181,0,3,7,3] [(4328587261,(Tree.step 4328587262 26007500163 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,5,0,3,7,3,54151,3] [(8345581561,(Tree.step 8345581562 28549480388 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,3,5,7,3,54151,3,29] []))])),(8345581561,(Tree.step 8345581562 24022556347 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,3,5,3,181,7,3,29] []))])),(4328587261,(Tree.step 4328587262 20916652339 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,5,0,3,54151,3] [(8345581561,(Tree.step 8345581562 22635818417 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,3,5,54151,3,29] []))])),(8345581561,(Tree.step 8345581562 19539475909 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,3,5,3,181,29] []))])),(4311744511,(Tree.step 4311744512 19268505204 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,31,3,5,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 22076260929 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,31,3,5,7,3,54151,3] []))])),(4328587261,(Tree.step 4328587262 18158426405 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,3,31,3,5,54151,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node43 : Tree := (Tree.step 2164293632 12330840577 4 [3,7,0,3,3,102679,3,29,3,73,3,11,3,3,1951,0,3,0,3] [(4172790781,(Tree.step 4172790782 13630124951 4 [3,7,0,3,3,102679,29,3,73,3,11,3,1951,0,3,0] [(4311744511,(Tree.step 4311744512 16157072754 4 [7,3,3,102679,29,3,73,11,3,1951,3,0,3,0,7] [(4328587261,(Tree.step 4328587262 18217682193 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,11,3,3,105337,1951,3,0,3,7,3,54151,3] [(8345581561,(Tree.step 8345581562 19508122912 4 [7,3,3,13,102679,3,3,8353,73,3,11,3,3,105337,3,7,3,54151,3,29] []))])),(8345581561,(Tree.step 8345581562 17164030906 4 [7,3,102679,3,73,11,3,3,3,7,29] []))])),(4328587261,(Tree.step 4328587262 15171153041 4 [7,3,3,102679,29,3,73,11,3,1951,3,0,54151] [(8345581561,(Tree.step 8345581562 16116222072 4 [7,3,102679,3,73,11,3,3,54151] []))])),(8345581561,(Tree.step 8345581562 14388155410 4 [7,3,102679,3,73,11,3,3] []))])),(4311744511,(Tree.step 4311744512 14460384788 4 [7,3,3,102679,29,3,73,11,3,1951,3,0,3,7] [(4328587261,(Tree.step 4328587262 16089126416 4 [7,3,3,102679,29,3,73,11,3,1951,3,3,7,54151] []))])),(4328587261,(Tree.step 4328587262 13578628311 4 [7,3,3,102679,29,3,73,11,3,1951,3,54151] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node24 : Tree := (Tree.step 2086395392 9744407061 4 [0,3,7,3,0,3,0,3,102679,3,29,3,73,41,3,11,3,3,1951,0,3] [(2147483647,(Tree.step 2147483648 12348605780 4 [3,7,3,0,3,0,3,102679,3,29,3,73,41,3,11,3,3,1951,0,3,9241,3] [(2164293631,node26),(4172790781,(Tree.step 4172790782 13651834480 4 [3,7,0,3,3,102679,29,3,73,3,11,3,1951,9241,3,0] [(4311744511,(Tree.step 4311744512 16185734485 4 [7,3,3,102679,29,3,73,11,3,1951,3,3,0,7] [(8345581561,(Tree.step 8345581562 17196380113 4 [7,3,3,102679,3,73,11,3,3,3,5,7,29] []))])),(8345581561,(Tree.step 8345581562 14412348952 4 [7,3,102679,3,73,11,3,3] []))])),(4311744511,(Tree.step 4311744512 14483338655 4 [7,3,3,102679,29,3,73,11,3,1951,3,3,7] []))])),(2164293631,node43),(4172790781,(Tree.step 4172790782 10597794621 4 [3,7,0,3,3,102679,29,3,73,3,11,3,1951,0] [(4311744511,(Tree.step 4311744512 12377751270 4 [7,3,3,102679,29,3,73,11,3,1951,0,7] [(8345581561,(Tree.step 8345581562 12999703303 4 [7,3,102679,3,73,11,3,7] []))])),(8345581561,(Tree.step 8345581562 11083108229 4 [7,3,102679,3,73,11,3] []))])),(4311744511,(Tree.step 4311744512 11296793707 4 [7,3,3,102679,29,3,73,11,3,1951,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node23 : Tree := (Tree.step 289405304 8392753824 4 [233,3,0,3,3,239,3,0,7,3,0,3,3,13,3,29,7,3,0,3,79,3,149,3,7,3,41,3,47,3,5,3,1951] [(2086395391,node24),(2147483647,(Tree.step 2147483648 10368931953 4 [3,7,3,0,3,0,3,102679,3,29,3,73,3,79,149,3,41,3,11,3,3,1951,9241,3] [(2164293631,(Tree.step 2164293632 13055574607 4 [3,7,0,3,3,102679,3,29,3,73,3,79,149,3,3,11,3,3,1951,9241,3,0,3] [(4311744511,(Tree.step 4311744512 15245687310 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,3,3,0,3,7] [(4328587261,(Tree.step 4328587262 16951541836 4 [7,3,3,102679,29,3,73,79,3,3,1913,11,3,1951,3,3,7,54151] []))])),(4328587261,(Tree.step 4328587262 14368856915 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,3,54151] []))])),(4311744511,(Tree.step 4311744512 11966165289 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,3,7] []))])),(2164293631,(Tree.step 2164293632 10356403353 4 [3,7,0,3,3,102679,3,29,3,73,3,79,149,3,3,11,3,3,1951,0,3] [(4311744511,(Tree.step 4311744512 11950492434 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,0,3,7] [(4328587261,(Tree.step 4328587262 13041569820 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,7,54151] []))])),(4328587261,(Tree.step 4328587262 11222552605 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,54151] []))])),(4311744511,(Tree.step 4311744512 9617064027 4 [7,3,3,102679,29,3,73,79,3,11,3,1951,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node72 : Tree := (Tree.step 2147483648 4281719855 3 [3,0,3,5,3,107,9403,3,5,53593,41,0] [(2164293631,(Tree.step 2164293632 5545929582 4 [3,0,3,3,29,5,3,107,3,5,5,3,53593,3,0,9241,0] [(4172790781,(Tree.step 4172790782 5764840275 4 [3,0,3,29,3,5,3,3,9241,0] [(4311744511,(Tree.step 4311744512 6336308283 4 [3,29,5,3,0] [(4328587261,(Tree.step 4328587262 6597317462 4 [3,29,3] []))])),(4328587261,(Tree.step 4328587262 5992878978 4 [3,29,3] []))])),(4311744511,(Tree.step 4311744512 6086517263 4 [3,29,5,3,0] [(4328587261,(Tree.step 4328587262 6326962522 4 [3,29,3] []))])),(4328587261,(Tree.step 4328587262 5756661753 4 [3,29,3] []))])),(4172790781,(Tree.step 4172790782 5051021792 4 [3,0,3,29,3,5,3,3,9241] [(4311744511,(Tree.step 4311744512 5554315217 4 [3,29,5,3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 129568317 3498344575 3 [7,3,233,3,0,3,23,3,239,3,743,3,7,3,0,3,11,3,13,3,5,3,17,3,3,7,3,5,17,3,5,3,7,3,5,3,9403,3,5,3,23,3,5,0,3,37,3,13,3,7,3,0,3,0,3,7,3,41] [(134742007,(Tree.step 3374437707 104607568937 4 [3,7,3,31,3,0,3,13,3,11,3,102679,3,7,3,29,3,8353,3,241,73,3,23,3,5,3,13,3,5,3,0,3,5,3,107,3,5,3,17,3,3,5,3,17,3,5,3,17,3,5,3,13,3,5,3,53593,3,11,3,23,3,7,3,3,79,3,7,3,149,3,1913,3,30559,5,3,0,157,3,5,3,7,3] [(4311744511,node5),(7507656703,(Tree.step 7507656704 190011155196 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,5,3,17,3,5,3,17,3,5,3,13,3,5,3,146801,79,3,7,3,154669,3,1913,3,30559,3,19,3,5,3,7,3,3,5,5,3,7,3] [])),(58125671623,(Tree.step 58125671624 103889937785 4 [3,11,3,241,3,3,5,3,7,3] []))])),(234600007,node23),(2086395391,(Tree.step 2086395392 3729982120 3 [0,3,0,3,9403,3,5,41] [(2147483647,node72),(2164293631,(Tree.step 2164293632 4279434635 3 [3,5,3,107,5,53593,0] [(4172790781,(Tree.step 4172790782 5048227154 4 [3,0,3,29,3,5,3,3,0] [(4311744511,(Tree.step 4311744512 5551129076 4 [3,29,5,3,0] [(4328587261,(Tree.step 4328587262 5762264090 4 [3,29,3] []))])),(4328587261,(Tree.step 4328587262 5233172683 4 [3,29,3] []))]))]))])),(2147483647,(Tree.step 2147483648 3998745305 3 [3,0,3,5,3,107,9403,3,5,53593,41] [(2164293631,(Tree.step 2164293632 5154464321 4 [3,0,3,3,29,5,3,107,3,5,5,3,53593,3,149,3,9241,0] [(4311744511,(Tree.step 4311744512 5641701070 4 [3,29,5,3,0] [(4328587261,(Tree.step 4328587262 5847691292 4 [3,29,3] []))])),(4328587261,(Tree.step 4328587262 5336010015 4 [3,29,3] []))]))])),(2164293631,(Tree.step 2164293632 3996752090 3 [3,5,3,107,5,53593] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 14905205 372630129 3 [3,31,3,7,3,0,3,11,3,23,3,41,3,743,3,3,223,3,11,3,29,3,5,0,3,5,3,17,3,5,3,7,3,5,3,17,3,5,241,3,0,3,443,3,13,3] [(16842751,node3),(29326783,(Tree.step 30310254 757756363 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,5,3,7,3,5,3,17,3,5,3,443,3,13,3,7,5,3,13,3] [])),(234600007,(Tree.step 234600008 366078340 3 [3,23,3,11,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 3200103 80002582 3 [3,47,3,31,3,13,3,0,3,11,3,7,3,41,3,3,223,3,7,3,37,3,0,3,19,3,11,13,3,5,3,29,3,5,3,0,3,5,3,467,3,5,3,11,3,5,3,3,5,3,17,727,3,241] [(4074991,node2),(16842751,(Tree.step 16842752 106669952 3 [31,3,3,11,3,41,3,3,223,37,3,3,11,3,29,0,3,3,5,5,3,5,3,17,727,3,241,23,3] [(29326783,(Tree.step 29326784 123277153 3 [31,3,3,11,41,3,3,223,37,3,3,11,5,3,3,17,727,3,23,3,5,3] []))])),(29326783,(Tree.step 29326784 89801626 3 [31,3,3,11,41,3,3,223,37,3,3,11,5,3,3,17,727,3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 16363 310911 2 [3,7,3,0,3,0,3,11,3,0,7,3,19,3,7,3,3,5,3,0] [(16447,node1),(131071,(Tree.step 131072 392657 2 [3,3,0,7,3,3,0,11] [(228223,(Tree.step 228224 427697 2 [3,0,3,3,11] [(263167,(Tree.step 263168 507720 2 [3,67,5] []))])),(263167,(Tree.step 263168 462943 2 [3,3] []))])),(228223,(Tree.step 228224 334924 2 [3,0,3,3] [(263167,(Tree.step 263168 396753 2 [3] []))])),(263167,(Tree.step 263168 366420 2 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked24 : validate floorMass ceilMass 8 [2086395391,234600007,16842751,4074991,16447,1783,991,223,31,7] [2086395391,234600007,16842751] 2086395392 node24=true := by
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
set_option maxHeartbeats 4000000 in
private theorem checked23 : validate floorMass ceilMass 9 [234600007,16842751,4074991,16447,1783,991,223,31,7] [234600007,16842751,4074991] 234600008 node23=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked24
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : validate floorMass ceilMass 10 [16842751,4074991,16447,1783,991,223,31,7] [16842751,4074991,16447,1783] 16842752 node3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact checked23
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 11 [4074991,16447,1783,991,223,31,7] [4074991,16447,1783] 4074992 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked3
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 12 [16447,1783,991,223,31,7] [16447,1783,991] 16448 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 13 [1783,991,223,31,7] [1783,991] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {1783,991,223,31,7} {1783,991}) (after : ∀p∈Y\{1783,991,223,31,7},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 13 [1783,991,223,31,7] [1783,991] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J845

end

section

/- Arithmetic witnesses for the 991 source at index 889. -/

namespace OMA.Weight257.Foundation991J889
open Finset OMA.Weight257Window

def target : ℚ := (257:ℚ)^889/2^((257^889:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 6543785/6542768
private def ceilMass : ℚ := 32172/32167


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node4 : Tree := (Tree.step 263168 1159938 2 [0,3,3,29,3,0,3,3,13,0,3,107,3] [(524221,(Tree.step 524222 1296549 2 [0,3,3,29,0,3,3,13,107,3,17] [(524287,(Tree.step 524288 1609572 2 [3,3,29,0,3,13,107,3,17,0] [(528391,(Tree.step 528392 2016618 2 [3,29,3,13,3,17,0,11] [(1048573,(Tree.step 1048574 2184681 2 [3,7,29,3,3,0,3,3,5,3,11,3,5] [(2113567,(Tree.step 2113568 2461215 2 [] []))]))])),(1048573,(Tree.step 1048574 1724676 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1607905 2 [3,29,3,13,3,17,11] []))])),(524287,(Tree.step 524288 1420008 2 [3,3,29,0,3,13,3,107,3,0] [(528391,(Tree.step 528392 1747693 2 [3,29,3,13,3,3,0,11] [(1048573,(Tree.step 1048574 1872533 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1508848 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1418711 2 [3,29,3,13,3,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 262112 867414 2 [3,0,0,3,3,0,11,3,0] [(263167,node4),(524221,(Tree.step 524222 950160 2 [0,3,0,3] [(524287,(Tree.step 524288 1160905 2 [3,3,29,0,3,13,17,0] [(528391,(Tree.step 528392 1420032 2 [3,29,3,13,17,0,11] [(1048573,(Tree.step 1048574 1508874 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1225514 2 [3,29,3] []))])),(528391,(Tree.step 528392 1159955 2 [3,29,3,13,17,11] []))])),(524287,(Tree.step 524288 1050163 2 [3,3,0,13,3,0] [(528391,(Tree.step 528392 1270409 2 [3,29,3,13,3,0,11] [(1048573,(Tree.step 1048574 1341051 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1102754 2 [3,29,3] []))])),(528391,(Tree.step 528392 1049385 2 [3,13,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node28 : Tree := (Tree.step 263168 958049 2 [0,3,3,0,3,3,107] [(524287,(Tree.step 524288 1149297 2 [3,3,29,0,3,0,13,107,3,0] [(528391,(Tree.step 528392 1379712 2 [3,29,3,0,13,3,0,11] [(1048447,(Tree.step 1048448 1456373 2 [3,29,3,13,3,0,11] [(1048573,(Tree.step 1048574 1542042 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1456363 2 [3,29,3,3,11] []))])),(1048447,(Tree.step 1048448 1206814 2 [3,29,3,13,3,0] [(1048573,(Tree.step 1048574 1270383 2 [3,29,3,3] []))])),(1048573,(Tree.step 1048574 1206807 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1148447 2 [3,29,3,0,13,3,11] [(1048447,(Tree.step 1048448 1205877 2 [3,29,3,13,3,11] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 131072 738745 2 [3,0,3,0,3,7,3,0,0,3,11,3] [(262111,node3),(263167,node28),(524287,(Tree.step 524288 881907 2 [3,0] [(528391,(Tree.step 528392 1049292 2 [3,0,13,0] [(1048447,(Tree.step 1048448 1097027 2 [3,29,3,13,0,11] [(1048573,(Tree.step 1048574 1149306 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1097021 2 [3,29,3,11] []))]))])),(528391,(Tree.step 528392 881359 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node46 : Tree := (Tree.step 263168 738331 2 [0,3,3,0,0,107] [(524221,(Tree.step 524222 797443 2 [0,3,0,107] [(524287,(Tree.step 524288 958079 2 [3,0,107] [(528391,(Tree.step 528392 1148487 2 [3,29,3,3,17,0,11] [(1048573,(Tree.step 1048574 1205913 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 957432 2 [] []))])),(524287,(Tree.step 524288 881375 2 [3,0,107] [(528391,(Tree.step 528392 1048604 2 [3,3,0] [(1048573,(Tree.step 1048574 1096269 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 880827 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 29986 509768 2 [7,3,0,3,3,11,3,0,7,3,3,7,3,0] [(131071,node2),(262111,(Tree.step 262112 575619 2 [3,0,0,3,3,0,0] [(263167,node46),(524221,(Tree.step 524222 615365 2 [0,3,0] [(524287,(Tree.step 524288 738764 2 [3,0] [(528391,(Tree.step 528392 881385 2 [] []))])),(528391,(Tree.step 528392 738339 2 [] []))])),(524287,(Tree.step 524288 687753 2 [3,0] [(528391,(Tree.step 528392 816050 2 [] []))])),(528391,(Tree.step 528392 687385 2 [] []))])),(263167,(Tree.step 263168 643004 2 [0,3,3,0,3,107] [(524287,(Tree.step 524288 759726 2 [3,0,107] [(528391,(Tree.step 528392 893237 2 [] []))])),(528391,(Tree.step 528392 759319 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 6434 96517 2 [0,3,7,3,3,0,3,11] [(8191,node1),(16447,(Tree.step 16448 179659 2 [7,3,0,3,11,3,7,7,3,5] [(131071,(Tree.step 131072 218403 2 [3,7,5] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 9 [131071,8191] [131071,8191] 131072 node2=true := by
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
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 10 [8191] [8191] 8192 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 11 [] [] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y (∅:Finset ℕ) (∅:Finset ℕ)) (after : ∀p∈Y\(∅:Finset ℕ),608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 11 [] [] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J889

end

section

/- Arithmetic witnesses for the 991 source at index 933. -/

namespace OMA.Weight257.Foundation991J933
open Finset OMA.Weight257Window

def target : ℚ := (2:ℚ)^((257^933:ℕ).log2+1)/257^933
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 6885944/4087897
private def ceilMass : ℚ := 60582/35965


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node5 : Tree := (Tree.step 524222 1491371 2 [0,3,3,29,0,3,17,3,3,163,3,13,107,3,17] [(524287,(Tree.step 524288 1849835 2 [3,3,29,0,3,17,3,3,163,13,107,3,17,0] [(528391,(Tree.step 528392 2323140 2 [3,7,29,3,3,0,17,3,3,163,13,3,3,5,17,3,0,3,11,3] [(1048573,(Tree.step 1048574 2530809 2 [3,7,29,3,3,0,3,11,163,3,0,3,3,5,3,11,3,5] [(2113567,(Tree.step 2113568 2844421 2 [11,3,0] [(2509861,(Tree.step 2509862 2960099 2 [] []))])),(2509861,(Tree.step 2509862 2628991 2 [] []))])),(2113567,(Tree.step 2113568 2601114 2 [11,3,0] [(2509861,(Tree.step 2509862 2697513 2 [] []))]))])),(1048573,(Tree.step 1048574 1990279 2 [3,29,3,3,163,3] []))])),(528391,(Tree.step 528392 1847809 2 [3,29,3,17,3,3,163,13,3,17,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 262112 993874 2 [3,0,0,3,3,0,3,17,17,3,11,3,0] [(263167,(Tree.step 263168 1327207 2 [0,3,3,29,3,0,3,3,17,3,17,3,163,3,13,0,3,107,3] [(524221,node5),(524287,(Tree.step 524288 1621029 2 [3,3,29,0,3,17,3,3,163,13,3,107,3,0] [(528391,(Tree.step 528392 1995598 2 [3,29,3,17,3,3,163,13,3,3,0,11] [(1048573,(Tree.step 1048574 2146928 2 [3,7,29,3,3,0,3,163,3,13,3,5,11,3,5] [(2113567,(Tree.step 2113568 2396104 2 [] []))]))])),(1048573,(Tree.step 1048574 1727876 2 [3,29,3,3,163,3] []))])),(528391,(Tree.step 528392 1619474 2 [3,29,3,17,3,3,163,13,3,3,11] []))])),(524221,(Tree.step 524222 1092506 2 [0,3,3,29,0,3,17,3,3,13,17] [(524287,(Tree.step 524288 1328363 2 [3,3,29,0,3,17,3,3,163,13,17,0] [(528391,(Tree.step 528392 1621057 2 [3,29,3,17,3,3,163,13,17,0,11] [(1048573,(Tree.step 1048574 1727908 2 [3,29,3,3,163,11] []))])),(1048573,(Tree.step 1048574 1405792 2 [3,29,3,3,163] []))])),(528391,(Tree.step 528392 1327227 2 [3,29,3,17,3,3,163,13,17,11] []))])),(524287,(Tree.step 524288 1196538 2 [3,3,29,0,3,17,3,13,3,0] [(528391,(Tree.step 528392 1442617 2 [3,29,3,17,3,3,163,13,3,0,11] [(1048573,(Tree.step 1048574 1526630 2 [3,29,3,3,163,11] []))])),(1048573,(Tree.step 1048574 1259001 2 [3,29,3,3,163] []))])),(528391,(Tree.step 528392 1195616 2 [3,29,3,17,3,13,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node33 : Tree := (Tree.step 263168 1087740 2 [0,3,3,29,3,0,3,3,17,17,3,3,0,29,3,3,13,107,3] [(524287,(Tree.step 524288 1299549 2 [3,3,29,0,3,17,3,3,163,0,3,353,13,107,3,0] [(528391,(Tree.step 528392 1556651 2 [3,29,3,17,3,3,163,0,3,353,13,3,0,11] [(1048447,(Tree.step 1048448 1647231 2 [3,29,3,3,163,13,3,0,11] [(1048573,(Tree.step 1048574 1748991 2 [3,29,3,3,163,3,11] []))])),(1048573,(Tree.step 1048574 1647219 2 [3,29,3,3,163,353,3,11] []))])),(1048447,(Tree.step 1048448 1367341 2 [3,29,3,3,163,13,3,0] [(1048573,(Tree.step 1048574 1442586 2 [3,29,3,3,163,3] []))])),(1048573,(Tree.step 1048574 1367332 2 [3,29,3,3,163,353,3] []))])),(528391,(Tree.step 528392 1298549 2 [3,29,3,17,3,3,163,0,3,353,13,3,11] [(1048447,(Tree.step 1048448 1366234 2 [3,29,3,3,163,13,3,11] []))])),(1048447,(Tree.step 1048448 1139122 2 [3,29,3,13,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 131072 841867 2 [3,0,3,0,3,7,3,0,317,3,17,3,17,3,0,3,29,3,11,3] [(262111,node3),(263167,node33),(524287,(Tree.step 524288 998383 2 [3,0,17,3,3] [(528391,(Tree.step 528392 1182326 2 [3,29,3,17,3,0,3,13,0,11] [(1048447,(Tree.step 1048448 1238177 2 [3,29,3,13,0,11] [(1048573,(Tree.step 1048574 1299559 2 [3,29,3,3,163,11] []))])),(1048573,(Tree.step 1048574 1238170 2 [3,29,3,11] []))]))])),(528391,(Tree.step 528392 997741 2 [17,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node52 : Tree := (Tree.step 263168 841382 2 [0,3,3,0,3,17,17,3,0,107] [(524221,(Tree.step 524222 911008 2 [0,3,0,17,3,107] [(524287,(Tree.step 524288 1087775 2 [3,3,29,0,3,17,3,107,3,17,0] [(528391,(Tree.step 528392 1298595 2 [3,29,3,17,3,3,163,3,17,0,11] [(1048573,(Tree.step 1048574 1366277 2 [3,29,3,3,163,3,11] []))])),(1048573,(Tree.step 1048574 1139155 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1087013 2 [3,29,3,17,3,3,17,11] []))])),(524287,(Tree.step 524288 997759 2 [3,0,17,3,107] [(528391,(Tree.step 528392 1181522 2 [3,29,3,17,3,3,3,0,11] [(1048573,(Tree.step 1048574 1237288 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 997119 2 [17,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 30699 583291 2 [7,3,0,3,0,3,11,3,0,3,7,3,0,167,3,317,3,3,7,3,17,3,7,3,0,3,29] [(131071,node2),(262111,(Tree.step 262112 660670 2 [3,0,0,3,3,0,3,17,17,3,0] [(263167,node52),(524221,(Tree.step 524222 707605 2 [0,3,0,17,3] [(524287,(Tree.step 524288 841890 2 [3,0,17,3] [(528391,(Tree.step 528392 997771 2 [17,3] []))])),(528391,(Tree.step 528392 841391 2 [17,3] []))])),(524287,(Tree.step 524288 782081 2 [3,0,17,3] [(528391,(Tree.step 528392 921513 2 [17,3] []))])),(528391,(Tree.step 528392 781650 2 [17,3] []))])),(263167,(Tree.step 263168 729824 2 [0,3,3,0,3,17,17,3,3,29,3,107] [(524287,(Tree.step 524288 856076 2 [3,0,17,3,3,107] [(528391,(Tree.step 528392 1001030 2 [17,3,3] []))])),(528391,(Tree.step 528392 855604 2 [17,3,3] []))])),(524287,(Tree.step 524288 684785 2 [3,0,17,3,3] [(528391,(Tree.step 528392 799331 2 [17,3,3] []))])),(528391,(Tree.step 528392 684455 2 [17,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node78 : Tree := (Tree.step 23445 445461 2 [7,3,0,3,3,11,3,0,7,3,7,3,5,3,11,3,7,3] [(131071,(Tree.step 131072 599601 2 [3,0,3,0,3,7,3,0,5,3,17,7,3,11,3] [(263167,(Tree.step 263168 736624 2 [0,3,3,0,17,3,31,3,107] [(524287,(Tree.step 524288 852769 2 [3,0,17,31,107] [(528391,(Tree.step 528392 984548 2 [31] []))])),(528391,(Tree.step 528392 852339 2 [31] []))])),(524287,(Tree.step 524288 694528 2 [3,0,17,31] [(528391,(Tree.step 528392 800678 2 [31] []))])),(528391,(Tree.step 528392 694217 2 [31] []))])),(263167,(Tree.step 263168 540502 2 [0,3,3,0,17,3,107] [(524287,(Tree.step 524288 622538 2 [3,0,17,107] [(528391,(Tree.step 528392 713204 2 [31] []))])),(528391,(Tree.step 528392 622289 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 6466 109931 2 [0,3,7,3,3,0,3,11,71,3,167,3,3,0,3,7] [(8191,node1),(16447,(Tree.step 16448 202452 2 [7,3,0,3,11,3,7,3,167,3,317,0,3,7,3,7,3,5] [(19531,node78),(131071,(Tree.step 131072 243560 2 [3,7,317,3,5] []))])),(19531,(Tree.step 19532 164334 2 [7,3,0,3,11,3,7,11,3,7] [(131071,(Tree.step 131072 198288 2 [3,7,7] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 10 [131071,8191,19,5,3] [131071,8191,19] 131072 node2=true := by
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
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 11 [8191,19,5,3] [8191,19] 8192 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 12 [19,5,3] [19] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {19,5,3} {19}) (after : ∀p∈Y\{19,5,3},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 12 [19,5,3] [19] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J933

end

section

/- Arithmetic witnesses for the 991 source at index 1209. -/

namespace OMA.Weight257.Foundation991J1209
open Finset OMA.Weight257Window

def target : ℚ := (2:ℚ)^((257^1209:ℕ).log2+1)/257^1209
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 9206414207/8015093376
private def ceilMass : ℚ := 272708749/237419916


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 2147483648 9050171609 4 [3,7,3,0,3,0,3,102679,3,29,3,73,5,3,3,0,107,3,13,3,7,3,163,3,5,9241,3] [(2164293631,(Tree.step 2164293632 11304319293 4 [3,7,0,3,3,102679,3,29,3,73,5,3,3,0,107,3,13,3,3,163,3,5,9241,3,0,3] [(4311744511,(Tree.step 4311744512 13145368234 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,3,0,3,7] [(4328587261,(Tree.step 4328587262 14477699424 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,3,7,54151] [(7507656703,(Tree.step 7507656704 15376226080 4 [7,3,102679,3,73,3,163,3,7,54151,5] []))])),(7507656703,(Tree.step 7507656704 13881921204 4 [7,3,102679,3,73,3,163,3,3,7] []))])),(4328587261,(Tree.step 4328587262 12344241765 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,3,54151] [(7507656703,(Tree.step 7507656704 13035644052 4 [7,3,102679,3,73,3,163,3,54151] []))])),(7507656703,(Tree.step 7507656704 11881413097 4 [7,3,102679,3,73,3,163,3,3] []))])),(4311744511,(Tree.step 4311744512 10429161895 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,3,7] [(7507656703,(Tree.step 7507656704 10918425987 4 [7,3,102679,3,73,3,163,3,7] []))])),(7507656703,(Tree.step 7507656704 9442680695 4 [7,3,102679,3,73,3,163,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 272478048 7356907309 4 [233,3,0,3,3,239,3,0,7,3,0,3,3,13,3,29,3,17,3,5,7,3,5,3,3,5,3,107,3,8941,3,13,1499,3,7,3,5,3,7,3] [(2147483647,node2),(2164293631,(Tree.step 2164293632 9039968161 4 [3,7,0,3,3,102679,3,29,3,73,5,3,3,0,107,3,13,3,3,163,3,5,0,3] [(4311744511,(Tree.step 4311744512 10416487412 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,0,3,7] [(4328587261,(Tree.step 4328587262 11293141345 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,7,54151] [(7507656703,(Tree.step 7507656704 11869065355 4 [7,3,102679,3,73,3,163,7,54151] []))])),(7507656703,(Tree.step 7507656704 10904535203 4 [7,3,102679,3,73,3,163,3,7] []))])),(4328587261,(Tree.step 4328587262 9741502043 4 [7,3,3,102679,29,3,73,3,0,3,3,163,5,54151] [(7507656703,(Tree.step 7507656704 10197779639 4 [7,3,102679,3,73,3,163,54151] []))])),(7507656703,(Tree.step 7507656704 9431573543 4 [7,3,102679,3,73,3,163,3] []))])),(4311744511,(Tree.step 4311744512 8434901849 4 [3,29,3,0,3,5] [(7507656703,(Tree.step 7507656704 8774853784 4 [7,3,102679,3,73,3,163,7] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node25 : Tree := (Tree.step 744007 14136138 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,17,3,5,0,3,5,3] [(1048573,(Tree.step 2561496 58914412 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,5,3,0,3,3,7,3,5] [(16842751,(Tree.step 16842752 75523194 3 [31,3,3,11,3,41,3,3,223,0,3,5,3,23,3] [(29212543,(Tree.step 29212544 84233999 3 [31,3,3,11,41,3,3,223,5,3,23,3,5] []))])),(29212543,(Tree.step 29212544 64576816 3 [31,3,41,3,5,5] []))])),(2113567,(Tree.step 2113568 28704633 3 [3,47,3,13,3,0,3,7,3,3,5,3,5,3,0,47,3,5] [(16777183,(Tree.step 16777184 30813419 3 [3,0,3,0,5] [(16842751,(Tree.step 16842752 35906062 3 [31,3,3,41,3,0,5,3,5,23] [(29212543,(Tree.step 29212544 37618588 3 [31,3,41,3,3,5,23] []))])),(29212543,(Tree.step 29212544 32170769 3 [] []))])),(16842751,(Tree.step 16842752 33268977 3 [3,0,5] [(29212543,(Tree.step 29212544 34734058 3 [31,3,41,3,3,3,23] []))]))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node43 : Tree := (Tree.step 524288 10904101 2 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,5,3,13,3,3,17,3,5,107,3,5,3,7,0,3,5,3] [(528391,(Tree.step 29988805 809697730 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,29,3,5,3,3,5,3,7,17,3,5,3,13,3,5,3,5,3,3,5,3,7,3,3,5,3,13,3,3257,3,3,83] [])),(1048573,(Tree.step 1048574 25714741 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,13,3,5,17,3,5,3,3,5,3,7,3,5,3,7,3] [(2113567,(Tree.step 2113568 54100459 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,13,3,5,3,3,5,3,0,3,7,3,5,3,7,3,5,47,3,5,3] [(16842751,(Tree.step 16842752 65954232 3 [31,3,3,41,3,3,29,0,3,5,5,5,3,23] [(29326783,(Tree.step 29326784 71498955 3 [31,3,3,11,41,3,3,223,5,3,5,3,3,17,23,3,5] []))])),(29326783,(Tree.step 29326784 58067884 3 [31,3,41,3,5,5,3] []))])),(16842751,(Tree.step 16842752 29578268 3 [3,3,0] [(29326783,(Tree.step 29326784 30726027 3 [] []))]))])),(2113567,(Tree.step 2113568 15832068 2 [3,47,13,3,3,7,13,3,5,3,5,3,3,7,5,3,47,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 131008 2227151 2 [0,3,0,3,7,3,0,3,29,3,7,3,0,3,0,0,3,5,3,3,17] [(131071,node1),(228223,(Tree.step 307558 5228486 2 [0,3,7,3,3,29,3,13,0,3,0,3,5,3,17,3] [(524287,node25),(528391,(Tree.step 735896 13982029 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,17,3,5,11,3,29,3] [(2113567,(Tree.step 2113568 28224545 3 [3,47,3,13,3,0,3,7,3,3,5,3,29,3,83,47,3,5] [(16842751,(Tree.step 16842752 32672572 3 [3,0,83,5] [(29212543,(Tree.step 29212544 34084481 3 [31,3,41,3,3,3,23] []))]))]))])),(2113567,(Tree.step 2113568 6838745 2 [3,13,3,3,47] []))])),(263167,(Tree.step 263168 4956659 2 [0,3,7,3,3,29,3,13,3,0,3,0,3,3,5,3,13,3,17,3,107,3,5,3] [(524287,node43),(528391,(Tree.step 528392 10820865 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,13,3,3,17,3,5,3,5,3,7,11,3,29,3] [(2113567,(Tree.step 2113568 15672251 2 [3,47,13,3,3,7,13,3,5,3,5,3,3,7,29,3,47,3] []))])),(2113567,(Tree.step 2113568 6249822 2 [3,13,3,13,3,3,47] []))])),(524287,(Tree.step 524288 3318353 2 [3,7,3,29,3,0,3,0,5,3,3,17,0,3] [(528391,(Tree.step 528392 5478447 2 [3,7,3,29,3,13,3,0,3,5,3,13,3,17,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 7292861 2 [3,7,3,29,3,13,3,0,3,3,13,17,3,11,3,29,5,3] [(2113567,(Tree.step 2113568 9557864 2 [3,47,13,3,3,7,13,3,3,5,29,3,3,7,47,3] []))])),(2113567,(Tree.step 2113568 6845094 2 [3,13,3,13,3,5,29,47] []))])),(1048573,(Tree.step 1048574 3981510 2 [3,7,29,3,3,0,3,13,17,3,5] [(2113567,(Tree.step 2113568 4884939 2 [3,13,3,13,3,3,47] []))])),(2113567,(Tree.step 2113568 3998019 2 [13,3] []))])),(528391,(Tree.step 528392 3309789 2 [3,7,29,3,3,0,5,3,3,17,11,3] [(2113567,(Tree.step 2113568 3986774 2 [13,3] []))])),(2113567,(Tree.step 2113568 2653653 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 8 [1783,223,7] [1783] 608 node0=true := by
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
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {1783,223,7} {1783}) (after : ∀p∈Y\{1783,223,7},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 8 [1783,223,7] [1783] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1209

end

section

/- Arithmetic witnesses for the 991 source at index 1253. -/

namespace OMA.Weight257.Foundation991J1253
open Finset OMA.Weight257Window

def target : ℚ := (257:ℚ)^1253/2^((257^1253:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 17931608/17350109
private def ceilMass : ℚ := 193378/187107


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node5 : Tree := (Tree.step 524288 2898116 2 [3,7,3,29,3,0,3,0,5,3,17,3,5,13,3,107,3,5,0,3] [(528391,(Tree.step 528392 4009645 2 [3,7,29,3,3,0,5,3,3,5,13,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 4671208 2 [3,7,3,29,3,13,3,0,3,3,1367,3,3,5,3,3,0,3,5,3,11,3,29,5,3] [(2113567,(Tree.step 2113568 5464525 2 [3,13,3,1367,3,3,0,3,29,3,47] [(4194271,(Tree.step 4194272 5721572 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 4872178 2 [3,13,3,3,3,29,3] []))])),(2113567,(Tree.step 2113568 4632120 2 [3,13,3,1367,3,3,0,3,5,29,47] [(4194271,(Tree.step 4194272 4815506 2 [3,13,3,3,3,5,29,47] []))]))])),(1048573,(Tree.step 1048574 3258340 2 [3,7,29,3,3,0,3,3,5,3,3,5,5] [(2113567,(Tree.step 2113568 3750266 2 [] []))])),(2113567,(Tree.step 2113568 3311598 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 131072 1465103 2 [3,0,3,3,0,3,29,7,3,0,3,29,3,5,5,3,17,3,11,3,13] [(263167,(Tree.step 263168 2183482 2 [0,3,7,3,29,3,3,0,3,0,3,5,3,17,3,5,3,13,3,107,3,5] [(524287,node5),(528391,(Tree.step 528392 2893148 2 [3,7,29,3,3,0,5,3,3,5,13,3,3,5,11,3] [(2113567,(Tree.step 2113568 3305592 2 [] []))])),(2113567,(Tree.step 2113568 2484965 2 [] []))])),(524287,(Tree.step 524288 1850938 2 [3,3,29,0,3,5,17,3,13,0] [(528391,(Tree.step 528392 2373355 2 [3,7,29,3,3,0,5,3,3,5,13,3,0,3,11,3] [(1048573,(Tree.step 1048574 2609620 2 [3,7,29,3,3,0,3,3,5,3,11,3,5] [(2113567,(Tree.step 2113568 2964815 2 [] []))])),(2113567,(Tree.step 2113568 2683768 2 [] []))])),(1048573,(Tree.step 1048574 2004801 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1848734 2 [3,29,3,5,3,13,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 45531 865100 2 [3,0,3,0,11,3,0,3,7,3,0,5,3,29,3,3,5,3,17] [(131071,node3),(263167,(Tree.step 263168 1156197 2 [0,3,3,29,3,0,3,3,5,17,3,107,3] [(524287,(Tree.step 524288 1414891 2 [3,3,29,0,3,5,17,3,107,3,0] [(528391,(Tree.step 528392 1740565 2 [3,29,3,5,3,3,0,11] [(1048573,(Tree.step 1048574 1864352 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1503071 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1413603 2 [3,29,3,5,3,3,11] []))])),(524287,(Tree.step 524288 1047095 2 [3,0,5,17] [(528391,(Tree.step 528392 1266312 2 [3,29,3,5,3,0,11] [(1048573,(Tree.step 1048574 1336486 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 1046322 2 [5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 12083 205414 2 [3,7,3,0,0,3,11,3,7,83,3,5,3] [(16447,node2),(131071,(Tree.step 131072 252891 2 [3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node41 : Tree := (Tree.step 524288 2008560 2 [3,3,29,0,3,3,107,3,13,107,3,0] [(528391,(Tree.step 528392 2558222 2 [3,7,29,3,3,0,3,0,107,3,3,233,13,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 2812344 2 [3,7,29,3,3,0,0,3,233,3,3,5,11,3,5] [(2029567,(Tree.step 2029568 2964487 2 [7,3,0,233,3,5,3,5] [(2113567,(Tree.step 2113568 3358547 2 [] []))])),(2113567,(Tree.step 2113568 3177246 2 [] []))])),(2029567,(Tree.step 2029568 2683499 2 [7,3,0,233,3,5,3,3] [(2113567,(Tree.step 2113568 3024501 2 [] []))])),(2113567,(Tree.step 2113568 2876678 2 [] []))])),(1048573,(Tree.step 1048574 2175226 2 [3,7,29,3,3,0,0,3,233,3,3,5,5] [(2029567,(Tree.step 2029568 2272656 2 [7,3,0,233,3,5,5] [(2113567,(Tree.step 2113568 2564781 2 [] []))])),(2113567,(Tree.step 2113568 2450107 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node38 : Tree := (Tree.step 38785 736915 2 [3,0,3,0,11,3,0,3,7,3,0,3,7,3,67,3,3,7,3,19] [(131071,(Tree.step 131072 1156778 2 [3,0,3,3,0,3,29,7,3,0,3,3,67,3,3,107,3,19,3,11,3,13] [(263167,(Tree.step 263168 1602334 2 [0,3,3,29,3,0,3,67,3,3,107,19,3,3,13,107,3] [(524287,node41),(528391,(Tree.step 528392 2006172 2 [3,29,3,3,107,3,13,3,11] []))])),(524287,(Tree.step 524288 1415684 2 [3,3,29,0,3,3,107,3,13,0] [(528391,(Tree.step 528392 1741670 2 [3,29,3,3,107,3,13,0,11] [(1048573,(Tree.step 1048574 1865620 2 [3,29,3,11] []))])),(1048573,(Tree.step 1048574 1503967 2 [3,29,3] []))])),(528391,(Tree.step 528392 1414395 2 [3,29,3,3,107,3,13,11] []))])),(263167,(Tree.step 263168 955266 2 [0,3,3,0,67,3,19,107] [(524287,(Tree.step 524288 1145641 2 [3,3,29,0,3,3,107,3,107,3,0] [(528391,(Tree.step 528392 1374867 2 [3,29,3,3,107,3,3,0,11] [(1048573,(Tree.step 1048574 1450965 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1202777 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1144797 2 [3,29,3,3,107,3,3,11] []))])),(524287,(Tree.step 524288 879549 2 [3,0] [(528391,(Tree.step 528392 1046244 2 [3,107] []))])),(528391,(Tree.step 528392 879003 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node76 : Tree := (Tree.step 1048574 7034156 2 [3,7,3,29,3,13,3,0,3,0,3,3,0,3,5,3,3,0,3,5,3,3,41,11,3,29,5,3] [(2029567,(Tree.step 2029568 7988925 2 [7,3,3,13,0,3,5,3,3,0,5,3,3,41,3,29,5,3,13] [(2113567,(Tree.step 2113568 9819783 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,29,3,3,7,13,3,47,3] [(4194271,(Tree.step 4194272 10621996 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,3,47,3,7] []))])),(4194271,(Tree.step 4194272 8550523 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,3,7] []))])),(2113567,(Tree.step 2113568 8494063 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,0,3,3,7,41,3,29,3,3,7,47,3] [(4074991,(Tree.step 4074992 9106375 2 [3,47,13,3,3,7,3,11,3,0,3,3,7,41,3,29,3,3,7,47,3,7] [(4194271,(Tree.step 4194272 9792189 2 [3,47,13,3,3,7,3,11,3,3,7,3,29,3,3,7,47,3,7,7] []))])),(4194271,(Tree.step 4194272 9087744 2 [3,47,13,3,3,7,7,3,3,11,3,3,7,3,29,3,3,7,47,3,7] []))])),(4074991,(Tree.step 4074992 7479351 2 [3,13,3,3,0,3,41,29,3] [(4194271,(Tree.step 4194272 7969394 2 [3,13,3,3,3,29,3] []))])),(4194271,(Tree.step 4194272 7465913 2 [3,13,3,3,3,29,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node75 : Tree := (Tree.step 528392 5712692 2 [3,7,3,29,3,13,3,0,3,3,0,3,107,3,0,3,5,3,13,3,0,3,5,3,17,3,41,0,3,5,11,3,29] [(1048573,node76),(2029567,(Tree.step 2029568 6326765 2 [7,3,3,13,0,3,5,3,3,0,5,3,3,41,3,5,3,29,13] [(2113567,(Tree.step 2113568 7541537 2 [3,13,3,3,0,3,41,5,29,13,47] [(4194271,(Tree.step 4194272 8005892 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 6673907 2 [3,13,3,3,3,5,29] []))])),(2113567,(Tree.step 2113568 6734324 2 [3,13,3,3,0,3,0,3,41,5,29,47] [(4074991,(Tree.step 4074992 7113544 2 [3,13,3,3,0,3,41,5,29,47] [(4194271,(Tree.step 4194272 7525250 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 7102170 2 [3,13,3,3,3,5,29,47] []))])),(4074991,(Tree.step 4074992 6002877 2 [3,13,3,3,0,3,41,5,29] [(4194271,(Tree.step 4194272 6314510 2 [3,13,3,3,3,5,29] []))])),(4194271,(Tree.step 4194272 5994218 2 [3,13,3,3,3,5,29] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node99 : Tree := (Tree.step 1048574 4488574 2 [3,7,3,29,3,13,3,0,3,0,3,3,0,3,5,3,3,0,3,5,3,3,41,5,3] [(2029567,(Tree.step 2029568 4889038 2 [7,3,3,13,0,3,5,3,3,0,5,3,3,41,5,3,13] [(2113567,(Tree.step 2113568 5743227 2 [3,13,3,3,0,3,41,3,13,47] [(4194271,(Tree.step 4194272 6027845 2 [3,13,3,3,3,3,47] []))])),(4194271,(Tree.step 4194272 5109632 2 [3,13,3,3,3,3] []))])),(2113567,(Tree.step 2113568 5232635 2 [3,13,3,3,0,3,0,3,41,3,47] [(4074991,(Tree.step 4074992 5475064 2 [3,13,3,3,0,3,41,3,47] [(4194271,(Tree.step 4194272 5733126 2 [3,13,3,3,3,3,47] []))])),(4194271,(Tree.step 4194272 5467859 2 [3,13,3,3,3,3,47] []))])),(4074991,(Tree.step 4074992 4679478 2 [3,13,3,3,0,3,41,3] [(4194271,(Tree.step 4194272 4881176 2 [3,13,3,3,3,3] []))])),(4194271,(Tree.step 4194272 4673825 2 [3,13,3,3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node74 : Tree := (Tree.step 524288 3874330 2 [3,7,3,29,3,0,3,0,3,0,107,3,17,3,5,13,3,107,3,5,17,3,0,3] [(528391,node75),(1048573,node99),(2029567,(Tree.step 2029568 4169090 2 [7,3,0,5,3,5,3,3,13] [(2113567,(Tree.step 2113568 4830837 2 [3,13,3,3,0,3,41,5,13,47] [(4194271,(Tree.step 4194272 5030634 2 [3,13,3,3,3,5,47] []))]))])),(2113567,(Tree.step 2113568 4464412 2 [3,13,3,3,0,3,0,3,41,5,47] [(4074991,(Tree.step 4074992 4639690 2 [3,13,3,3,0,3,41,5,47] [(4194271,(Tree.step 4194272 4823688 2 [3,13,3,3,3,5,47] []))])),(4194271,(Tree.step 4194272 4634516 2 [3,13,3,3,3,5,47] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node73 : Tree := (Tree.step 524222 2816492 2 [0,3,7,3,29,3,0,3,0,3,0,107,3,17,3,5,3,13,3,107,3,5,17,3] [(524287,node74),(528391,(Tree.step 528392 3866111 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,3,5,17,3,11,3] [(2029567,(Tree.step 2029568 4159575 2 [7,3,0,5,3,5,3,3,13] [(2113567,(Tree.step 2113568 4818944 2 [3,13,3,3,0,3,41,29,13,47] [(4194271,(Tree.step 4194272 5017739 2 [3,13,3,3,3,29,47] []))]))])),(2113567,(Tree.step 2113568 4454254 2 [3,13,3,3,0,3,0,3,41,29,47] [(4074991,(Tree.step 4074992 4628720 2 [3,13,3,3,0,3,41,29,47] [(4194271,(Tree.step 4194272 4811831 2 [3,13,3,3,3,29,47] []))])),(4194271,(Tree.step 4194272 4623569 2 [3,13,3,3,3,29,47] []))]))])),(2029567,(Tree.step 2029568 2982021 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 3413208 2 [] []))])),(2113567,(Tree.step 2113568 3213077 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node131 : Tree := (Tree.step 1048574 4809025 2 [3,7,3,29,3,13,3,0,3,0,3,3,0,3,5,3,3,0,13,3,3,5,3,11,3,29,5,3] [(2029567,(Tree.step 2029568 5236913 2 [7,3,3,13,0,3,5,3,3,0,13,3,5,3,3,29,5,3,13] [(2113567,(Tree.step 2113568 6121062 2 [3,13,3,3,0,3,3,29,3,13,47] [(4194271,(Tree.step 4194272 6423458 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 5472531 2 [3,13,3,3,3,29,3] []))])),(2113567,(Tree.step 2113568 5578353 2 [3,13,3,3,0,3,0,3,3,29,3,47] [(4074991,(Tree.step 4074992 5836066 2 [3,13,3,3,0,3,3,29,3,47] [(4194271,(Tree.step 4194272 6110328 2 [3,13,3,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 5828409 2 [3,13,3,3,3,29,3,47] []))])),(4074991,(Tree.step 4074992 5013026 2 [3,13,3,3,0,3,3,29,3] [(4194271,(Tree.step 4194272 5228514 2 [3,13,3,3,3,29,3] []))])),(4194271,(Tree.step 4194272 5006985 2 [3,13,3,3,3,29,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node130 : Tree := (Tree.step 528392 4152346 2 [3,7,29,3,3,0,3,0,3,107,3,0,3,5,13,3,3,13,3,5,0,3,11,3] [(1048573,node131),(2029567,(Tree.step 2029568 4467526 2 [7,3,3,13,0,3,5,3,3,0,13,3,5,3,3,5,3,29,13] [(2113567,(Tree.step 2113568 5151079 2 [3,13,3,3,0,3,3,5,29,13,47] [(4194271,(Tree.step 4194272 5363567 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4637872 2 [3,13,3,3,3,5,29] []))])),(2113567,(Tree.step 2113568 4761268 2 [3,13,3,3,0,3,0,3,3,5,29,47] [(4074991,(Tree.step 4074992 4947752 2 [3,13,3,3,0,3,3,5,29,47] [(4194271,(Tree.step 4194272 5143476 2 [3,13,3,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4942247 2 [3,13,3,3,3,5,29,47] []))])),(4074991,(Tree.step 4074992 4303562 2 [3,13,3,3,0,3,3,5,29] [(4194271,(Tree.step 4194272 4461412 2 [3,13,3,3,3,5,29] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node72 : Tree := (Tree.step 263168 2318276 2 [0,3,7,3,29,3,3,0,3,0,67,3,0,3,107,3,17,3,5,3,13,3,0,3,13,107,3,5] [(524221,node73),(524287,(Tree.step 524288 3041728 2 [3,7,3,29,3,0,3,0,3,0,107,3,17,3,5,13,3,3,13,107,3,5,0,3] [(528391,node130),(1048573,(Tree.step 1048574 3407861 2 [3,7,29,3,3,0,0,3,3,5,3,13,3,5,5] [(2029567,(Tree.step 2029568 3633846 2 [7,3,0,5,3,13,5,5] [(2113567,(Tree.step 2113568 4168456 2 [13] []))])),(2113567,(Tree.step 2113568 3892760 2 [] []))])),(2029567,(Tree.step 2029568 3220490 2 [7,3,0,5,3,13,5,3] [(2113567,(Tree.step 2113568 3665927 2 [] []))])),(2113567,(Tree.step 2113568 3450983 2 [] []))])),(528391,(Tree.step 528392 3036660 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,3,13,3,5,11,3] [(2029567,(Tree.step 2029568 3214809 2 [7,3,0,5,3,13,5,3] [(2113567,(Tree.step 2113568 3659074 2 [] []))])),(2113567,(Tree.step 2113568 3444910 2 [] []))])),(2029567,(Tree.step 2029568 2429269 2 [7,3,0,5,3,13,5] [(2113567,(Tree.step 2113568 2750042 2 [] []))])),(2113567,(Tree.step 2113568 2618627 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node168 : Tree := (Tree.step 524288 2321523 2 [3,7,3,29,3,0,3,0,3,0,107,3,17,3,5,13,3,17,3,0,3] [(528391,(Tree.step 528392 3041819 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,17,3,0,3,11,3] [(1048573,(Tree.step 1048574 3407975 2 [3,7,29,3,3,0,0,3,3,5,3,3,11,3,5] [(2029567,(Tree.step 2029568 3633976 2 [7,3,0,5,3,3,3,5] [(2113567,(Tree.step 2113568 4168615 2 [13] []))])),(2113567,(Tree.step 2113568 3892898 2 [] []))])),(2029567,(Tree.step 2029568 3220591 2 [7,3,0,5,3,3,3,3] [(2113567,(Tree.step 2113568 3666050 2 [] []))])),(2113567,(Tree.step 2113568 3451092 2 [] []))])),(1048573,(Tree.step 1048574 2547090 2 [3,7,29,3,3,0,0,3,3,5,3,3,5] [(2029567,(Tree.step 2029568 2681711 2 [7,3,0,5,3,3,5] [(2113567,(Tree.step 2113568 3051096 2 [] []))])),(2113567,(Tree.step 2113568 2890176 2 [] []))])),(2029567,(Tree.step 2029568 2432834 2 [7,3,0,5,3,3,3] [(2113567,(Tree.step 2113568 2754273 2 [] []))])),(2113567,(Tree.step 2113568 2622463 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node188 : Tree := (Tree.step 524288 1972173 2 [3,3,29,0,3,3,107,17,3,13,3,0] [(528391,(Tree.step 528392 2503744 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,3,13,0,3,11,3] [(1048573,(Tree.step 1048574 2746644 2 [3,7,29,3,3,0,0,3,3,5,3,13,11,3,5] [(2029567,(Tree.step 2029568 2891577 2 [7,3,0,5,3,13,3,5] [(2113567,(Tree.step 2113568 3271537 2 [] []))])),(2113567,(Tree.step 2113568 3099268 2 [] []))])),(2029567,(Tree.step 2029568 2623617 2 [7,3,0,5,3,13,3,3] [(2113567,(Tree.step 2113568 2953756 2 [] []))])),(2113567,(Tree.step 2113568 2812606 2 [] []))])),(1048573,(Tree.step 1048574 2132614 2 [3,7,29,3,3,0,0,3,3,5,3,13,5] [(2029567,(Tree.step 2029568 2226182 2 [7,3,0,5,3,13,5] [(2113567,(Tree.step 2113568 2510026 2 [] []))])),(2113567,(Tree.step 2113568 2400091 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node71 : Tree := (Tree.step 262112 1577102 2 [3,0,3,0,3,29,3,0,3,67,3,3,107,3,17,3,11,3,13,0,3] [(263167,node72),(524221,(Tree.step 524222 1814434 2 [0,3,3,29,0,3,3,107,17,3,3,13,17] [(524287,node168),(528391,(Tree.step 528392 2318333 2 [3,7,29,3,3,0,3,0,107,3,3,5,13,3,17,3,11,3] [(2029567,(Tree.step 2029568 2429332 2 [7,3,0,5,3,3,3] [(2113567,(Tree.step 2113568 2750117 2 [] []))])),(2113567,(Tree.step 2113568 2618695 2 [] []))]))])),(524287,node188),(528391,(Tree.step 528392 1969870 2 [3,29,3,3,107,3,13,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node205 : Tree := (Tree.step 1048448 2945546 2 [3,7,29,3,3,0,0,3,3,5,13,3,3,5,0,3,11,3,0] [(1048573,(Tree.step 1048574 3261468 2 [3,7,29,3,3,0,0,3,3,5,3,3,5,11,3,0,5] [(2029567,(Tree.step 2029568 3452798 2 [7,3,0,5,3,5,3,0,5] [(2096893,(Tree.step 2096894 3660649 2 [7,3,0,5,3,5,3,5] [(2113567,(Tree.step 2113568 4161655 2 [13] []))])),(2113567,(Tree.step 2113568 3911250 2 [] []))])),(2096893,(Tree.step 2096894 3446306 2 [7,3,0,5,3,5,3,5] [(2113567,(Tree.step 2113568 3903459 2 [] []))])),(2113567,(Tree.step 2113568 3682336 2 [] []))])),(2029567,(Tree.step 2029568 3100722 2 [7,3,0,5,3,5,3,3,0] [(2096893,(Tree.step 2096894 3267324 2 [7,3,0,5,3,5,3,3] [(2113567,(Tree.step 2113568 3689319 2 [] []))])),(2113567,(Tree.step 2113568 3491176 2 [] []))])),(2096893,(Tree.step 2096894 3095486 2 [7,3,0,5,3,5,3,3] [(2113567,(Tree.step 2113568 3484967 2 [] []))])),(2113567,(Tree.step 2113568 3307639 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node228 : Tree := (Tree.step 1048448 2300241 2 [3,7,29,3,3,0,0,3,3,5,13,3,3,5,0,3,0] [(1048573,(Tree.step 1048574 2503656 2 [3,7,29,3,3,0,0,3,3,5,3,3,5,0,5] [(2029567,(Tree.step 2029568 2623520 2 [7,3,0,5,3,5,0,5] [(2096893,(Tree.step 2096894 2750998 2 [7,3,0,5,3,5,5] [(2113567,(Tree.step 2113568 3104430 2 [] []))])),(2113567,(Tree.step 2113568 2953643 2 [] []))])),(2096893,(Tree.step 2096894 2619494 2 [7,3,0,5,3,5,5] [(2113567,(Tree.step 2113568 2948891 2 [] []))])),(2113567,(Tree.step 2113568 2812503 2 [] []))])),(2029567,(Tree.step 2029568 2401027 2 [7,3,0,5,3,5,3,0] [(2096893,(Tree.step 2096894 2507361 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 2816856 2 [] []))])),(2113567,(Tree.step 2113568 2692150 2 [] []))])),(2096893,(Tree.step 2096894 2397654 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 2688202 2 [] []))])),(2113567,(Tree.step 2113568 2574397 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node203 : Tree := (Tree.step 524288 2127376 2 [3,7,3,29,3,0,3,0,3,0,107,3,0,3,17,3,5,13,3,107,3,5,0,3] [(528391,(Tree.step 528392 2685393 2 [3,7,29,3,3,0,3,0,107,3,0,3,3,5,13,3,3,5,0,3,11,3] [(1048447,node205),(1048573,(Tree.step 1048574 2945511 2 [3,7,29,3,3,0,0,3,3,3,5,3,3,5,11,3,5] [(2029567,(Tree.step 2029568 3100684 2 [7,3,0,3,5,3,5,3,5] [(2113567,(Tree.step 2113568 3491131 2 [] []))])),(2113567,(Tree.step 2113568 3307599 2 [] []))])),(2029567,(Tree.step 2029568 2813772 2 [7,3,0,3,5,3,5,3,3] [(2113567,(Tree.step 2113568 3152547 2 [] []))])),(2113567,(Tree.step 2113568 3002121 2 [] []))])),(1048447,node228),(1048573,(Tree.step 1048574 2300218 2 [3,7,29,3,3,0,0,3,3,3,5,3,3,5,5] [(2029567,(Tree.step 2029568 2401003 2 [7,3,0,3,5,3,5,5] [(2113567,(Tree.step 2113568 2692122 2 [] []))])),(2113567,(Tree.step 2113568 2574371 2 [] []))])),(2029567,(Tree.step 2029568 2213301 2 [7,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 2473169 2 [] []))])),(2113567,(Tree.step 2113568 2373438 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node251 : Tree := (Tree.step 528392 2124896 2 [3,7,29,3,3,0,3,0,107,3,0,3,3,5,13,3,3,5,11,3] [(1048447,(Tree.step 1048448 2297341 2 [3,7,29,3,3,0,0,3,3,5,13,3,3,5,11,3,0] [(2029567,(Tree.step 2029568 2397868 2 [7,3,0,5,3,5,3,0] [(2096893,(Tree.step 2096894 2503916 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 2812809 2 [] []))])),(2113567,(Tree.step 2113568 2688453 2 [] []))])),(2096893,(Tree.step 2096894 2394504 2 [7,3,0,5,3,5,3] [(2113567,(Tree.step 2113568 2684516 2 [] []))])),(2113567,(Tree.step 2113568 2571016 2 [] []))])),(2029567,(Tree.step 2029568 2210616 2 [7,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 2470048 2 [] []))])),(2113567,(Tree.step 2113568 2370564 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node202 : Tree := (Tree.step 263168 1712443 2 [0,3,3,29,3,0,3,67,3,3,107,3,0,17,3,3,13,107,3] [(524287,node203),(528391,node251),(1048447,(Tree.step 1048448 1832141 2 [3,29,3,3,13,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node265 : Tree := (Tree.step 528392 1849441 2 [3,29,3,3,107,0,3,13,0,11] [(1048447,(Tree.step 1048448 1978715 2 [3,29,3,3,13,0,11] [(1048573,(Tree.step 1048574 2127400 2 [3,7,29,3,3,0,0,3,3,5,3,11,3,0,5] [(2029567,(Tree.step 2029568 2213327 2 [7,3,0,5,3,3,0,5] [(2096893,(Tree.step 2096894 2303373 2 [7,3,0,5,3,3,5] [(2113567,(Tree.step 2113568 2578051 2 [] []))])),(2113567,(Tree.step 2113568 2473199 2 [] []))])),(2096893,(Tree.step 2096894 2210460 2 [7,3,0,5,3,3,5] [(2113567,(Tree.step 2113568 2469867 2 [] []))])),(2113567,(Tree.step 2113568 2373466 2 [] []))]))])),(1048573,(Tree.step 1048574 1978698 2 [3,29,3,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node70 : Tree := (Tree.step 131072 1250078 2 [3,0,3,3,0,3,29,7,3,0,3,3,67,3,3,107,0,3,0,5,3,17,3,11,3,13] [(262111,node71),(263167,node202),(524287,(Tree.step 524288 1515930 2 [3,3,29,0,3,3,107,0,17,3,13,0] [(528391,node265),(1048447,(Tree.step 1048448 1608986 2 [3,29,3,3,13,0] [(1048573,(Tree.step 1048574 1714199 2 [3,29,3,3] []))])),(1048573,(Tree.step 1048574 1608974 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1514570 2 [3,29,3,3,107,0,3,13,11] [(1048447,(Tree.step 1048448 1607453 2 [3,29,3,3,13,11] []))])),(1048447,(Tree.step 1048448 1318424 2 [3,29,3,3,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node285 : Tree := (Tree.step 524288 1712524 2 [3,3,29,0,3,3,107,17,3,107,3,17,0] [(528391,(Tree.step 528392 2125011 2 [3,7,29,3,3,0,3,0,107,3,3,5,3,5,17,3,0,3,11,3] [(1048573,(Tree.step 1048574 2297453 2 [3,7,29,3,3,0,0,3,3,5,3,5,3,11,3,5] [(2029567,(Tree.step 2029568 2397990 2 [7,3,0,5,5,3,3,5] [(2113567,(Tree.step 2113568 2688596 2 [] []))])),(2113567,(Tree.step 2113568 2571147 2 [] []))])),(2029567,(Tree.step 2029568 2210741 2 [7,3,0,5,5,3,3,3] [(2113567,(Tree.step 2113568 2470193 2 [] []))])),(2113567,(Tree.step 2113568 2370697 2 [] []))])),(1048573,(Tree.step 1048574 1832218 2 [3,29,3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node282 : Tree := (Tree.step 262112 945390 2 [3,0,0,3,3,0,67,3,3,17,0] [(263167,(Tree.step 263168 1249101 2 [0,3,3,29,3,0,3,67,3,3,107,17,3,0,3,107,3] [(524221,(Tree.step 524222 1393461 2 [0,3,3,29,0,3,3,107,17,3,107,3,17] [(524287,node285),(528391,(Tree.step 528392 1710788 2 [3,29,3,3,107,3,3,17,11] []))])),(524287,(Tree.step 524288 1514608 2 [3,3,29,0,3,3,107,17,3,3,107,3,0] [(528391,(Tree.step 528392 1847620 2 [3,29,3,3,107,3,3,3,0,11] [(1048573,(Tree.step 1048574 1976614 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1607485 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1513250 2 [3,29,3,3,107,3,3,3,11] []))])),(524221,(Tree.step 524222 1034204 2 [0,3,0,3,107,17] [(524287,(Tree.step 524288 1250125 2 [3,3,29,0,3,3,107,17,3,17,0] [(528391,(Tree.step 528392 1514633 2 [3,29,3,3,107,3,17,0,11] [(1048573,(Tree.step 1048574 1607512 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1318468 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1249119 2 [3,29,3,3,107,3,17,11] []))])),(524287,(Tree.step 524288 1132685 2 [3,3,29,0,3,3,107,17,3,3,0] [(528391,(Tree.step 528392 1357720 2 [3,29,3,3,107,3,3,0,11] [(1048573,(Tree.step 1048574 1431880 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1188504 2 [3,29,3,3] []))])),(528391,(Tree.step 528392 1131859 2 [3,29,3,3,107,3,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node312 : Tree := (Tree.step 263168 1034714 2 [0,3,3,0,67,3,3,107,3,17,107] [(524287,(Tree.step 524288 1230251 2 [3,3,29,0,3,3,107,0,17,3,107,3,0] [(528391,(Tree.step 528392 1465118 2 [3,29,3,3,107,0,3,3,0,11] [(1048447,(Tree.step 1048448 1545086 2 [3,29,3,3,3,0,11] [(1048573,(Tree.step 1048574 1634275 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1545075 2 [3,29,3,3,3,11] []))])),(1048447,(Tree.step 1048448 1290837 2 [3,29,3,3,3,0] [(1048573,(Tree.step 1048574 1357692 2 [3,29,3,3,3] []))])),(1048573,(Tree.step 1048574 1290830 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1229355 2 [3,29,3,3,107,0,3,3,11] [(1048447,(Tree.step 1048448 1289851 2 [3,29,3,3,3,11] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node69 : Tree := (Tree.step 38420 806818 2 [3,0,3,0,11,3,0,3,7,3,0,3,7,3,67,3,7,3,0,3,3,5,3,17] [(131071,node70),(262111,node282),(263167,node312),(524287,(Tree.step 524288 953531 2 [3,0,17] [(528391,(Tree.step 528392 1124689 2 [3,29,3,3,107,0,3,0,11] [(1048447,(Tree.step 1048448 1175111 2 [3,29,3,3,0,11] [(1048573,(Tree.step 1048574 1230260 2 [3,29,3,3,11] []))])),(1048573,(Tree.step 1048574 1175105 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 952946 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node37 : Tree := (Tree.step 11517 218830 2 [3,7,3,0,0,3,11,3,7,3,19,3,7,0,3,7,3] [(16381,node38),(16447,node69),(131071,(Tree.step 131072 265163 2 [3,3,0,7,3,3,0,11] [(262111,(Tree.step 262112 278582 2 [3,0,3,11] [(263167,(Tree.step 263168 321309 2 [3] []))])),(263167,(Tree.step 263168 305051 2 [3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 4787 62234 1 [0,3,7,3,0,3,0,3,19] [(7927,node1),(8191,node37),(16447,(Tree.step 16448 128293 2 [7,3,3,11,19,3,7,7,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked203 : validate floorMass ceilMass 9 [524287,263167,131071,16447,8191,991,31] [524287,263167,131071,16447,8191,991] 524288 node203=true := by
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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked202 : validate floorMass ceilMass 10 [263167,131071,16447,8191,991,31] [263167,131071,16447,8191,991] 263168 node202=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked203
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked74 : validate floorMass ceilMass 7 [524287,524221,263167,262111,131071,16447,8191,991,31] [524287,524221,263167,131071,16447,991] 524288 node74=true := by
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
set_option maxHeartbeats 4000000 in
private theorem checked73 : validate floorMass ceilMass 8 [524221,263167,262111,131071,16447,8191,991,31] [524221,263167,131071,16447,991] 524222 node73=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked74
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked72 : validate floorMass ceilMass 9 [263167,262111,131071,16447,8191,991,31] [263167,262111,131071,16447,991] 263168 node72=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked73
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked71 : validate floorMass ceilMass 10 [262111,131071,16447,8191,991,31] [262111,131071,16447,991] 262112 node71=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked72
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked70 : validate floorMass ceilMass 11 [131071,16447,8191,991,31] [131071,16447,8191,991] 131072 node70=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked71
    · exact checked202
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked69 : validate floorMass ceilMass 12 [16447,8191,991,31] [16447,8191,991] 16448 node69=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked70
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked37 : validate floorMass ceilMass 13 [8191,991,31] [8191,991] 8192 node37=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · decide +kernel
    · exact checked69
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 12 [16447,7927,991,31] [16447,7927] 16448 node2=true := by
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
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 13 [7927,991,31] [7927] 7928 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 14 [991,31] [991] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked1
    · exact checked37
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {991,31} {991}) (after : ∀p∈Y\{991,31},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 14 [991,31] [991] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1253

end

section

/- Arithmetic witnesses for the 991 source at index 1458. -/

namespace OMA.Weight257.Foundation991J1458
open Finset OMA.Weight257Window

def target : ℚ := (2:ℚ)^((257^1458:ℕ).log2+1)/257^1458
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 455375348/261651933
private def ceilMass : ℚ := 5128129/2946547


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 2113568 46389580 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,0,3,7,3,11,3,17,3,13,3,5,3,47,3,5,3] [(2499967,(Tree.step 7198957 179973931 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,3,5,3,0,3,3,5,3,17,3,3,5,3,967,3] [(16842751,(Tree.step 16842752 339467685 3 [31,3,7,3,3,11,3,23,3,41,3,743,3,3,223,3,11,3,0,3,5,5,3,17,3,5,5,3,967,3,5,23,3,0,3] [(64946143,(Tree.step 64946144 420961272 3 [3,7,3,11,3,23,3,743,3,223,3,11,17,3,5,967,3,5,3,0,3,5,3] [(134742007,(Tree.step 134742008 476045005 3 [3,3,23,743,3,3,11,3,5,3,5,3,0] [(269484013,(Tree.step 269484014 509371190 3 [23,3,11,5,5] []))]))])),(134742007,(Tree.step 134742008 374403559 3 [3,3,23,743,3,3,11,5,3,5,3,5,0] [(269484013,(Tree.step 269484014 394714313 3 [23,3,11,5,5] []))]))])),(64946143,(Tree.step 64946144 202410081 3 [3,7,11,3,3,743,223,3,17,3,967,3,5] []))])),(16842751,(Tree.step 16842752 56303790 3 [31,3,3,41,3,3,11,17,3,3,5,3,23] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node19 : Tree := (Tree.step 2113568 24233502 3 [3,47,3,13,3,0,3,7,3,3,7,3,0,3,19,0,3,7,3,3,17,47,3,5] [(2499967,(Tree.step 2499968 39580466 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,37,0,3,19,3,47,3,5,3,0,3,5] [(4074991,(Tree.step 4074992 64729026 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,47,3,5,3,0,3,5,3,7,3,443] [(4999933,(Tree.step 5369909 134247743 3 [47,3,31,3,7,3,0,3,11,7,3,41,3,3,223,3,5,3,17,7,3,443,3,13,5,3,7,3] [(16842751,(Tree.step 16842752 212849564 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,17,3,443,3,13,3,7,3,5,23,3,0] [(134742007,(Tree.step 134742008 226076568 3 [3,743,3,3,5] []))]))])),(16842751,(Tree.step 16842752 82605995 3 [31,3,3,11,3,41,3,3,223,5,3,17,5,3,967,443,3,23,3] []))])),(4999933,(Tree.step 4999934 57921037 3 [47,3,31,3,0,3,7,3,41,3,7,3,37,3,19,3,3,5,3,5,3,7] [(16842751,(Tree.step 16842752 72532016 3 [31,3,3,11,3,41,3,3,223,37,3,3,11,5,3,17,3,7,23,3] []))])),(16842751,(Tree.step 16842752 47182009 3 [31,3,3,41,3,37,3,5,3,5,3,23] []))])),(4074991,(Tree.step 4074992 31797289 3 [3,47,3,13,3,0,3,7,3,3,7,3,3,17,47,3,5,7,3] [(16842751,(Tree.step 16842752 37146189 3 [31,3,3,41,3,3,17,5,3,443,23] []))])),(16842751,(Tree.step 16842752 27770434 3 [3,3,17,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 664556 12626573 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,0,3,7,107,3,0,3,3,0,3,7,3] [(2029567,(Tree.step 2029568 22726205 3 [7,3,47,3,3,13,3,0,0,3,7,3,0,3,7,3,3,17,13,3,5] [(2113567,node3),(2499967,(Tree.step 2499968 37579085 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,13,3,5,3,0,3,5] [(4999933,(Tree.step 4999934 55819825 3 [47,3,31,3,0,3,7,3,41,3,3,5,3,5,3,7] [(16842751,(Tree.step 16842752 70888344 3 [31,3,3,11,3,41,3,3,223,3,0,3,7,23,3] [(64946143,(Tree.step 64946144 74124607 3 [3,11,3,223,3] []))]))])),(16842751,(Tree.step 16842752 45234959 3 [31,3,3,41,3,3,5,3,23] []))])),(16842751,(Tree.step 16842752 26241900 3 [3,3,17] []))])),(2113567,node19),(2499967,(Tree.step 2499968 20819038 3 [3,47,3,13,3,0,3,7,3,3,7,3,0,3,19,0,3,5] [(4074991,(Tree.step 4074992 26764136 3 [3,47,3,13,3,0,3,7,3,0,3,5,7,3] [(4999933,(Tree.step 4999934 34882500 3 [47,3,31,3,0,3,7,3,41,3,7,3,443,5,3] [(16842751,(Tree.step 16842752 41667796 3 [31,3,3,41,3,443,3,7,23] []))])),(16842751,(Tree.step 16842752 31250535 3 [3,5] []))])),(4999933,(Tree.step 4999934 25421231 3 [47,3,3,0,7,3,7,3,3,19,5,3] [(16842751,(Tree.step 16842752 29572398 3 [3,3] []))])),(16842751,(Tree.step 16842752 23914624 3 [3,5] []))])),(4074991,(Tree.step 4074992 15086982 2 [3,47,13,3,3,7,3,7,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node42 : Tree := (Tree.step 131072 1025949 2 [3,0,3,0,3,7,3,0,3,5,3,11,3] [(263167,(Tree.step 263168 1426666 2 [0,3,3,29,3,0,3,5,3,769,3,13,107,3] [(524287,(Tree.step 524288 1795150 2 [3,3,29,0,3,3,769,13,107,3,0] [(528391,(Tree.step 528392 2289424 2 [3,7,29,3,3,0,3,769,13,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 2508502 2 [3,7,29,3,3,0,769,3,3,3,5,11,3,5] [(2113567,(Tree.step 2113568 2844208 2 [3] []))])),(2113567,(Tree.step 2113568 2584561 2 [3] []))])),(1048573,(Tree.step 1048574 1939516 2 [3,29,3,769,3] []))])),(528391,(Tree.step 528392 1793077 2 [3,29,3,3,769,13,3,11] []))])),(524287,(Tree.step 524288 1264137 2 [3,3,29,0,3,3,769,13,0] [(528391,(Tree.step 528392 1562541 2 [3,29,3,3,769,13,0,11] [(1048573,(Tree.step 1048574 1670790 2 [3,29,3,769,11] []))])),(1048573,(Tree.step 1048574 1341129 2 [3,29,3,769] []))])),(528391,(Tree.step 528392 1263011 2 [3,29,3,3,769,13,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node41 : Tree := (Tree.step 38242 650128 2 [3,0,3,0,11,3,0,3,7,3,0,7,3,5,3] [(131071,node42),(263167,(Tree.step 263168 850152 2 [0,3,3,0,5,3,107] [(524287,(Tree.step 524288 1027315 2 [3,0,3,107] [(528391,(Tree.step 528392 1239949 2 [3,29,3,3,769,3,0,11] [(1048573,(Tree.step 1048574 1307154 2 [3,29,3,769,3,11] []))]))])),(528391,(Tree.step 528392 1026571 2 [3] []))])),(524287,(Tree.step 524288 783782 2 [3,0,3] [(528391,(Tree.step 528392 939642 2 [3] []))])),(528391,(Tree.step 528392 783304 2 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 18974 360510 2 [7,3,0,3,3,11,3,0,7,3,3,167,3,317,3,0,3,7,3,17,19,3,7,3,0,3,13,3] [(19531,node1),(37657,node41),(131071,(Tree.step 131072 465899 2 [3,3,0,7,3,317,3,3,17,3,13,3,11] [(263167,(Tree.step 263168 557246 2 [0,3,3,0,3,17,67,3,3,3,107] [(524287,(Tree.step 524288 635047 2 [3,0,17,3,461,107] [(528391,(Tree.step 528392 720486 2 [17,3,461] []))])),(528391,(Tree.step 528392 634808 2 [17,3,461] []))]))])),(263167,(Tree.step 263168 429416 2 [3,3,17,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 9 [19531,991,31,19,5,3] [19531,991] 19532 node1=true := by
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
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 10 [991,31,19,5,3] [991,19] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {991,31,19,5,3} {991,19}) (after : ∀p∈Y\{991,31,19,5,3},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 10 [991,31,19,5,3] [991,19] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1458

end

section

/- Arithmetic witnesses for the 991 source at index 1600. -/

namespace OMA.Weight257.Foundation991J1600
open Finset OMA.Weight257Window

def target : ℚ := (257:ℚ)^1600/2^((257^1600:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 1048297655265/524410946593
private def ceilMass : ℚ := 83226775343/41634197902


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node6 : Tree := (Tree.step 2395190784 79041295881 4 [3,7,3,31,3,0,3,13,3,11,3,102679,3,7,3,29,3,8353,3,241,73,3,23,3,3,0,3,5,3,33773,109,3,5,3,0,5,3,0,3,31,3,5,3,17,3,17,3,157,3,5,3,7,3,9241,3,5,3,17,0,3,181,3,720703] [(4311744511,(Tree.step 5388552675 188599343671 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,5,3,33773,3,5,3,0,3,5,3,0,3,5,3,3,5,3,17,3,3,17,3,5,3,5,3,7,3,3,5,3,5,3,17,3,3,181,3,720703,3,7,3,19,3,0] [(19897657543,(Tree.step 19897657544 258643464744 4 [31,3,223,3,11,3,7,3,97,3,241,3,23,3,7,3,17,3,5,17,3,5,3,3,7,3,3,5,3,17,3,3,720703,3,19,3,0,5,3,7] [(137975824351,(Tree.step 137975824352 273280001188 4 [3,97,3,7,5,3,5,3,7] []))])),(39640469503,(Tree.step 39640469504 218270018837 4 [3,223,11,3,3,97,241,3,3,7,17,3,3,5,7,3,3,5,17,3,720703,3,3,0,5,3] [(137975824351,(Tree.step 137975824352 228602484985 4 [3,97,3,7,5,3,3] []))])),(137975824351,(Tree.step 137975824352 196264313959 4 [3,97,3,7,3,5,3,5,3] []))])),(4328587261,(Tree.step 5362476054 176961709846 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,5,3,33773,3,5,3,0,3,5,3,0,3,5,3,3,5,3,17,3,3,17,3,5,3,5,3,7,3,3,5,3,5,3,17,3,54151,3,23,3,13] [(19897657543,(Tree.step 19897657544 242248334067 4 [31,3,223,3,11,3,7,3,97,3,241,3,23,3,7,3,17,3,5,17,3,5,3,3,7,3,3,5,3,17,3,23,3,13,5,3,7] [])),(39640469503,(Tree.step 39640469504 204645737887 4 [3,223,11,3,3,97,241,3,3,7,17,3,3,5,7,3,3,5,17,3,3,13,5,3] []))])),(4935778303,(Tree.step 4935778304 153559092250 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,5,3,17,3,3,17,3,5,3,5,3,7,3,3,5,3,5,3,17,3,3,181,3,720703,3,5,3,7,3] [])),(19897657543,(Tree.step 19897657544 89857998809 4 [31,3,3,11,7,3,3,241,23,3,3,17,17,3,3,7,3,3,17,3,720703,5,3] [])),(39640469503,(Tree.step 39640469504 84124328951 4 [3,11,3,241,3,17,3,7,3,17,720703,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node25 : Tree := (Tree.step 2164293632 35101046031 4 [3,7,3,31,0,3,13,3,3,102679,3,7,3,29,3,8353,3,73,3,23,3,0,3,5,109,3,5,3,5,3,0,31,3,5,3,3,17,157,3,5,3,0,3,181,3] [(4311744511,(Tree.step 4311744512 50672572769 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,0,3,5,3,3,5,3,0,5,3,0,3,3,5,3,3,17,3,5,3,0,3,181,3,7,3,19] [(4328587261,(Tree.step 4328587262 78530738683 4 [7,3,31,3,3,13,3,11,3,102679,3,7,3,29,3,8353,3,241,73,3,23,3,0,3,5,3,3,5,3,0,5,3,0,3,3,5,3,17,3,17,3,3,5,3,7,3,7,3,19,3,54151,3,23,3] [(4935778303,(Tree.step 4935778304 151643731133 4 [7,3,31,3,223,3,13,3,11,3,102679,3,7,3,97,3,8353,3,241,3,73,3,23,3,7,3,5,3,17,3,3,17,3,5,3,5,3,7,3,3,5,7,3,19,3,0,54151,3,23,3,13,5,3,7,3] [(137975824351,(Tree.step 137975824352 156868203631 4 [3,97,3,7,5,13] []))])),(19897657543,(Tree.step 19897657544 89198724645 4 [31,3,3,11,7,3,3,241,23,3,3,17,17,3,3,7,3,19,3,23,3,5,3] [])),(39640469503,(Tree.step 39640469504 83546234022 4 [3,11,3,241,3,17,3,7,3,3,3,5] []))])),(4935778303,(Tree.step 4935778304 73556031028 4 [7,3,31,3,3,13,3,11,102679,3,7,3,3,8353,3,241,73,3,23,3,3,5,3,17,3,17,3,3,5,3,7,3,3,181,3,720703,7,3,19,3,5,3,7] [])),(19897657543,(Tree.step 19897657544 54910066119 4 [31,3,7,3,23,3,17,3,3,19,5] [])),(39640469503,(Tree.step 39640469504 52714549187 4 [] []))])),(4328587261,(Tree.step 4328587262 47535637075 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,0,3,5,3,3,5,3,0,5,3,0,3,3,5,3,3,17,3,5,3,54151,3,23] [(4935778303,(Tree.step 4935778304 68959378566 4 [7,3,31,3,3,13,3,102679,3,7,3,8353,3,73,3,23,3,5,3,17,3,17,3,3,5,3,54151,3,23,5,3,7] [])),(19897657543,(Tree.step 19897657544 51504844084 4 [31,3,7,3,23,3,17,3,23,5] [])),(39640469503,(Tree.step 39640469504 49448445511 4 [] []))])),(4935778303,(Tree.step 4935778304 45550570926 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3,5,3,3,17,3,5,3,3,181,3,5,3,7] [])),(19897657543,(Tree.step 19897657544 37219023766 4 [31,3,7,3,23,3,17,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node4 : Tree := (Tree.step 743378867 21557987143 4 [3,0,3,7,3,239,3,0,3,13,3,0,3,102679,3,13,3,29,3,8353,73,3,5,3,0,3,5,3,109,3,5,3,5,3,0,5,3,31,3,5,3,5,3,157,3,5] [(2147483647,(Tree.step 2147483648 35245384425 4 [3,7,3,31,3,0,3,13,3,0,3,102679,3,7,3,29,3,8353,3,73,3,23,3,0,3,5,109,3,5,3,5,3,0,31,3,5,3,3,17,3,157,3,5,3,9241,3,5,3] [(2164293631,node6),(4311744511,(Tree.step 4311744512 50955563281 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,0,3,5,3,3,5,3,0,5,3,0,3,3,5,3,3,17,3,5,3,3,5,3,7,3,19] [(4935778303,(Tree.step 4935778304 74153835583 4 [7,3,31,3,3,13,3,11,102679,3,7,3,3,8353,3,241,73,3,23,3,3,5,3,17,3,17,3,3,5,3,7,3,3,5,3,17,7,3,19,3,5,3,7] [])),(19897657543,(Tree.step 19897657544 55242521043 4 [31,3,7,3,23,3,17,3,3,19,5] [])),(39640469503,(Tree.step 39640469504 53020875784 4 [] []))])),(4935778303,(Tree.step 4935778304 45793937749 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3,5,3,3,17,3,5,3,3,5,3,5,3,7] [])),(19897657543,(Tree.step 19897657544 37381346549 4 [31,3,7,3,23,3,17,3,3] []))])),(2164293631,node25),(4311744511,(Tree.step 4311744512 27845535496 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,0,3,5,3,5,3,5,3,0,3,5,3,3,5,7,3] [(4935778303,(Tree.step 4935778304 34040418806 4 [7,3,3,13,102679,3,3,8353,73,3,3,5,3,3,17,3,5,7,3,5,3] [])),(19897657543,(Tree.step 19897657544 29162000255 4 [] []))])),(4935778303,(Tree.step 4935778304 25380559940 4 [7,3,3,13,102679,3,3,8353,73,3,3,5,3,3,5,5,3] [])),(19897657543,(Tree.step 19897657544 22394654099 4 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 114066712 2851667807 3 [7,3,233,3,0,3,23,3,239,3,743,3,7,3,0,3,11,3,13,3,3,7,3,5,3,139,3,5,3,109,0,3,7,3,41,3,13,3,5,3] [(134742007,node4),(2147483647,(Tree.step 2147483648 3252565995 3 [3,0,3,3,109,41] [(2164293631,(Tree.step 2164293632 3699407222 3 [3,3,109] []))])),(2164293631,(Tree.step 2164293632 3251149482 3 [3,3,109] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 23328881 583222028 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,29,3,5,3,0,3,5,3,7,17,3,3,5,3,7,5,3,139,3,10211,3,13,23,3,0,3,7] [(29326783,node3),(134742007,(Tree.step 134742008 705343339 3 [3,233,3,23,3,743,3,7,3,11,3,5,3,3,7,17,3,3,7,3,139,3,5,3,13,0,3] [(269484013,(Tree.step 269484014 787824979 3 [233,23,3,3,7,11,3,3,7,3,7,3,3,5,13,5] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 9781095 224965188 3 [3,31,3,7,0,3,11,3,3,41,3,743,3,223,3,5,3,29,3,3,0,3,5,19,3,5,3,3,5,3,139,10211] [(16842751,node2),(29326783,(Tree.step 29326784 337542737 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,3,5,3,7,5,3,139,3,5,3,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node57 : Tree := (Tree.step 1048574 4759678 2 [3,7,3,29,3,13,3,0,3,3,11,163,3,0,0,3,3,0,3,11,3,0,17,3,3,5,3,11,3,29,5,3] [(2029567,(Tree.step 2029568 5178447 2 [7,3,3,13,0,3,11,3,3,7,0,3,3,0,1747,3,5,3,3,29,5,3,13] [(2113567,(Tree.step 2113568 6046418 2 [3,13,3,11,3,3,7,0,3,0,1747,3,3,29,3,13,47] [(2509861,(Tree.step 2509862 6555887 2 [3,13,3,0,3,3,29,3,13,47,7] [(4194271,(Tree.step 4194272 6903994 2 [3,13,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 6341307 2 [3,13,3,3,7,3,3,29,3,47] []))])),(2509861,(Tree.step 2509862 5575093 2 [3,13,3,0,3,3,29,3,13,7] [(4194271,(Tree.step 4194272 5842902 2 [3,13,3,3,29,3,7] []))])),(4194271,(Tree.step 4194272 5408717 2 [3,13,3,3,7,3,3,29,3] []))])),(2113567,(Tree.step 2113568 5516292 2 [3,13,3,11,3,3,7,0,3,3,0,11,3,0,1747,3,3,29,3,47] [(2509861,(Tree.step 2509862 5937230 2 [3,13,3,3,0,0,3,3,29,3,47,7] [(4074991,(Tree.step 4074992 6230040 2 [3,13,3,0,3,29,3,47,7] [(4194271,(Tree.step 4194272 6543576 2 [3,13,3,3,29,3,47,7] []))])),(4194271,(Tree.step 4194272 6221315 2 [3,13,3,3,29,3,47,7] []))])),(4074991,(Tree.step 4074992 5768173 2 [3,13,3,3,7,3,0,1747,3,29,3,47] [(4194271,(Tree.step 4194272 6035945 2 [3,13,3,3,7,3,3,29,3,47] []))])),(4194271,(Tree.step 4194272 5760693 2 [3,13,3,3,7,3,3,3,29,3,47] []))])),(2509861,(Tree.step 2509862 5092703 2 [3,13,3,3,0,0,3,3,29,3,7] [(4074991,(Tree.step 4074992 5322055 2 [3,13,3,0,3,29,3,7] [(4194271,(Tree.step 4194272 5565574 2 [3,13,3,3,29,3,7] []))])),(4194271,(Tree.step 4194272 5315247 2 [3,13,3,3,29,3,7] []))])),(4074991,(Tree.step 4074992 4959426 2 [3,13,3,0,3,29,3] [(4194271,(Tree.step 4194272 5170234 2 [3,13,3,3,7,3,3,29,3] []))])),(4194271,(Tree.step 4194272 4953514 2 [3,13,3,3,3,29,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node56 : Tree := (Tree.step 528392 4115504 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,3,107,3,0,461,3,11,13,3,3,17,3,3,5,0,3,11,3] [(1048573,node57),(2029567,(Tree.step 2029568 4424907 2 [7,3,3,13,0,3,11,3,0,3,0,3,5,3,3,5,3,29,13] [(2113567,(Tree.step 2113568 5098116 2 [3,13,3,11,3,3,7,0,3,0,1747,3,3,5,29,13,47] [(2509861,(Tree.step 2509862 5455586 2 [3,13,3,0,3,3,5,29,13,47,7] [(4194271,(Tree.step 4194272 5694521 2 [3,13,3,3,5,29,47,7] []))])),(4194271,(Tree.step 4194272 5306168 2 [3,13,3,3,7,3,3,5,29,47] []))])),(2509861,(Tree.step 2509862 4711324 2 [3,13,3,0,3,3,5,29,13] [(4194271,(Tree.step 4194272 4901164 2 [3,13,3,3,5,29] []))])),(4194271,(Tree.step 4194272 4591957 2 [3,13,3,3,5,29] []))])),(2113567,(Tree.step 2113568 4715982 2 [3,13,3,11,3,0,3,0,11,0,3,3,5,29,47] [(2509861,(Tree.step 2509862 5020272 2 [3,13,3,3,0,0,3,3,5,29,47,7] [(4074991,(Tree.step 4074992 5228039 2 [3,13,3,0,3,5,29,47,7] [(4194271,(Tree.step 4194272 5447058 2 [3,13,3,3,5,29,47,7] []))])),(4194271,(Tree.step 4194272 5221893 2 [3,13,3,3,5,29,47,7] []))])),(4074991,(Tree.step 4074992 4898867 2 [3,13,3,0,3,5,29,47] [(4194271,(Tree.step 4194272 5090668 2 [3,13,3,3,7,3,3,5,29,47] []))])),(4194271,(Tree.step 4194272 4893470 2 [3,13,3,3,3,5,29,47] []))])),(2509861,(Tree.step 2509862 4362151 2 [3,13,3,3,0,0,3,3,5,29] [(4074991,(Tree.step 4074992 4529341 2 [3,13,3,0,3,5,29] [(4194271,(Tree.step 4194272 4704525 2 [3,13,3,3,5,29] []))])),(4194271,(Tree.step 4194272 4524409 2 [3,13,3,3,5,29] []))])),(4074991,(Tree.step 4074992 4264000 2 [3,13,3,0,3,5,29] [(4194271,(Tree.step 4194272 4418909 2 [3,13,3,3,5,29] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node103 : Tree := (Tree.step 1048574 3381179 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,17,3,5,5] [(2029567,(Tree.step 2029568 3603524 2 [7,3,0,11,3,0,3,5,5] [(2113567,(Tree.step 2113568 4131328 2 [11,3,0,3,13] [(2509861,(Tree.step 2509862 4379932 2 [3,13,3,0,3,3,3,13,47] [(4194271,(Tree.step 4194272 4543541 2 [3,13,3,3,3,47] []))]))])),(2509861,(Tree.step 2509862 3805905 2 [3] []))])),(2113567,(Tree.step 2113568 3860362 2 [11,3,0,11,3] [(2509861,(Tree.step 2509862 4076571 2 [3,0,3] [(4074991,(Tree.step 4074992 4222221 2 [3,13,0,3,3] [(4194271,(Tree.step 4194272 4374055 2 [3,13,3,3,3,47] []))]))]))])),(2509861,(Tree.step 2509862 3558741 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node55 : Tree := (Tree.step 524288 3020454 2 [3,7,3,29,3,0,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,13,3,3,17,107,3,5,0,3] [(528391,node56),(1048573,node103),(2029567,(Tree.step 2029568 3196651 2 [7,3,0,11,3,0,3,5,3] [(2113567,(Tree.step 2113568 3637180 2 [11,3,0] [(2509861,(Tree.step 2509862 3828493 2 [3] []))])),(2509861,(Tree.step 2509862 3354907 2 [] []))])),(2113567,(Tree.step 2113568 3425498 2 [11,3,0,11] [(2509861,(Tree.step 2509862 3594672 2 [] []))])),(2509861,(Tree.step 2509862 3161360 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node54 : Tree := (Tree.step 263168 2304913 2 [0,3,7,3,29,3,3,0,3,0,3,17,3,17,3,163,67,3,0,3,107,3,3,461,3,3,13,3,5,3,17,107,3,5] [(524287,node55),(528391,(Tree.step 528392 3015456 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,13,3,3,17,3,5,11,3] [(2029567,(Tree.step 2029568 3191054 2 [7,3,0,11,3,0,3,5,3] [(2113567,(Tree.step 2113568 3630435 2 [11,3,0] [(2509861,(Tree.step 2509862 3821020 2 [3] []))])),(2509861,(Tree.step 2509862 3348743 2 [] []))])),(2113567,(Tree.step 2113568 3419514 2 [11,3,0,11] [(2509861,(Tree.step 2509862 3588083 2 [] []))])),(2509861,(Tree.step 2509862 3155886 2 [] []))])),(2029567,(Tree.step 2029568 2414600 2 [7,3,0,3,5] [(2113567,(Tree.step 2113568 2732641 2 [11,3,0] [(2509861,(Tree.step 2509862 2847463 2 [] []))]))])),(2113567,(Tree.step 2113568 2602845 2 [11,3,0,11] [(2509861,(Tree.step 2509862 2706811 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node135 : Tree := (Tree.step 528392 2489311 2 [3,7,29,3,3,0,17,3,3,163,3,0,107,3,461,3,11,13,3,3,17,0,3,11,3] [(1048573,(Tree.step 1048574 2729285 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,17,11,3,5] [(2029567,(Tree.step 2029568 2872345 2 [7,3,0,11,3,0,3,3,5] [(2113567,(Tree.step 2113568 3248624 2 [11,3,0] [(2509861,(Tree.step 2509862 3400392 2 [] []))])),(2509861,(Tree.step 2509862 2999481 2 [] []))])),(2113567,(Tree.step 2113568 3078697 2 [11,3,0,11] [(2509861,(Tree.step 2509862 3214671 2 [] []))])),(2509861,(Tree.step 2509862 2843820 2 [] []))])),(2029567,(Tree.step 2029568 2607774 2 [7,3,0,11,3,0,3,3,3] [(2113567,(Tree.step 2113568 2935066 2 [11,3,0] [(2509861,(Tree.step 2509862 3058394 2 [] []))])),(2509861,(Tree.step 2509862 2712142 2 [] []))])),(2113567,(Tree.step 2113568 2795654 2 [11,3,0,11] [(2509861,(Tree.step 2509862 2907322 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node53 : Tree := (Tree.step 228224 1570370 2 [3,0,3,0,3,29,3,0,3,3,17,3,17,3,163,3,67,3,3,107,3,461,3,11,3,13,5,3] [(263167,node54),(524287,(Tree.step 524288 1962493 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,13,3,17,0] [(528391,node135),(1048573,(Tree.step 1048574 2121300 2 [3,7,29,3,3,0,3,163,0,3,3,3,17,5] [(2029567,(Tree.step 2029568 2213857 2 [7,3,0,3,5] [(2113567,(Tree.step 2113568 2495521 2 [11] []))])),(2113567,(Tree.step 2113568 2386825 2 [] []))]))])),(528391,(Tree.step 528392 1960214 2 [3,29,3,17,3,3,163,3,107,461,3,13,3,17,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node157 : Tree := (Tree.step 528392 2537586 2 [3,7,29,3,3,0,17,3,11,3,163,3,0,3,0,107,3,461,3,11,5,3,3,17,3,37,3,13,3,3,5,0,3,11,3] [(1048573,(Tree.step 1048574 2768626 2 [3,7,29,3,3,0,3,11,163,3,0,0,3,3,11,3,17,37,3,3,3,5,11,3,5] [(2029567,(Tree.step 2029568 2905289 2 [7,3,0,11,3,0,3,3,5,3,5] [(2113567,(Tree.step 2113568 3260185 2 [11,3,0,3] [(2509861,(Tree.step 2509862 3402766 2 [] []))])),(2509861,(Tree.step 2509862 3026076 2 [] []))])),(2113567,(Tree.step 2113568 3099573 2 [11,3,0,11,3] [(2509861,(Tree.step 2509862 3228174 2 [] []))])),(2509861,(Tree.step 2509862 2878103 2 [] []))])),(2029567,(Tree.step 2029568 2651921 2 [7,3,0,11,3,0,3,3,5,3,3] [(2113567,(Tree.step 2113568 2963009 2 [11,3,0,3] [(2509861,(Tree.step 2509862 3080314 2 [] []))])),(2509861,(Tree.step 2509862 2752196 2 [] []))])),(2113567,(Tree.step 2113568 2829745 2 [11,3,0,11,3] [(2509861,(Tree.step 2509862 2936545 2 [] []))])),(2509861,(Tree.step 2509862 2629252 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node52 : Tree := (Tree.step 131072 1208754 2 [3,0,3,3,0,3,29,7,3,0,3,317,3,17,3,17,3,3,67,3,3,107,13,3,461,3,0,3,5,3,3,5,3,37,11,3,13] [(228223,node53),(263167,(Tree.step 263168 1641708 2 [0,3,3,29,3,0,3,3,17,3,17,3,163,67,3,3,107,3,461,3,3,5,3,5,3,37,3,13,107,3] [(524287,(Tree.step 524288 2026919 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,5,3,3,17,3,37,13,107,3,0] [(528391,node157),(1048573,(Tree.step 1048574 2183223 2 [3,7,29,3,3,0,3,163,0,3,3,3,17,37,3,3,3,5,5] [(2029567,(Tree.step 2029568 2273814 2 [7,3,0,3,3,5,5] [(2113567,(Tree.step 2113568 2543594 2 [11,3,0,3] [(2509861,(Tree.step 2509862 2635701 2 [] []))]))])),(2113567,(Tree.step 2113568 2438223 2 [11,3] []))]))])),(528391,(Tree.step 528392 2024668 2 [3,29,3,17,3,3,163,3,107,461,3,5,3,3,17,3,37,13,3,11] []))])),(524287,(Tree.step 524288 1460234 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,5,3,3,37,13,0] [(528391,(Tree.step 528392 1773047 2 [3,29,3,17,3,3,163,3,107,461,3,5,3,3,37,13,0,11] [(1048573,(Tree.step 1048574 1891505 2 [3,29,3,3,163,3,3,17,37,11] []))])),(1048573,(Tree.step 1048574 1546372 2 [3,29,3,3,163,3,37] []))])),(528391,(Tree.step 528392 1458972 2 [3,29,3,17,3,3,163,3,107,461,3,5,3,3,37,13,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node184 : Tree := (Tree.step 228224 942737 2 [3,0,0,3,3,0,3,17,17,3,3,67,3,3,461,5,3] [(263167,(Tree.step 263168 1244874 2 [0,3,3,29,3,0,3,3,17,17,3,67,3,3,107,3,461,3,5,3,107,3] [(524287,(Tree.step 524288 1508893 2 [3,3,29,0,3,17,3,3,163,3,107,461,3,3,107,3,0] [(528391,(Tree.step 528392 1839749 2 [3,29,3,17,3,3,163,3,107,461,3,3,17,3,0,11] [(1048573,(Tree.step 1048574 1967608 2 [3,29,3,3,163,3,17,3,11] []))])),(1048573,(Tree.step 1048574 1601049 2 [3,29,3,3,163,3,3] []))])),(528391,(Tree.step 528392 1507545 2 [3,29,3,17,3,3,163,3,107,461,3,3,3,11] []))])),(524287,(Tree.step 524288 1129208 2 [3,3,29,0,3,17,3,3,107,461,3,0] [(528391,(Tree.step 528392 1353125 2 [3,29,3,17,3,3,163,3,107,461,3,3,0,11] [(1048573,(Tree.step 1048574 1426771 2 [3,29,3,3,163,3,11] []))])),(1048573,(Tree.step 1048574 1184676 2 [3,29,3] []))])),(528391,(Tree.step 528392 1128387 2 [3,29,3,17,3,3,107,461,3,11] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 37513 787780 2 [3,0,3,0,11,3,0,3,7,3,0,167,3,317,3,17,3,7,3,17,3,3,7,3,67,3,0,3,13,3,461,5,3,0,3,7,3,5,3] [(37657,node1),(131071,node52),(228223,node184),(263167,(Tree.step 263168 1006239 2 [0,3,3,0,3,17,17,3,67,3,3,461,3,5,3,5,3,107] [(524287,(Tree.step 524288 1193313 2 [3,3,29,0,3,17,3,3,107,461,5,3,3,37,107,3,0] [(528391,(Tree.step 528392 1416760 2 [3,29,3,17,3,3,163,3,107,461,3,5,3,3,37,3,0,11] [(1048573,(Tree.step 1048574 1491392 2 [3,29,3,3,163,3,37,3,11] []))])),(1048573,(Tree.step 1048574 1250225 2 [3,29,3,3,163,3,37,3] []))])),(528391,(Tree.step 528392 1192470 2 [3,29,3,17,3,3,107,461,5,3,3,37,3,11] []))])),(524287,(Tree.step 524288 929297 2 [3,0,17,3,461,5,3,3] [(528391,(Tree.step 528392 1093739 2 [3,29,3,17,3,3,107,461,5,3,3,37,0,11] [(1048573,(Tree.step 1048574 1141359 2 [3,29,3,37,11] []))]))])),(528391,(Tree.step 528392 928742 2 [17,3,461,5,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked56 : validate floorMass ceilMass 7 [528391,524287,263167,228223,131071,1783,991,223,31,19,7,5,3] [528391,524287,263167,228223,131071,991,19] 528392 node56=true := by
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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked55 : validate floorMass ceilMass 8 [524287,263167,228223,131071,1783,991,223,31,19,7,5,3] [524287,263167,228223,131071,991,19] 524288 node55=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked56
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked54 : validate floorMass ceilMass 9 [263167,228223,131071,1783,991,223,31,19,7,5,3] [263167,228223,131071,991,19] 263168 node54=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked55
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked53 : validate floorMass ceilMass 10 [228223,131071,1783,991,223,31,19,7,5,3] [228223,131071,991,19] 228224 node53=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked54
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked52 : validate floorMass ceilMass 11 [131071,1783,991,223,31,19,7,5,3] [131071,1783,991,19] 131072 node52=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked53
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked4 : validate floorMass ceilMass 8 [134742007,29326783,16842751,37657,1783,991,223,31,19,7,5,3] [134742007,29326783,37657] 134742008 node4=true := by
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

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : validate floorMass ceilMass 9 [29326783,16842751,37657,1783,991,223,31,19,7,5,3] [29326783,16842751,37657] 29326784 node3=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked4
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 10 [16842751,37657,1783,991,223,31,19,7,5,3] [16842751,37657,1783] 16842752 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact checked3
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 11 [37657,1783,991,223,31,19,7,5,3] [37657,1783] 37658 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 12 [1783,991,223,31,19,7,5,3] [1783,991,19] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb|hb|hb
    all_goals subst b
    · exact checked1
    · exact checked52
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {1783,991,223,31,19,7,5,3} {1783,991,19}) (after : ∀p∈Y\{1783,991,223,31,19,7,5,3},608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 12 [1783,991,223,31,19,7,5,3] [1783,991,19] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1600

end

section

/- Arithmetic witnesses for the 991 source at index 1778. -/

namespace OMA.Weight257.Foundation991J1778
open Finset OMA.Weight257Window

def target : ℚ := (257:ℚ)^1778/2^((257^1778:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 206306119/206241998
private def ceilMass : ℚ := 25961605/25953536


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node13 : Tree := (Tree.step 2113568 44387100 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,11,3,5,3,5,3,3,7,3,5,5,3,0,3,47,3,5,3] [(4226107,(Tree.step 4226108 69591315 3 [47,3,31,3,3,0,3,11,3,7,3,41,3,3,223,11,3,5,3,3,5,3,17,7,3,5,3,3,0,3,5,47,3,5,3,17,7,3,5,3] [(16777183,(Tree.step 16777184 81206580 3 [3,31,3,0,3,11,3,41,3,3,223,3,5,3,5,3,17,3,5,3,5,3,17,3,5,3,5,3] [(16842751,(Tree.step 16842752 104117265 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,5,3,17,3,5,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 86750666 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,3,5,5,3,17,3,5,3,23,3] []))])),(16777183,(Tree.step 16777184 48843074 3 [3,31,0,3,3,41,3,3,191,0,3,3,5,5,3,3,5,5,3,5] [(16842751,(Tree.step 16842752 58012724 3 [31,3,3,41,3,191,0,3,5,5,3,5,5,3,5,23] [(16904431,(Tree.step 16904432 65234392 3 [31,3,3,41,3,5,5,3,5,5,3,5,23,37] []))])),(16904431,(Tree.step 16904432 54247976 3 [31,3,3,41,3,5,5,3,5,5,3,5,37] []))])),(16842751,(Tree.step 16842752 52191164 3 [31,3,3,41,3,191,0,3,5,5,3,5,3,5,3,23] [(16904431,(Tree.step 16904432 57964055 3 [31,3,3,41,3,5,5,3,5,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 48806192 3 [31,3,3,41,3,5,5,3,5,3,5,3,37] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node4 : Tree := (Tree.step 887724 23968544 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,5,3,11,3,3,5,3,5,3,7,3,0,3,5,3,0] [(1048573,(Tree.step 5787031 156249849 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,11,3,5,3,7,3,5,3,17,3,59,7,3,5,3,13,3,7,3,5,3,13] [(16842751,(Tree.step 16842752 255670034 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,191,3,2749,0,3,31,3,5,3,7,5,3,17,3,59,5,3,13,3,5,3,13,23,3,0] [(16904431,(Tree.step 18425922 534351755 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,5,3,7,3,3,17,3,5,5,3,13,3,3,5,5,3,13,3,23,3,0,3,37,3,1489,3] [(134742007,(Tree.step 134742008 618999753 3 [3,233,3,23,3,743,3,7,3,11,3,3,5,3,5,3,3,5,3,5,3,3,5,3,1489,3,13,0,3] [(269484013,(Tree.step 269484014 672245826 3 [233,23,3,3,7,11,3,5,5,3,5,5,3,5,3,3,13,5] []))]))])),(134742007,(Tree.step 134742008 273569782 3 [3,3,23,743,3,3,11,3,3,89,3,3,5,59,3,3,3,5,3,0] [(269484013,(Tree.step 269484014 283493637 3 [23,3,11,89,5,3,5] []))]))])),(16904431,(Tree.step 16904432 237583855 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,7,5,3,17,3,5,3,13,3,5,3,13,37,3,1489] []))])),(2113567,node13),(4226107,(Tree.step 4226108 30342118 3 [47,3,3,0,3,7,3,11,3,3,5,7,3,3,0,7,3] [(16777183,(Tree.step 16777184 32520425 3 [3,0,3,3,5,3,3] [(16842751,(Tree.step 16842752 37619599 3 [31,3,3,41,3,5,5,3,5,3,5,5,23] []))])),(16842751,(Tree.step 16842752 34919585 3 [31,3,3,41,3,5,5,3,5,3,3,5,23] []))])),(16777183,(Tree.step 16777184 25307635 3 [3,0,3,3,0,3,5,3] [(16842751,(Tree.step 16842752 28784146 3 [3,0,5] [(16904431,(Tree.step 16904432 30579654 3 [3,5] []))])),(16904431,(Tree.step 16904432 26793273 3 [3,5] []))])),(16842751,(Tree.step 16842752 27176363 3 [3,0,5] [(16904431,(Tree.step 16904432 28771333 3 [3,5] []))])),(16904431,(Tree.step 16904432 25296997 3 [3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node36 : Tree := (Tree.step 876201 23657425 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,5,3,11,3,3,5,3,5,3,7,3,11,3,29,3,83] [(2113567,(Tree.step 2113568 43402953 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,11,3,5,3,5,3,3,7,3,5,29,3,83,3,47,3,5,3] [(4226107,(Tree.step 4226108 67202278 3 [47,3,31,3,3,0,3,3,7,3,41,3,11,3,5,3,5,3,7,3,5,29,3,83,3,47,3,5,3,7,3,5] [(16842751,(Tree.step 16842752 83297442 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,83,3,13,5,3,17,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 50921130 3 [31,3,3,41,3,191,0,3,5,5,3,5,83,3,5,3,23] [(16904431,(Tree.step 16904432 56401730 3 [31,3,3,41,3,5,5,3,5,83,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 47618952 3 [31,3,3,41,3,5,5,3,5,83,3,5,3,37] []))])),(4226107,(Tree.step 4226108 29845252 3 [47,3,3,0,3,7,3,11,3,3,5,7,3,29,3,83,7,3] [(16842751,(Tree.step 16842752 34307596 3 [31,3,3,41,3,5,5,3,5,83,3,3,5,23] []))])),(16842751,(Tree.step 16842752 26804247 3 [3,0,5,83] [(16904431,(Tree.step 16904432 28354592 3 [3,5,83] []))])),(16904431,(Tree.step 16904432 24950683 3 [3,5,83] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node3 : Tree := (Tree.step 329617 6921956 2 [0,3,7,3,3,29,3,13,0,3,0,3,11,3,829,3,3,0,17,3,5,3,107,3,5,3] [(524287,node4),(528391,node36),(2113567,(Tree.step 2113568 8981947 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,3,7,47,3] [(4226107,(Tree.step 4226108 9896441 2 [47,3,3,7,11,3,7,47,3,7] []))])),(4226107,(Tree.step 4226108 7507506 2 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node51 : Tree := (Tree.step 524288 4262807 2 [3,7,3,3,29,3,13,0,3,0,3,11,3,829,3,3,0,17,3,5,3,0,3,5] [(528391,(Tree.step 528392 7581252 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 11057031 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,829,3,7,3,0,3,3,5,3,11,3,11,3,29,3,5,3,7] [(2113567,(Tree.step 2113568 15557024 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,29,3,3,7,47,3] [(4226107,(Tree.step 4226108 21162216 3 [47,3,3,0,3,7,3,11,3,3,5,29,3,83,7,3,47,3,5,7,3] [(16842751,(Tree.step 16842752 23646176 3 [3,5,83,5,3] []))]))])),(4226107,(Tree.step 4226108 12476267 2 [47,3,3,7,11,3,29,3,7,7] []))])),(2113567,(Tree.step 2113568 9763081 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,5,3,29,3,47,3] [(4226107,(Tree.step 4226108 10757117 2 [47,3,3,7,11,3,3,29,3,47,3,7] []))])),(4226107,(Tree.step 4226108 8222580 2 [3,29] []))])),(1048573,(Tree.step 1048574 5286135 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 6572321 2 [3,13,3,3,0,3,3,47] [(4226107,(Tree.step 4226108 7048942 2 [3,47] []))])),(4226107,(Tree.step 4226108 5620935 2 [3] []))])),(2113567,(Tree.step 2113568 5164826 2 [3,13,3,3,0,3,5,47] [(4226107,(Tree.step 4226108 5454663 2 [3,47] []))])),(4226107,(Tree.step 4226108 4477891 2 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node2 : Tree := (Tree.step 146334 2780350 2 [3,0,3,7,0,3,29,3,3,0,3,0,3,11,3,829,3,3,17,3,5] [(263167,node3),(524287,node51),(528391,(Tree.step 528392 4250027 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,11,3,29] [(2113567,(Tree.step 2113568 5147701 2 [3,13,3,3,0,3,29,47] [(4226107,(Tree.step 4226108 5435566 2 [3,29,47] []))])),(4226107,(Tree.step 4226108 4463790 2 [3,29] []))])),(2113567,(Tree.step 2113568 3301605 2 [] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node73 : Tree := (Tree.step 32888 456671 2 [3,0,3,3,11,3,0,7,3,17,3,5] [(131071,(Tree.step 131072 641961 2 [3,0,3,0,3,7,3,0,3,5,3,11,3] [(263167,(Tree.step 263168 814047 2 [0,3,3,0,3,3,107] [(524287,(Tree.step 524288 962756 2 [3,0,3,107] [(528391,(Tree.step 528392 1136506 2 [3,29,3,59,13,3,0,11] [(1048573,(Tree.step 1048574 1188011 2 [3,29,3,59,3,11] []))]))])),(528391,(Tree.step 528392 962160 2 [] []))])),(524287,(Tree.step 524288 758410 2 [3,0,3] [(528391,(Tree.step 528392 891575 2 [] []))])),(528391,(Tree.step 528392 758004 2 [] []))])),(263167,(Tree.step 263168 568415 2 [0,3,3,0,3,107] [(524287,(Tree.step 524288 666264 2 [3,0,3,107] [(528391,(Tree.step 528392 776330 2 [] []))])),(528391,(Tree.step 528392 665951 2 [] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node1 : Tree := (Tree.step 14786 251363 2 [3,7,3,0,0,3,11,3,7,3,0,3,7] [(16447,node2),(32887,node73),(131071,(Tree.step 131072 316653 2 [3,3,0,7,3,7,3,11] [(263167,(Tree.step 263168 373645 2 [3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private noncomputable def node0 : Tree := (Tree.step 3217 35392 1 [3,0,3,7,0,3,0,3] [(4111,node1),(8191,(Tree.step 8192 90061 2 [3,7,3,3,0,3,11,0,3,7] [(16381,(Tree.step 16382 133099 2 [3,7,3,0,0,3,11,3,7,181,3,7] [(16447,(Tree.step 16448 283878 2 [7,3,0,3,3,11,3,0,7,3,181,3,7,3,7,3,5,3] [(131071,(Tree.step 131072 354124 2 [3,3,0,7,3,3,5,3,11] [(263167,(Tree.step 263168 414402 2 [3] []))])),(263167,(Tree.step 263168 332643 2 [3] []))])),(131071,(Tree.step 131072 158206 2 [3,7] []))])),(16447,(Tree.step 16448 148472 2 [7,3,0,3,11,3,7,3,7,3,7,3,5] [(131071,(Tree.step 131072 174502 2 [3,7,5] []))]))])),(16447,(Tree.step 16448 51994 1 [7,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem verify_branches {fuel f m h l : ℕ} {S O : List ℕ} {ws : List ℕ}
    {cs : List (ℕ×Tree)} (bound : Bounds floorMass ceilMass S O f m h l)
    (table : (decide (h ≤ m) || rows (cs.map Prod.fst) (catalog O m h) ws) = true)
    (checked : ∀z∈cs,validate floorMass ceilMass fuel (z.1::S)
      (z.1::O.filter (fun q => ¬q∣ z.1+1)) (z.1+1) z.2 = true) :
    validate floorMass ceilMass (fuel+1) S O f (.step m h l ws cs) = true := by
  simp only [validate,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨bound,table⟩,List.all_eq_true.mpr checked⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked3 : validate floorMass ceilMass 8 [263167,16447,4111] [263167,16447,4111] 263168 node3=true := by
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
set_option maxHeartbeats 4000000 in
private theorem checked2 : validate floorMass ceilMass 9 [16447,4111] [16447,4111] 16448 node2=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb|hb
    all_goals subst b
    · exact checked3
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked1 : validate floorMass ceilMass 10 [4111] [4111] 4112 node1=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked2
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem checked0 : validate floorMass ceilMass 11 [] [] 608 node0=true := by
  apply verify_branches
  · decide +kernel
  · decide +kernel
  · intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb|hb|hb
    all_goals subst b
    · exact checked1
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y (∅:Finset ℕ) (∅:Finset ℕ)) (after : ∀p∈Y\(∅:Finset ℕ),608≤ p) : False := by
  have lb : floorMass≤ need := by decide +kernel
  have ub : target≤ ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 11 [] [] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257.Foundation991J1778

end

section

/- Eight 991 source windows are incompatible with their ordinary prime support. -/

namespace OMA.Weight257.Eight991
open Finset OMA.Weight257Finite991

theorem no845 {e : ℕ} (je : 845≤ e) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (257^e+1)*2^21*(∏r∈P,(r+1))=2^((257^845:ℕ).log2+1)*257^(e-845)*1766953*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={1783,991,223,31,7}) (O:={1783,991}) (T:=257^e) (i:=(257^845:ℕ).log2+1) (k:=e-845)
    (u:=21) (v:=1766953) (b:=48391) (g:=Foundation991J845.target)
    (@Foundation991J845.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))) (odd_scale (d:=(257^845:ℕ).log2) je) (by decide +kernel) bal

theorem no889 {a : ℕ} (ha : 64≤ a) (da : (257^889:ℕ).log2≤ a) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (2^a+1)*2^0*(∏r∈P,(r+1))=2^(a-(257^889:ℕ).log2)*257^(889)*1*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:=(∅:Finset ℕ)) (O:=(∅:Finset ℕ)) (T:=2^a) (i:=a-(257^889:ℕ).log2) (k:=889)
    (u:=0) (v:=1) (b:=1) (g:=Foundation991J889.target)
    (@Foundation991J889.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=889) da) (by decide +kernel) bal

theorem no933 {e : ℕ} (je : 933≤ e) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (257^e+1)*2^5*(∏r∈P,(r+1))=2^((257^933:ℕ).log2+1)*257^(e-933)*19*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={19,5,3}) (O:={19}) (T:=257^e) (i:=(257^933:ℕ).log2+1) (k:=e-933)
    (u:=5) (v:=19) (b:=15) (g:=Foundation991J933.target)
    (@Foundation991J933.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))) (odd_scale (d:=(257^933:ℕ).log2) je) (by decide +kernel) bal

theorem no1209 {e : ℕ} (je : 1209≤ e) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (257^e+1)*2^11*(∏r∈P,(r+1))=2^((257^1209:ℕ).log2+1)*257^(e-1209)*1783*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={1783,223,7}) (O:={1783}) (T:=257^e) (i:=(257^1209:ℕ).log2+1) (k:=e-1209)
    (u:=11) (v:=1783) (b:=1561) (g:=Foundation991J1209.target)
    (@Foundation991J1209.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))) (odd_scale (d:=(257^1209:ℕ).log2) je) (by decide +kernel) bal

theorem no1253 {a : ℕ} (ha : 64≤ a) (da : (257^1253:ℕ).log2≤ a) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (2^a+1)*2^10*(∏r∈P,(r+1))=2^(a-(257^1253:ℕ).log2)*257^(1253)*991*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={991,31}) (O:={991}) (T:=2^a) (i:=a-(257^1253:ℕ).log2) (k:=1253)
    (u:=10) (v:=991) (b:=31) (g:=Foundation991J1253.target)
    (@Foundation991J1253.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1253) da) (by decide +kernel) bal

theorem no1458 {e : ℕ} (je : 1458≤ e) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (257^e+1)*2^15*(∏r∈P,(r+1))=2^((257^1458:ℕ).log2+1)*257^(e-1458)*18829*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={991,31,19,5,3}) (O:={991,19}) (T:=257^e) (i:=(257^1458:ℕ).log2+1) (k:=e-1458)
    (u:=15) (v:=18829) (b:=465) (g:=Foundation991J1458.target)
    (@Foundation991J1458.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (by omega))) (odd_scale (d:=(257^1458:ℕ).log2) je) (by decide +kernel) bal

theorem no1600 {a : ℕ} (ha : 64≤ a) (da : (257^1600:ℕ).log2≤ a) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (2^a+1)*2^26*(∏r∈P,(r+1))=2^(a-(257^1600:ℕ).log2)*257^(1600)*33572107*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={1783,991,223,31,19,7,5,3}) (O:={1783,991,19}) (T:=2^a) (i:=a-(257^1600:ℕ).log2) (k:=1600)
    (u:=26) (v:=33572107) (b:=725865) (g:=Foundation991J1600.target)
    (@Foundation991J1600.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1600) da) (by decide +kernel) bal

theorem no1778 {a : ℕ} (ha : 64≤ a) (da : (257^1778:ℕ).log2≤ a) {P : Finset ℕ} (off : 607∉P) (o991 : 991∉P) (o1783 : 1783∉P)
    (pr : ∀p∈P,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (bal : (2^a+1)*2^0*(∏r∈P,(r+1))=2^(a-(257^1778:ℕ).log2)*257^(1778)*1*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:=(∅:Finset ℕ)) (O:=(∅:Finset ℕ)) (T:=2^a) (i:=a-(257^1778:ℕ).log2) (k:=1778)
    (u:=0) (v:=1) (b:=1) (g:=Foundation991J1778.target)
    (@Foundation991J1778.reject) pr off o991 o1783
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1778) da) (by decide +kernel) bal

def records : Finset (ℕ×(ℕ×ℕ)) := {(845,5,19), (889,0,1), (933,21,1766953), (1209,15,18829), (1253,10,991), (1458,11,1783), (1600,26,33572107), (1778,0,1)}

theorem reject {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (row : (j,w)∈records) (da : (257^j:ℕ).log2≤ a) (ha : 64≤ a) (je : j≤ e)
    (off : 607∉U∪V) (o991 : 991∉U∪V) (o1783 : 1783∉U∪V)
    (pr : ∀p∈U∪V,607≤ p ∧ p.Prime ∧ ¬3∣ p+1)
    (binary : (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (odd : (257^e+1)*2^(26-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(33572107/w.2)*(∏r∈V,r)) : False := by
  have lu {p : ℕ} (h : p∉U∪V) : p∉U := fun m => h (mem_union_left _ m)
  have rv {p : ℕ} (h : p∉U∪V) : p∉V := fun m => h (mem_union_right _ m)
  have up (p : ℕ) (m : p∈U) := pr p (mem_union_left _ m)
  have vp (p : ℕ) (m : p∈V) := pr p (mem_union_right _ m)
  simp only [records, mem_insert, mem_singleton, Prod.mk.injEq] at row
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no845 je (rv off) (rv o991) (rv o1783) vp odd
  · exact no889 ha da (lu off) (lu o991) (lu o1783) up binary
  · exact no933 je (rv off) (rv o991) (rv o1783) vp odd
  · exact no1209 je (rv off) (rv o991) (rv o1783) vp odd
  · exact no1253 ha da (lu off) (lu o991) (lu o1783) up binary
  · exact no1458 je (rv off) (rv o991) (rv o1783) vp odd
  · exact no1600 ha da (lu off) (lu o991) (lu o1783) up binary
  · exact no1778 ha da (lu off) (lu o991) (lu o1783) up binary

end OMA.Weight257.Eight991

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1.H3 := by
  intro j e a U V w
  dsimp only
  intro row da ha je n607 n991 n1783 pr binary comp
  exact OMA.Weight257.Eight991.reject row da ha je n607 n991 n1783 pr binary comp
