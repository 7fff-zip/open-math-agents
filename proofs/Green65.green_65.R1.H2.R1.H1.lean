import OMAReductions.R_Green65_green_65_R1_H2_R1
/-! Port of openai/math 3344da59991ed94f9ba711217b29c1d760badfa6 (OAI.Combinatorics.SquareDifference,Apache-2.0),adapted to the pinned Mathlib. -/
def OMA.H1:Prop := open Finset in open scoped ComplexConjugate in ∀ {I:Type} [Fintype I] [DecidableEq I] (p:I → ℕ) [∀ i,Fact (p i).Prime],Function.Injective p → ∀ (R:Finset I) (c : ∀i,ZMod (p i)),let m := fun i => if p i=2 then 8 else p i; let D := ∏ i∈R,m i; ∀ (H:ℝ),1≤H → ∀ N:ℕ,1≤N → (D:ℝ)≤(N:ℝ)^(1/1000:ℝ) → H≤(N:ℝ)^(1/1000:ℝ) → 8≤(N:ℝ)^(1/16:ℝ) → let cov := fun (b:ℚ) => b.den∣∏ i,p i^(max 1 (b.den.factorization (p i))); (∀ b:ℚ,(b.den:ℝ)≤(N:ℝ)^(1/8:ℝ) → cov b) → (∀ b:ℚ,b.den≤⌈(D:ℝ)*H⌉₊ → cov b) → (∀ i,p i=2 → i∈R) → (∀ i∈R,if p i=2 then c i=1 else c i≠0) → ∀ {q:ℕ} [NeZero q],N<q → ∀ F G:ZMod q → ℂ,(∑ x,‖F x‖^2)≤N → (∑ x,‖G x‖^2)≤N → (∀ x y,F x*G y≠0 → x.val<y.val ∧ y.val≤N) → (∀ x y m,m∈range N.sqrt → (((m+1)^2:ℕ):ZMod q)=y-x → F x*G y=0) → ∀ s t : ∀i,ZMod (m i),(∀ i∈R,(if p i=2 then 1 else ((c i).val:ZMod (m i))^2)=t i-s i) → (∀ z,F z≠0 → ∀ i∈R,(z.val:ZMod (m i))=s i) → (∀ z,G z≠0 → ∀ i∈R,(z.val:ZMod (m i))=t i) → let J := {i // i∉R}; let X := ∀ i:J,ZMod (m i.1); let ch := fun (u x:X) => ∏ i,ZMod.stdAddChar (u i*x i); let den := fun (u:X) => ∏ i∈univ.filter (fun i => u i≠0),m i.1; let ft := fun (f:X → ℂ) (u:X) => univ.expect fun x => f x*conj (ch u x); let sq := fun (u:X) => univ.expect fun x : ∀ i:J,(ZMod (m i.1))ˣ => ch u (fun i => (x i:ZMod (m i.1))^2); let seq := fun (f:ZMod q → ℂ) (u:X) => (N:ℂ)⁻¹*∑ z,f z*conj (ch u fun i => (z.val:ZMod (m i.1))); ∀ (f g:X → ℂ) (a b:ℝ),0≤a → 0≤b → (∀ u,(den u:ℝ)≤H → ft f u=a*seq F u) → (∀ u,(den u:ℝ)≤H → ft g u=b*seq G u) → ‖∑ u∈univ.filter (fun u => (den u:ℝ)≤H),ft f (-u)*ft g u*sq u‖≤a*b/D*((2^64+3*(4+8*Real.pi)+156+16)*H^(-1/3:ℝ))
def OMA.H2:Prop := open Finset in ∀ ε:ℝ,0<ε → ∃ C:ℝ,0<C ∧ ∀ {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀ j,Fact (p j).Prime],Function.Injective p → ∀ L Q N:ℕ,(0<L ∧ 0<Q ∧ 2*(Q:ℝ)≤L ∧ (Q:ℝ)^5≤L) → Q≤N → ∀ (f:ℕ → ℝ) (M:ℝ),0≤M → (∀ n<L, |f n|≤M) → ∀ t:Finset (Finset J),t⊆univ.filter (fun U => ∏ j∈U,p j≤Q) → ∀ r:ℕ,r=1 ∨ r+1=Fintype.card (Fin 161 → Equiv.Perm (Fin 24)) → (univ.expect fun x : ∀j,ZMod (p j) => (∑ U∈t,(L:ℝ)⁻¹*∑ n∈range L,f n*∏ j∈U,((if x j-(n:ZMod (p j))=0 then (p j:ℝ) else 0)-1))^(2*r)) ≤ (C*M*(N:ℝ)^ε)^(2*r)
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
lemma zls {F:Type} [Field F] [Fintype F]
   {χ:MulChar F ℂ} (hχ:χ ≠ 1) {ψ:AddChar F ℂ}
   (hψ:ψ.IsPrimitive) : ‖gaussSum χ ψ‖ ^ 2 = Fintype.card F := by
 have h := gaussSum_mul_gaussSum_eq_card hχ hψ
 rw [← star_gaussSum_eq] at h
 have hr := congrArg Complex.re h
 simpa [Complex.mul_conj,Complex.sq_norm] using hr
lemma zhq {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) {ψ:AddChar F ℂ} (hψ:ψ ≠ 1) :
   ∑ a:F,ψ (a^2) =
     gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
 classical
 calc
   ∑ a:F,ψ (a^2) =
       ∑ b:F, ∑ a ∈ (univ.filter fun a:F => a^2 = b),ψ (a^2) :=
     (sum_fiberwise univ (fun a:F => a^2) (fun a => ψ (a^2))).symm
   _ = ∑ b:F,((quadraticChar F b:ℂ) + 1) * ψ b := by
     apply sum_congr rfl
     intro b _
     have hc:((univ.filter fun a:F => a^2 = b).card:ℂ) =
         (quadraticChar F b:ℂ) + 1 := by
       have hc' := quadraticChar_card_sqrts hF b
       simp only [Set.toFinset_ofPred] at hc'
       exact_mod_cast hc'
     simp_rw [sum_congr rfl (fun a ha => congrArg ψ (mem_filter.mp ha).2)]
     simp only [sum_const,nsmul_eq_mul,hc]
   _ = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
     simp [add_mul,sum_add_distrib,AddChar.sum_eq_zero_of_ne_one hψ,gaussSum]
lemma zlt {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) {ψ:AddChar F ℂ} (hψ:ψ.IsPrimitive) :
   ‖∑ a:F,ψ (a^2)‖ ^ 2 = Fintype.card F := by
 have hp:ψ ≠ 1 := by simpa using hψ (show (1:F) ≠ 0 from one_ne_zero)
 rw [zhq hF hp]
 apply zls _ hψ
 exact (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr (quadraticChar_ne_one hF)
noncomputable def zJ {F:Type} [Field F] (x:F):ℝ :=
 by
 classical
 exact if x ≠ 0 ∧ IsSquare x then 1 else 0
lemma zhr {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (x:F):zJ x =
     ((quadraticChar F x:ℝ) + 1 - if x = 0 then 1 else 0) / 2 := by
 classical
 by_cases hx:x = 0
 · simp [hx,zJ]
 by_cases hs:IsSquare x
 · simp [zJ,hx,hs,(quadraticChar_one_iff_isSquare hx).mpr hs]
 · simp [zJ,hx,hs,quadraticChar_neg_one_iff_not_isSquare.mpr hs]
lemma zcN {F:Type} [Field F] (x:F) :
   0 ≤ zJ x := by
 classical
 unfold zJ
 split_ifs <;> norm_num
lemma zep {F:Type} [Field F] (x:F) :
   zJ x ≤ 1 := by
 classical
 unfold zJ
 split_ifs <;> norm_num
lemma zlu {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) :
   ∑ x:F,zJ x = (Fintype.card F - 1:ℝ) / 2 := by
 classical
 simp_rw [zhr,sub_div,add_div,sum_sub_distrib,sum_add_distrib,
   ← sum_div]
 have hz : ∑ x:F,(quadraticChar F x:ℝ) = 0 := by
   exact_mod_cast quadraticChar_sum_zero hF
 rw [hz]
 simp only [zero_div,zero_add,sum_const,card_univ,nsmul_eq_mul,mul_one,
   sum_ite_eq',mem_univ,ite_true]
lemma zlv {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) {ψ:AddChar F ℂ} (hψ:ψ ≠ 1) :
   ∑ x:F,(zJ x:ℂ) * ψ x =
     (∑ x:F,ψ (x^2) - 1) / 2 := by
 classical
 rw [zhq hF hψ]
 simp_rw [zhr,Complex.ofReal_div,Complex.ofReal_sub,
   Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_ofNat]
 simp_rw [sub_div,add_div,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
 have hcast (x:F):((if x = 0 then 1 else 0:ℝ):ℂ) =
     if x = 0 then 1 else 0 := by split_ifs <;> simp
 simp_rw [hcast,div_mul_eq_mul_div, ← sum_div]
 simp [AddChar.sum_eq_zero_of_ne_one hψ,gaussSum]
lemma zlw {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (hF:ringChar F ≠ 2) {ψ:AddChar F ℂ} (hψ:ψ.IsPrimitive) :
   ‖∑ x:F,(zJ x:ℂ) * ψ x‖ ≤
     (Real.sqrt (Fintype.card F) + 1) / 2 := by
 have hp:ψ ≠ 1 := by simpa using hψ (show (1:F) ≠ 0 from one_ne_zero)
 have hnorm : ‖∑ a:F,ψ (a^2)‖ = Real.sqrt (Fintype.card F) := by
   rw [← zlt hF hψ,Real.sqrt_sq (norm_nonneg _)]
 rw [zlv hF hp,norm_div]
 norm_num only [Complex.norm_ofNat]
 apply div_le_div_of_nonneg_right _ (by norm_num:(0:ℝ) ≤ 2)
 calc
   ‖(∑ a:F,ψ (a^2)) - 1‖ ≤ ‖∑ a:F,ψ (a^2)‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
   _ = Real.sqrt (Fintype.card F) + 1 := by rw [hnorm,norm_one]
lemma zlx {N:ℕ} [NeZero N] (f g:ZMod N → ℂ) :
   ∑ k:ZMod N,star (ZMod.dft f k) * ZMod.dft g k =
     (N:ℂ) * ∑ x:ZMod N,star (f x) * g x := by
 classical
 have hs (x:ZMod N):star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) :=
   (AddChar.map_neg_eq_conj _ x).symm
 simp_rw [ZMod.dft_apply,smul_eq_mul,star_sum,star_mul,hs,neg_neg,
   sum_mul,mul_sum]
 have hprod (k x y:ZMod N) :
     star (f x) * ZMod.stdAddChar (x * k) *
         (ZMod.stdAddChar (-(y * k)) * g y) =
     ZMod.stdAddChar (k * (x - y)) * (star (f x) * g y) := by
   rw [mul_comm (star (f x)),mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
   congr 2
   ring
 simp_rw [hprod]
 rw [sum_comm]
 simp_rw [sum_comm (f := fun k y:ZMod N =>
   ZMod.stdAddChar (k * ( _ - y)) * (star (f _) * g y))]
 simp_rw [← sum_mul,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N)]
 simp only [Nat.cast_ite,ZMod.card,Nat.cast_zero,ite_mul,zero_mul,
   sub_eq_zero,sum_ite_eq,mem_univ,ite_true]
lemma zhs {N:ℕ} [NeZero N] (f:ZMod N → ℂ) :
   ∑ k:ZMod N, ‖ZMod.dft f k‖ ^ 2 =
     (N:ℝ) * ∑ x:ZMod N, ‖f x‖ ^ 2 := by
 have h := zlx f f
 simp_rw [← starRingEnd_apply,Complex.conj_mul'] at h
 exact_mod_cast h
lemma zly {N:ℕ} [NeZero N] (a b:ZMod N → ℂ) (k:ZMod N) :
   ZMod.dft (fun x => ∑ y:ZMod N,a (x - y) * b y) k =
     ZMod.dft a k * ZMod.dft b k := by
 classical
 simp only [ZMod.dft_apply,smul_eq_mul,mul_sum]
 rw [sum_comm]
 have hshift (y:ZMod N) :
     ∑ x:ZMod N,ZMod.stdAddChar (-(x * k)) * (a (x - y) * b y) =
       ∑ t:ZMod N,ZMod.stdAddChar (-((t + y) * k)) * (a t * b y) := by
   apply Fintype.sum_equiv (Equiv.subRight y)
   intro x
   simp
 simp_rw [hshift,add_mul,neg_add,AddChar.map_add_eq_mul]
 apply sum_congr rfl
 intro y _
 rw [sum_mul]
 apply sum_congr rfl
 intro x _
 ring
lemma zlz {N:ℕ} [NeZero N] (a b:ZMod N → ℂ)
   {M:ℝ} (ha : ∀ k, ‖ZMod.dft a k‖ ≤ M) :
   ∑ x:ZMod N, ‖∑ y:ZMod N,a (x - y) * b y‖ ^ 2 ≤
     M^2 * ∑ y:ZMod N, ‖b y‖ ^ 2 := by
 have hm:0 ≤ M := (norm_nonneg _).trans (ha 0)
 have hbnd : ∑ k:ZMod N,
     ‖ZMod.dft (fun x => ∑ y:ZMod N,a (x - y) * b y) k‖ ^ 2 ≤
     M^2 * ∑ k:ZMod N, ‖ZMod.dft b k‖ ^ 2 := by
   rw [mul_sum]
   apply sum_le_sum
   intro k _
   rw [zly,norm_mul,mul_pow]
   exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha k) 2)
     (sq_nonneg _)
 rw [zhs,zhs] at hbnd
 have hN:(0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
 nlinarith
lemma zlA {p:ℕ} [Fact p.Prime] (hp:p ≠ 2) (k:ZMod p) :
   ‖ZMod.dft (fun x:ZMod p => (zJ x:ℂ) - 1 / 2) k‖ ≤
     (Real.sqrt p + 1) / 2 := by
 have hF:ringChar (ZMod p) ≠ 2 := by simpa only [ZMod.ringChar_zmod_n] using hp
 by_cases hk:k = 0
 · subst k
   rw [ZMod.dft_apply_zero,sum_sub_distrib]
   have hs : ∑ x:ZMod p,(zJ x:ℂ) = (p - 1:ℂ) / 2 := by
     have hsum := zlu hF
     rw [ZMod.card] at hsum
     exact_mod_cast hsum
   rw [hs]
   simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
   have heq:(p - 1:ℂ) / 2 - (p:ℂ) * (1 / 2) = -(1 / 2) := by ring
   rw [heq,norm_neg,norm_div,norm_one]
   norm_num only [Complex.norm_ofNat]
   linarith [Real.sqrt_nonneg (p:ℝ)]
 · let ψ:AddChar (ZMod p) ℂ := ZMod.stdAddChar.mulShift (-k)
   have hn:ψ ≠ 1 := ZMod.isPrimitive_stdAddChar p (neg_ne_zero.mpr hk)
   have hψ:ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hn
   have hdft:ZMod.dft (fun x:ZMod p => (zJ x:ℂ) - 1 / 2) k =
       ∑ x:ZMod p,(zJ x:ℂ) * ψ x := by
     simp only [ZMod.dft_apply,smul_eq_mul,mul_sub,sum_sub_distrib]
     have heq (x:ZMod p):ZMod.stdAddChar (-(x * k)) = ψ x := by
       simp [ψ,AddChar.mulShift_apply,mul_comm]
     simp_rw [heq]
     rw [← sum_mul,AddChar.sum_eq_zero_of_ne_one hn,zero_mul,sub_zero]
     apply sum_congr rfl
     intro x _
     exact mul_comm _ _
   rw [hdft]
   simpa only [ZMod.card] using zlw hF hψ
lemma zlB {p:ℕ} [Fact p.Prime] (hp:p ≠ 2)
   (f:ZMod p → ℝ) :
   ∑ x:ZMod p,(∑ y:ZMod p,(zJ (x - y) - 1 / 2) * f y)^2 ≤
     ((Real.sqrt p + 1) / 2)^2 * ∑ y:ZMod p,(f y)^2 := by
 have h := zlz
   (fun x:ZMod p => (zJ x:ℂ) - 1 / 2)
   (fun x:ZMod p => (f x:ℂ)) (zlA hp)
 have hsum (x:ZMod p) :
     ∑ y:ZMod p,((zJ (x - y):ℂ) - 1 / 2) * (f y:ℂ) =
       ((∑ y:ZMod p,(zJ (x - y) - 1 / 2) * f y:ℝ):ℂ) := by
   push_cast
   rfl
 simp_rw [hsum,Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
 exact h
lemma zlC {p:ℕ} [Fact p.Prime] (hp:p ≠ 2)
   (f g:ZMod p → ℝ) :
   |∑ x:ZMod p, ∑ y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)| ≤
     ((Real.sqrt p + 1) / 2) * Real.sqrt (∑ x:ZMod p,(f x)^2) *
       Real.sqrt (∑ y:ZMod p,(g y)^2) := by
 let c (y:ZMod p) := ∑ x:ZMod p,(zJ (y - x) - 1 / 2) * f x
 have hc := zlB hp f
 have hcs := sum_mul_sq_le_sq_mul_sq univ g c
 have hf:0 ≤ ∑ x:ZMod p,(f x)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
 have hg:0 ≤ ∑ y:ZMod p,(g y)^2 := sum_nonneg (fun _ _ => sq_nonneg _)
 have hM:0 ≤ (Real.sqrt (p:ℝ) + 1) / 2 := by positivity
 have hbnd:(∑ y:ZMod p,g y * c y)^2 ≤
     (((Real.sqrt p + 1) / 2) * Real.sqrt (∑ x:ZMod p,(f x)^2) *
       Real.sqrt (∑ y:ZMod p,(g y)^2))^2 := by
   simp only [mul_pow,Real.sq_sqrt hf,Real.sq_sqrt hg]
   calc
     _ ≤ (∑ y:ZMod p,(g y)^2) * (∑ y:ZMod p,(c y)^2) := hcs
     _ ≤ (∑ y:ZMod p,(g y)^2) *
         (((Real.sqrt p + 1) / 2)^2 * ∑ x:ZMod p,(f x)^2) :=
       mul_le_mul_of_nonneg_left hc hg
     _ = _ := by ring
 have heq:(∑ x:ZMod p, ∑ y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)) =
     ∑ y:ZMod p,g y * c y := by
   rw [sum_comm]
   simp only [c,mul_sum]
   apply sum_congr rfl
   intro y _
   apply sum_congr rfl
   intro x _
   ring
 rw [heq]
 exact abs_le_of_sq_le_sq hbnd (mul_nonneg (mul_nonneg hM (Real.sqrt_nonneg _))
   (Real.sqrt_nonneg _))
lemma zlD {p:ℕ} [Fact p.Prime] (hp:p ≠ 2)
   (f g:ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
   |(∑ x:ZMod p, ∑ y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)) / (p:ℝ)^2| ≤
     (Real.sqrt p + 1) / (2 * p) := by
 have hnp:(0:ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
 have hfp : ∑ x:ZMod p,(f x)^2 ≤ (p:ℝ) := by
   calc
     _ ≤ ∑ _x:ZMod p,(1:ℝ) := sum_le_sum (fun x _ => by
       have := (sq_le_sq₀ (abs_nonneg (f x)) zero_le_one).mpr (hf x)
       simpa only [sq_abs,one_pow] using this)
     _ = _ := by simp
 have hgp : ∑ x:ZMod p,(g x)^2 ≤ (p:ℝ) := by
   calc
     _ ≤ ∑ _x:ZMod p,(1:ℝ) := sum_le_sum (fun x _ => by
       have := (sq_le_sq₀ (abs_nonneg (g x)) zero_le_one).mpr (hg x)
       simpa only [sq_abs,one_pow] using this)
     _ = _ := by simp
 have h := zlC hp f g
 have hh : |∑ x:ZMod p, ∑ y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)| ≤
     ((Real.sqrt p + 1) / 2) * p := by
   calc
     _ ≤ _ := h
     _ ≤ ((Real.sqrt p + 1) / 2) * Real.sqrt (p:ℝ) * Real.sqrt (p:ℝ) := by
       gcongr
     _ = _ := by rw [mul_assoc, ← pow_two,Real.sq_sqrt hnp.le]
 rw [abs_div,abs_of_pos (pow_pos hnp 2)]
 calc
   _ ≤ (((Real.sqrt p + 1) / 2) * p) / (p:ℝ)^2 :=
     div_le_div_of_nonneg_right hh (by positivity)
   _ = _ := by field_simp
lemma zht {W X:Type} [Fintype W] [Fintype X] [Nonempty X]
   [DecidableEq W] (u:W) (H:(W → X) → ℝ) :
   (𝔼 z:W → X,𝔼 x:X,H (Function.update z u x)) = 𝔼 z:W → X,H z := by
 let e:((W → X) × X) ≃ ((W → X) × X) :=
   { toFun := fun a => (Function.update a.1 u a.2,a.1 u)
     invFun := fun a => (Function.update a.1 u a.2,a.1 u)
     left_inv := by rintro ⟨z,x⟩; simp
     right_inv := by rintro ⟨z,x⟩; simp }
 have he := Fintype.expect_equiv e
   (fun a:(W → X) × X => H (Function.update a.1 u a.2))
   (fun a:(W → X) × X => H a.1) (fun _ => rfl)
 rw [← univ_product_univ,expect_product,expect_product] at he
 simpa only [expect_const univ_nonempty] using he
lemma zlE {W X:Type} [Fintype W] [Fintype X] [Nonempty X]
   [DecidableEq W] (u v:W) (H:(W → X) → ℝ) :
   (𝔼 z:W → X,𝔼 x:X,𝔼 y:X,
     H (Function.update (Function.update z u x) v y)) = 𝔼 z:W → X,H z := by
 calc
   _ = 𝔼 z:W → X,𝔼 y:X,H (Function.update z v y) :=
     zht u (fun z => 𝔼 y:X,H (Function.update z v y))
   _ = _ := zht v H
lemma zlF {p:ℕ} [Fact p.Prime] (hp:p ≠ 2)
   (f g:ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
   |𝔼 x:ZMod p,𝔼 y:ZMod p,
       f x * g y * (zJ (y - x) - 1 / 2)| ≤
     (Real.sqrt p + 1) / (2 * p) := by
 have h := zlD hp f g hf hg
 simpa only [Fintype.expect_eq_sum_div_card,ZMod.card, ← sum_div,div_div,
   ← pow_two] using h
lemma zlG {W X:Type} [DecidableEq W]
   (E:Finset (W × W)) (A:X → X → ℝ) {u v:W} (huv:u ≠ v)
   (he : ∀ e ∈ E, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)))
   (z:W → X) (x y:X) :
   (∏ e ∈ E,A ((Function.update (Function.update z u x) v y) e.1)
       ((Function.update (Function.update z u x) v y) e.2)) =
     (∏ e ∈ E,if e.1 = v ∨ e.2 = v then 1 else
       A ((Function.update z u x) e.1) ((Function.update z u x) e.2)) *
     (∏ e ∈ E,if e.1 = v ∨ e.2 = v then
       A ((Function.update z v y) e.1) ((Function.update z v y) e.2) else 1) := by
 classical
 rw [← prod_mul_distrib]
 apply prod_congr rfl
 intro e heE
 by_cases hv:e.1 = v ∨ e.2 = v
 · have hne1:e.1 ≠ u := by
     have := he e heE
     aesop
   have hne2:e.2 ≠ u := by
     have := he e heE
     aesop
   simp [hv,Function.update_apply,hne1,hne2]
 · have hv1 := (not_or.mp hv).1
   have hv2 := (not_or.mp hv).2
   simp [Function.update_apply,hv1,hv2]
lemma zlH {W X:Type} [Fintype W] [Fintype X] [Nonempty X]
   [DecidableEq W] (E:Finset (W × W)) (A:X → X → ℝ)
   (hA0 : ∀ x y,0 ≤ A x y) (hA1 : ∀ x y,A x y ≤ 1)
   {δ:ℝ} (hmix : ∀ f g:X → ℝ,(∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
     |𝔼 x:X,𝔼 y:X,f x * g y * (A x y - 1 / 2)| ≤ δ)
   {u v:W} (huv:u ≠ v)
   (he : ∀ e ∈ E, ¬ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))) :
   |𝔼 z:W → X,(A (z u) (z v) - 1 / 2) * ∏ e ∈ E,A (z e.1) (z e.2)| ≤ δ := by
 classical
 let F (z:W → X) (x:X) := ∏ e ∈ E,if e.1 = v ∨ e.2 = v then 1 else
   A ((Function.update z u x) e.1) ((Function.update z u x) e.2)
 let G (z:W → X) (y:X) := ∏ e ∈ E,if e.1 = v ∨ e.2 = v then
   A ((Function.update z v y) e.1) ((Function.update z v y) e.2) else 1
 have hF (z:W → X) (x:X) : |F z x| ≤ 1 := by
   dsimp [F]
   rw [abs_prod]
   apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
   intro e _
   split_ifs
   · norm_num
   · rw [abs_of_nonneg (hA0 _ _)]
     exact hA1 _ _
 have hG (z:W → X) (y:X) : |G z y| ≤ 1 := by
   dsimp [G]
   rw [abs_prod]
   apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
   intro e _
   split_ifs
   · rw [abs_of_nonneg (hA0 _ _)]
     exact hA1 _ _
   · norm_num
 let H (z:W → X) := (A (z u) (z v) - 1 / 2) * ∏ e ∈ E,A (z e.1) (z e.2)
 have hH (z:W → X) (x y:X) :
     H (Function.update (Function.update z u x) v y) =
       F z x * G z y * (A x y - 1 / 2) := by
   dsimp [H,F,G]
   rw [zlG E A huv he]
   simp only [Function.update_of_ne huv,Function.update_self]
   ring
 change |𝔼 z:W → X,H z| ≤ δ
 rw [← zlE u v H]
 simp_rw [hH]
 calc
   _ ≤ 𝔼 z:W → X, |𝔼 x:X,𝔼 y:X,
       F z x * G z y * (A x y - 1 / 2)| := abs_expect_le _ _
   _ ≤ δ := expect_le univ_nonempty (fun z _ => hmix (F z) (G z) (hF z) (hG z))
lemma zlI {W X:Type} [Fintype W] [Fintype X] [Nonempty X]
   [DecidableEq W] (E:Finset (W × W)) (A:X → X → ℝ)
   (hA0 : ∀ x y,0 ≤ A x y) (hA1 : ∀ x y,A x y ≤ 1)
   {δ:ℝ} (hδ:0 ≤ δ)
   (hmix : ∀ f g:X → ℝ,(∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
     |𝔼 x:X,𝔼 y:X,f x * g y * (A x y - 1 / 2)| ≤ δ)
   (hnoloop : ∀ e ∈ E,e.1 ≠ e.2)
   (hnoopp : ∀ e ∈ E,(e.2,e.1) ∉ E) :
   |(𝔼 z:W → X, ∏ e ∈ E,A (z e.1) (z e.2)) - (1 / 2:ℝ)^E.card| ≤
     E.card * δ := by
 classical
 induction E using Finset.induction_on with
 | empty => simp
 | @insert e E hne ih =>
   have hloop := hnoloop e (mem_insert_self e E)
   have hcross : ∀ a ∈ E, ¬ ((a.1 = e.1 ∧ a.2 = e.2) ∨
       (a.1 = e.2 ∧ a.2 = e.1)) := by
     intro a ha h
     rcases h with h | h
     · have hae:a = e := Prod.ext h.1 h.2
       exact hne (hae ▸ ha)
     · have hae:a = (e.2,e.1) := Prod.ext h.1 h.2
       exact hnoopp e (mem_insert_self e E) (mem_insert_of_mem (hae ▸ ha))
   have herr := zlH E A hA0 hA1 hmix hloop hcross
   have hind := ih (fun a ha => hnoloop a (mem_insert_of_mem ha))
     (fun a ha hop => hnoopp a (mem_insert_of_mem ha) (mem_insert_of_mem hop))
   let S:ℝ := 𝔼 z:W → X, ∏ a ∈ E,A (z a.1) (z a.2)
   let R:ℝ := 𝔼 z:W → X,
     (A (z e.1) (z e.2) - 1 / 2) * ∏ a ∈ E,A (z a.1) (z a.2)
   have heq:(𝔼 z:W → X, ∏ a ∈ insert e E,A (z a.1) (z a.2)) =
       R + (1 / 2) * S := by
     dsimp [R,S]
     simp only [prod_insert hne,sub_mul,expect_sub_distrib, ← mul_expect]
     ring
   rw [heq,card_insert_of_notMem hne,pow_succ,Nat.cast_add,Nat.cast_one]
   have hrewrite:R + 1 / 2 * S - (1 / 2:ℝ)^E.card * (1 / 2) =
       R + 1 / 2 * (S - (1 / 2:ℝ)^E.card) := by ring
   rw [hrewrite]
   calc
     _ ≤ |R| + |1 / 2 * (S - (1 / 2:ℝ)^E.card)| := abs_add_le _ _
     _ = |R| + 1 / 2 * |S - (1 / 2:ℝ)^E.card| := by
       rw [abs_mul]
       norm_num
     _ ≤ δ + 1 / 2 * (E.card * δ) := add_le_add herr (mul_le_mul_of_nonneg_left hind (by norm_num))
     _ ≤ (E.card + 1) * δ := by nlinarith [mul_nonneg (Nat.cast_nonneg E.card) hδ]
lemma zhu {W:Type} [Fintype W] [DecidableEq W]
   {p:ℕ} [Fact p.Prime] (hp:p ≠ 2) (E:Finset (W × W))
   (hnoloop : ∀ e ∈ E,e.1 ≠ e.2) (hnoopp : ∀ e ∈ E,(e.2,e.1) ∉ E) :
   |(𝔼 z:W → ZMod p, ∏ e ∈ E,zJ (z e.2 - z e.1)) -
     (1 / 2:ℝ)^E.card| ≤ E.card * ((Real.sqrt p + 1) / (2 * p)) := by
 exact zlI E (fun x y:ZMod p => zJ (y - x))
   (fun _ _ => zcN _) (fun _ _ => zep _)
   (by positivity) (zlF hp) hnoloop hnoopp
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
def zck {I J A B:Type} (dir:I → J → Bool)
   (e:(I × J) × (A × B)):((I × A) ⊕ (J × B)) × ((I × A) ⊕ (J × B)) :=
 if dir e.1.1 e.1.2 then
   (Sum.inl (e.1.1,e.2.1),Sum.inr (e.1.2,e.2.2))
 else (Sum.inr (e.1.2,e.2.2),Sum.inl (e.1.1,e.2.1))
noncomputable def zL {I J:Type} {p:ℕ} [Fact p.Prime]
   (E:Finset (I × J)) (dir:I → J → Bool) (x:I → ZMod p) (y:J → ZMod p):ℝ :=
 ∏ e ∈ E,if dir e.1 e.2 then zJ (y e.2 - x e.1)
   else zJ (x e.1 - y e.2)
def zlO (I J X:Type) :
   ((I × Bool) ⊕ (J × Bool) → X) ≃ ((I → X) × (I → X)) × ((J → X) × (J → X)) where
 toFun z := ((fun i => z (.inl (i,false)),fun i => z (.inl (i,true))),
   (fun j => z (.inr (j,false)),fun j => z (.inr (j,true))))
 invFun z := fun w => match w with
   | .inl (i,false) => z.1.1 i
   | .inl (i,true) => z.1.2 i
   | .inr (j,false) => z.2.1 j
   | .inr (j,true) => z.2.2 j
 left_inv z := by funext w; rcases w with ⟨i,b⟩ | ⟨j,b⟩ <;> cases b <;> rfl
 right_inv z := rfl
lemma zhw {p:ℕ} [Fact p.Prime] :
   (Real.sqrt p + 1) / (2 * p) ≤ (p:ℝ)^(-(1:ℝ) / 2) := by
 have hp:(0:ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
 have hp1:(1:ℝ) ≤ p := by exact_mod_cast (Nat.Prime.one_lt Fact.out).le
 have hs:(1:ℝ) ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp1
 rw [show -(1:ℝ) / 2 = 1 / 2 - 1 by norm_num,Real.rpow_sub hp,
   Real.rpow_one, ← Real.sqrt_eq_rpow]
 apply (div_le_div_iff₀ (by positivity) hp).mpr
 nlinarith
noncomputable def zap {I J:Type} [Fintype I] [DecidableEq J]
   (A:Matrix I I ℝ) (j k:I → J):ℝ :=
 ∑ x:I, ∑ y:I,A x y * (if j x = k y then 1 else 0)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
abbrev zu (B:Type) (h:ℕ) := B → Equiv.Perm (Fin h)
abbrev zaU (h:ℕ) := {p:Fin h × Fin h // p.1 < p.2}
def zaF {B:Type} [DecidableEq B] {h:ℕ}
   (v:zu B h) (b:B) (p:zaU h):zu B h :=
 Function.update v b (v b * Equiv.swap p.1.1 p.1.2)
def reflect {B:Type} [DecidableEq B] {h:ℕ}
   (b:B) (α β:Fin h) (v:zu B h):zu B h :=
 Function.update v b (Equiv.swap α β * v b)
def zbo {B:Type} {h:ℕ} (b:B) (α β:Fin h) (v:zu B h):Prop :=
 (v b).symm α < (v b).symm β
instance zAE {B:Type} {h:ℕ} (b:B) (α β:Fin h) :
   DecidablePred (zbo b α β) :=
 fun v => inferInstanceAs (Decidable ((v b).symm α < (v b).symm β))
lemma zcO {B:Type} [DecidableEq B] {h:ℕ}
   (b:B) (α β:Fin h):Function.Involutive (reflect b α β) := by
 intro v
 ext a
 by_cases hab:a = b
 · subst a
   simp [reflect, ← mul_assoc]
 · simp [reflect,hab]
lemma zhz {B:Type} [DecidableEq B] {h:ℕ}
   (b:B) (α β:Fin h) (v:zu B h) :
   zbo b α β (reflect b α β v) ↔ (v b).symm β < (v b).symm α := by
 simp [zbo,reflect,Equiv.Perm.mul_def]
noncomputable def zab {B:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (S:Finset B) (δ:ℝ) (v w:zu B h):ℝ :=
 ∑ b ∈ S, ∑ p:zaU h,
   if w = zaF v b p then δ^(p.1.2.val - p.1.1.val) else 0
lemma zeq {B:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (S:Finset B) {δ:ℝ} (hδ:0 ≤ δ) (v w:zu B h) :
   0 ≤ zab S δ v w := by
 unfold zab
 positivity
abbrev zo {B:Type} {h:ℕ} (b:B) (α β:Fin h) :=
 {v:zu B h // zbo b α β v}
noncomputable def zcx {B:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (S:Finset B) (δ:ℝ) (b:B) (α β:Fin h) :
   Matrix (zo b α β) (zo b α β) ℝ :=
 Matrix.of fun x y => zab S δ x.1 (reflect b α β y.1)
def zn:ℕ := 24
def zx:ℕ := 80
def zc:ℕ := 2 * zx + 1
noncomputable def zam:ℝ := 1 / (10 * (zn:ℝ)^2)
noncomputable def zcP:ℝ := (9 / 10) * zam^(zn - 1)
lemma zdf:0 < zam := by norm_num [zam,zn]
lemma zhC:zam ≤ 1 := by norm_num [zam,zn]
lemma zfc {B:Type} [DecidableEq B] {h:ℕ}
   (b:B) {α β:Fin h} (hαβ:α ≠ β) (v:zu B h) :
   zbo b α β (reflect b α β v) ↔ ¬ zbo b α β v := by
 rw [zhz]
 have hne:(v b).symm α ≠ (v b).symm β := (v b).symm.injective.ne hαβ
 exact lt_iff_not_ge.trans (not_congr (le_iff_lt_or_eq.trans (or_iff_left hne)))
noncomputable def zaG {B:Type} [DecidableEq B] {h:ℕ}
   (b:B) {α β:Fin h} (hαβ:α ≠ β) :
   zo b α β ⊕ zo b α β ≃ zu B h where
 toFun := Sum.elim Subtype.val (fun v => reflect b α β v.1)
 invFun := fun v => if hp:zbo b α β v then Sum.inl ⟨v,hp⟩ else
   Sum.inr ⟨reflect b α β v,(zfc b hαβ v).mpr hp⟩
 left_inv := by
   rintro (x | x)
   · simp [x.2]
   · have hn : ¬ zbo b α β (reflect b α β x.1) := by
       rw [zfc b hαβ]
       exact not_not.mpr x.2
     simp [hn]
     exact Subtype.ext (zcO b α β x.1)
 right_inv := by
   intro v
   by_cases hv:zbo b α β v
   · simp [hv]
   · simp only [dif_neg hv,Sum.elim_inr]
     exact zcO b α β v
lemma zhD {B:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (b:B) {α β:Fin h} (hαβ:α ≠ β) :
   2 * Fintype.card (zo b α β) = (Nat.factorial h)^Fintype.card B := by
 classical
 have hh := Fintype.card_congr (zaG b hαβ)
 simpa [Fintype.card_sum,Fintype.card_fun,Fintype.card_perm,two_mul] using hh
def zbS {B G:Type} [Fintype B] [DecidableEq G] [Group G]
   (c:G) (T:ℕ) (u v:B → G):Prop :=
 T ≤ (univ.filter fun b => v b = u b * c).card
lemma zmp {B G:Type} [Fintype B] [DecidableEq G] [Group G]
   {c:G} (hc:c ≠ 1) {T:ℕ} (hT:0 < T) (u:B → G) : ¬ zbS c T u u := by
 have hh (b:B):u b ≠ u b * c := by
   intro hh
   apply hc
   exact (mul_left_cancel (show u b * c = u b * 1 by simpa using hh.symm))
 simp [zbS,hh,hT.not_ge]
lemma zmq {B G:Type} [Fintype B] [DecidableEq G] [Group G]
   {c:G} (hc:c^2 ≠ 1) {T:ℕ} (hT:Fintype.card B < 2 * T)
   {u v:B → G} (huv:zbS c T u v) : ¬ zbS c T v u := by
 classical
 intro hvu
 let s := univ.filter fun b:B => v b = u b * c
 let t := univ.filter fun b:B => u b = v b * c
 have hdis:Disjoint s t := by
   rw [disjoint_left]
   intro b hbs hbt
   have hs:v b = u b * c := (mem_filter.mp hbs).2
   have ht:u b = v b * c := (mem_filter.mp hbt).2
   apply hc
   apply mul_left_cancel (a := u b)
   calc
     u b * c^2 = (u b * c) * c := by rw [pow_two,mul_assoc]
     _ = u b := by rw [← hs, ← ht]
     _ = u b * 1 := (mul_one _).symm
 have hcard:s.card + t.card ≤ Fintype.card B := by
   rw [← card_union_of_disjoint hdis]
   exact card_le_univ _
 change T ≤ s.card at huv
 change T ≤ t.card at hvu
 omega
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
noncomputable def zdg {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (j:I → J):ℝ := (1 / 2) * zap H j j
noncomputable def zaJ {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (j:I → J):ℝ := Real.exp (zdg H j)
lemma zmv {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (hH : ∀ x y,0 ≤ H x y) (j:I → J) :
   0 ≤ zdg H j := by
 unfold zdg zap
 apply mul_nonneg (by norm_num)
 exact sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (hH x y) (by positivity)
lemma zfP {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (hH : ∀ x y,0 ≤ H x y) (j:I → J) :
   1 ≤ zaJ H j := Real.one_le_exp_iff.mpr (zmv H hH j)
lemma zmA (h:ℕ):Fintype.card (zaU h) = h.choose 2 := by
 simpa [Fintype.card_subtype] using (Fintype.card_product_filter_lt (α := Fin h))
lemma zmB {B:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (S:Finset B) (δ:ℝ) (v:zu B h) :
   ∑ w:zu B h,zab S δ v w =
     ∑ _b ∈ S, ∑ p:zaU h,δ^(p.1.2.val - p.1.1.val) := by
 classical
 unfold zab
 rw [sum_comm]
 apply sum_congr rfl
 intro b _
 rw [sum_comm]
 simp
lemma zmC {B:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (S:Finset B) {δ:ℝ} (hδ:0 ≤ δ) (hδ1:δ ≤ 1) (v:zu B h) :
   ∑ w:zu B h,zab S δ v w ≤ (S.card:ℝ) * (h.choose 2:ℝ) * δ := by
 rw [zmB]
 calc
   _ ≤ ∑ _b ∈ S, ∑ _p:zaU h,δ := by
     apply sum_le_sum
     intro b _
     apply sum_le_sum
     intro p _
     have hg:1 ≤ p.1.2.val - p.1.1.val := by have := p.2; omega
     simpa using pow_le_pow_of_le_one hδ hδ1 hg
   _ = _ := by simp [zmA,mul_assoc]
abbrev za := zu (Fin zc) zn
abbrev zbT (S:Finset (Fin zc)) :=
 {b:Fin zc // b ∉ S} → Equiv.Perm (Fin zn)
def zbK:ℕ := Nat.factorial zn / 2
abbrev zS (S:Finset (Fin zc)) := Fin (zbK^S.card)
abbrev zag (S:Finset (Fin zc)) := zbT S × zS S
def zax (S:Finset (Fin zc)) (v:za):zbT S :=
 fun b => v b.1
def zbh:Equiv.Perm (Fin zn) := finRotate zn
def zf (j:ℕ):za := fun _ => zbh^j
lemma zfR:zbh ≠ 1 := by decide
lemma zmD:zbh^2 ≠ 1 := by decide
lemma zer:0 < zbK := by norm_num [zbK,zn]
instance zAF (S:Finset (Fin zc)):Nonempty (zS S) :=
 Fin.pos_iff_nonempty.mp (pow_pos zer _)
lemma zhF (S:Finset (Fin zc)) :
   Fintype.card {b:Fin zc // b ∉ S} = zc - S.card := by
 classical
 rw [Fintype.card_subtype]
 have heq:(univ.filter fun b:Fin zc => b ∉ S) = univ \ S := by ext; simp
 rw [heq,card_sdiff_of_subset (subset_univ S)]
 simp
noncomputable def zay (S:Finset (Fin zc)) :
   Finset (zag S × zag S) := by
 classical
 exact if S.card ≤ zx then
   univ.filter fun e => zbS zbh (zx + 1) e.1.1 e.2.1 else ∅
lemma zhG (S:Finset (Fin zc))
   (e:zag S × zag S) (he:e ∈ zay S):e.1 ≠ e.2 := by
 classical
 unfold zay at he
 split_ifs at he with hs
 · intro heq
   have hh := (mem_filter.mp he).2
   rw [heq] at hh
   exact zmp zfR (by norm_num [zx]) e.2.1 hh
 · simp at he
lemma zfS (S:Finset (Fin zc))
   (e:zag S × zag S) (he:e ∈ zay S) :
   (e.2,e.1) ∉ zay S := by
 classical
 unfold zay at he ⊢
 split_ifs at he ⊢ with hs
 · intro hop
   apply zmq zmD _ (mem_filter.mp he).2 (mem_filter.mp hop).2
   rw [zhF]
   simp only [zc,zx]
   omega
 · simp at he
noncomputable def zbu (S:Finset (Fin zc))
   (j:za → zS S):ℝ := zaJ (zab S zam) j
noncomputable def zaz {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (Y:zag S → ZMod p):ℝ :=
 ∏ e ∈ zay S,zJ (Y e.2 - Y e.1)
def zbv {p:ℕ} (S:Finset (Fin zc))
   (Y:zag S → ZMod p) (j:za → zS S) :
   za → ZMod p := fun v => Y (zax S v,j v)
noncomputable def zM {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (G:(za → ZMod p) → ℝ):ℝ :=
 𝔼 Y:zag S → ZMod p,𝔼 j:za → zS S,
   zaz S Y * zbu S j * G (zbv S Y j)
noncomputable def zce {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (b:Fin zc) (α β:Fin zn) (F:(zo b α β → ZMod p) → ℝ):ℝ :=
 zM S (fun z => F (fun x => z x.1) * F (fun x => z (reflect b α β x.1)))
lemma zfe {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (Y:zag S → ZMod p):0 ≤ zaz S Y := by
 unfold zaz
 exact prod_nonneg fun e _ => zcN _
lemma zmK {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (Y:zag S → ZMod p):zaz S Y ≤ 1 := by
 unfold zaz
 exact Finset.prod_le_one (fun e _ => zcN _) (fun e _ => zep _)
lemma zmN {I J:Type} [Fintype I] [DecidableEq J]
   (H:Matrix I I ℝ) (hH : ∀ x y,0 ≤ H x y) (C:ℝ)
   (hC : ∀ x, ∑ y,H x y ≤ C) (j:I → J) :
   zdg H j ≤ (Fintype.card I:ℝ) * C / 2 := by
 unfold zdg zap
 calc
   _ ≤ (1 / 2:ℝ) * ∑ x, ∑ y,H x y := by
     apply mul_le_mul_of_nonneg_left _ (by norm_num)
     apply sum_le_sum
     intro x _
     apply sum_le_sum
     intro y _
     split_ifs <;> simp_all
   _ ≤ (1 / 2:ℝ) * ∑ _x:I,C :=
     mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hC x) (by norm_num)
   _ = _ := by simp; ring
noncomputable def zaN:ℝ :=
 Real.exp ((Fintype.card za:ℝ) * (zx + 1) *
   (zn.choose 2:ℝ) * zam / 2)
lemma zdL:0 < zaN := Real.exp_pos _
lemma zhH (S:Finset (Fin zc))
   (j:za → zS S):1 ≤ zbu S j :=
 zfP _ (zeq S zdf.le) j
lemma zhI (S:Finset (Fin zc)) (hS:S.card ≤ zx + 1)
   (j:za → zS S):zbu S j ≤ zaN := by
 unfold zbu zaN zaJ
 apply Real.exp_le_exp.mpr
 refine (zmN (zab S zam) (zeq S zdf.le)
   ((S.card:ℝ) * (zn.choose 2:ℝ) * zam)
   (zmC S zdf.le zhC) j).trans ?_
 have hSc:(S.card:ℝ) ≤ (zx:ℝ) + 1 := by exact_mod_cast hS
 have hδ := zdf.le
 calc
   _ ≤ (Fintype.card za:ℝ) *
       (((zx:ℝ) + 1) * (zn.choose 2:ℝ) * zam) / 2 := by gcongr
   _ = _ := by ring
lemma zdw {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (G:(za → ZMod p) → ℝ) (hG : ∀ z,0 ≤ G z) :
   0 ≤ zM S G := by
 apply expect_nonneg
 intro Y _
 apply expect_nonneg
 intro j _
 exact mul_nonneg (mul_nonneg (zfe S Y)
   (le_trans (by norm_num) (zhH S j))) (hG _)
lemma zhJ {p:ℕ} [Fact p.Prime] (S:Finset (Fin zc))
   (hS:S.card ≤ zx + 1):zM (p := p) S (fun _ => 1) ≤ zaN := by
 unfold zM
 calc
   _ ≤ 𝔼 _Y:zag S → ZMod p,
       𝔼 _j:za → zS S,zaN := by
     apply expect_le_expect
     intro Y _
     apply expect_le_expect
     intro j _
     rw [mul_one]
     calc
       zaz S Y * zbu S j ≤ 1 * zbu S j :=
         mul_le_mul_of_nonneg_right (zmK S Y)
           (le_trans (by norm_num) (zhH S j))
       _ ≤ zaN := by simpa using zhI S hS j
   _ = _ := by simp
lemma zhL (j:za → zS ∅):zbu ∅ j = 1 := by
 simp [zbu,zaJ,zdg,zap,zab]
lemma zmR {p:ℕ} [Fact p.Prime] (hp:p ≠ 2) :
   |zM (p := p) ∅ (fun _ => 1) -
       (1 / 2:ℝ)^(zay ∅).card| ≤
     ((zay ∅).card:ℝ) * ((Real.sqrt p + 1) / (2 * p)) := by
 have heq:zM (p := p) ∅ (fun _ => 1) =
     𝔼 Y:zag ∅ → ZMod p,zaz ∅ Y := by
   simp [zM,zhL]
 rw [heq]
 exact zhu hp (zay ∅) (zhG ∅) (zfS ∅)
noncomputable def zdM {B:Type} [DecidableEq B] {h:ℕ}
   (b:B) (α β:Fin h):Equiv.Perm (zu B h) :=
 Function.Involutive.toPerm (reflect b α β) (zcO b α β)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
noncomputable def zff (S:Finset (Fin zc))
   (b:Fin zc) (α β:Fin zn):Equiv.Perm (zbT S) :=
 Function.Involutive.toPerm
   (fun u a => (if a.1 = b then Equiv.swap α β else 1) * u a)
   (by
     intro u
     funext a
     by_cases ha:a.1 = b <;> simp [ha, ← mul_assoc])
noncomputable def zbU (S:Finset (Fin zc))
   (b:Fin zc) (α β:Fin zn):Equiv.Perm (zag S) :=
 Equiv.prodCongr (zff S b α β) (Equiv.refl _)
def zfg {h:ℕ} (w:Equiv.Perm (Fin h)):ℤ :=
 ∑ i:Fin h,(i.val:ℤ) * ((w.symm i).val:ℤ)
def zcy {B:Type} [Fintype B] {h:ℕ} (v:zu B h):ℤ :=
 ∑ b:B,zfg (v b)
def zaV {B:Type} [DecidableEq B] {h:ℕ} (b:B) (α β:Fin h)
   (v:zu B h):zu B h :=
 if zbo b α β v then v else reflect b α β v
abbrev zes (B:Type) (h:ℕ) := B × zaU h
def foldMap {B:Type} [DecidableEq B] {h:ℕ} (cs:List (zes B h)) :
   zu B h → zu B h :=
 cs.foldr (fun c f => zaV c.1 c.2.1.1 c.2.1.2 ∘ f) id
noncomputable def zaq {I:Type} {p:ℕ} [Fact p.Prime]
   (E:Finset (I × I)) (z:I → ZMod p):ℝ :=
 ∏ e ∈ E,zJ (z e.2 - z e.1)
noncomputable def zcl {I:Type} [Fintype I]
   (E:Finset ((I ⊕ I) × (I ⊕ I))):Finset (I × I) := by
 classical
 exact univ.filter fun e => (Sum.inl e.1,Sum.inl e.2) ∈ E
noncomputable def zcm {I:Type} [Fintype I]
   (E:Finset ((I ⊕ I) × (I ⊕ I))):Finset (I × I) := by
 classical
 exact univ.filter fun e => (Sum.inl e.1,Sum.inr e.2) ∈ E ∨
   (Sum.inr e.2,Sum.inl e.1) ∈ E
noncomputable def zdN {I:Type}
   (E:Finset ((I ⊕ I) × (I ⊕ I))) (i j:I):Bool := by
 classical
 exact decide ((Sum.inl i,Sum.inr j) ∈ E)
open scoped Classical
noncomputable def zbi {I K:Type} [Fintype I]
   (e:I ≃ K) (E:Finset (K × K)):Finset (I × I) := by
 classical
 exact univ.filter fun ij => (e ij.1,e ij.2) ∈ E
abbrev zet (S:Finset (Fin zc)) (b:Fin zc) (hb:b ∉ S)
   (α β:Fin zn) := zo (⟨b,hb⟩ : {c:Fin zc // c ∉ S}) α β
abbrev zbB (S:Finset (Fin zc)) (b:Fin zc) (hb:b ∉ S)
   (α β:Fin zn) := zet S b hb α β × zS S
noncomputable instance zAG (S:Finset (Fin zc))
   (b:Fin zc) (hb:b ∉ S) (α β:Fin zn) :
   Fintype (zbB S b hb α β) := by
 classical
 unfold zbB
 infer_instance
noncomputable def zbL (S:Finset (Fin zc))
   (b:Fin zc) (hb:b ∉ S) {α β:Fin zn} (hne:α ≠ β) :
   zbB S b hb α β ⊕ zbB S b hb α β ≃ zag S :=
 (Equiv.sumProdDistrib _ _ _).symm.trans
   (Equiv.prodCongr (zaG (⟨b,hb⟩ : {c:Fin zc // c ∉ S}) hne) (Equiv.refl _))
def zcz (S:Finset (Fin zc)) (b:Fin zc)
   (hb:b ∉ S) (α β:Fin zn) (x:zo b α β):zet S b hb α β :=
 ⟨zax S x.1,x.2⟩
noncomputable def zcQ (S:Finset (Fin zc))
   (b:Fin zc) (α β:Fin zn) (j:zo b α β → zS S):ℝ :=
 zaJ (Matrix.submatrix (zab S zam) Subtype.val Subtype.val) j
noncomputable def zaK (S:Finset (Fin zc))
   (b:Fin zc) (hb:b ∉ S) {α β:Fin zn} (hne:α ≠ β) :=
 zbi (zbL S b hb hne) (zay S)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zdx {p:ℕ} [Fact p.Prime]
   (S:Finset (Fin zc)) (b:Fin zc) (hb:b ∉ S)
   {α β:Fin zn} (hne:α ≠ β) (F:(zo b α β → ZMod p) → ℝ):ℝ :=
 𝔼 x:zbB S b hb α β → ZMod p,
 𝔼 j:zo b α β → zS S,
   zaq (zcl (zaK S b hb hne)) x *
     (F (fun v => x (zcz S b hb α β v,j v)))^2
noncomputable def zdy:ℝ :=
 (32 * (Fintype.card za:ℝ)^2)^((1:ℝ) / 4) * zaN^2
abbrev zdO (α β:Fin zn) :=
 {w:Equiv.Perm (Fin zn) // w.symm α < w.symm β}
noncomputable def znB {h:ℕ} (α β:Fin h) :
   {w:Equiv.Perm (Fin h) // w.symm α < w.symm β} ≃ (zo () α β:Type) where
 toFun w := ⟨fun _ => w.1,w.2⟩
 invFun w := ⟨w.1 (),w.2⟩
 left_inv _ := rfl
 right_inv w := by ext u; cases u; rfl
lemma znC {h:ℕ} {α β:Fin h} (hne:α ≠ β) :
   Fintype.card {w:Equiv.Perm (Fin h) // w.symm α < w.symm β} = Nat.factorial h / 2 := by
 have hh := zhD () hne
 rw [← Fintype.card_congr (znB α β),Fintype.card_unit,pow_one] at hh
 omega
lemma zhW {α β:Fin zn} (hne:α ≠ β) :
   Fintype.card (zdO α β) = zbK :=
 znC hne
def zeu (S:Finset (Fin zc)) (b:Fin zc)
   (a:zbT S):zbT (insert b S) :=
 fun c => a ⟨c.1,fun hc => c.2 (mem_insert_of_mem hc)⟩
def zcA (S:Finset (Fin zc)) (b:Fin zc)
   (u:zbT (insert b S)) (w:Equiv.Perm (Fin zn)):zbT S :=
 fun c => if hc:c.1 = b then w else u ⟨c.1,by simp [hc,c.2]⟩
lemma zhX (S:Finset (Fin zc))
   (b:Fin zc) (hb:b ∉ S)
   (u:zbT (insert b S)) (w:Equiv.Perm (Fin zn)) :
   zcA S b u w ⟨b,hb⟩ = w := by
 simp [zcA]
lemma znD (S:Finset (Fin zc)) (b:Fin zc)
   (u:zbT (insert b S)) (w:Equiv.Perm (Fin zn)) :
   zeu S b (zcA S b u w) = u := by
 funext c
 have hb:c.1 ≠ b := by intro h; exact c.2 (by simp [h])
 simp [zeu,zcA,hb]
lemma znE (S:Finset (Fin zc)) (b:Fin zc)
   (hb:b ∉ S) (a:zbT S) :
   zcA S b (zeu S b a) (a ⟨b,hb⟩) = a := by
 funext c
 by_cases hc:c.1 = b
 · have he:c = ⟨b,hb⟩ := Subtype.ext hc
   subst c
   simp [zcA]
 · simp [zcA,zeu,hc]
noncomputable def znF (S:Finset (Fin zc))
   (b:Fin zc) (hb:b ∉ S) (α β:Fin zn) :
   zet S b hb α β ≃ zbT (insert b S) × zdO α β where
 toFun a := (zeu S b a.1, ⟨a.1 ⟨b,hb⟩,a.2⟩)
 invFun a := ⟨zcA S b a.1 a.2.1,by
   change (zcA S b a.1 a.2.1 ⟨b,hb⟩).symm α <
     (zcA S b a.1 a.2.1 ⟨b,hb⟩).symm β
   rw [zhX]
   exact a.2.2⟩
 left_inv a := Subtype.ext (znE S b hb a.1)
 right_inv a := by
   apply Prod.ext
   · exact znD S b a.1 a.2.1
   · apply Subtype.ext
     exact zhX S b hb a.1 a.2.1
noncomputable def zev (S:Finset (Fin zc))
   (b:Fin zc) (hb:b ∉ S) {α β:Fin zn} (hne:α ≠ β) :
   zS (insert b S) ≃ zdO α β × zS S :=
 Fintype.equivOfCardEq (by
   simp only [zS,Fintype.card_fin,Fintype.card_prod,
     zhW hne,card_insert_of_notMem hb,pow_succ,mul_comm])
noncomputable def zew (S:Finset (Fin zc))
   (b:Fin zc) (hb:b ∉ S) {α β:Fin zn} (hne:α ≠ β) :
   zbB S b hb α β ≃ zag (insert b S) :=
 ((Equiv.prodCongr (znF S b hb α β) (Equiv.refl _)).trans
   (Equiv.prodAssoc _ _ _)).trans
     (Equiv.prodCongr (Equiv.refl _) (zev S b hb hne).symm)
def zhY (b:Fin zc) (α β:Fin zn) (v:zo b α β) :
   zdO α β := ⟨v.1 b,v.2⟩
def zcR:ℕ := (Nat.factorial zn)^zc / 2
noncomputable def zdz:ℝ :=
 (Real.exp zcP - 1)^zcR /
   ((zbK:ℝ)^(zx + 1))^zcR
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zbj:ℝ :=
 max 3 ((zdy * (zbK:ℝ)^zcR /
   zdz)^16)
noncomputable def zaW (p:ℕ) (S:Finset (Fin zc)):ℝ :=
 (p:ℝ)^(-(S.card:ℝ)/16)
lemma zdh (p:ℕ) (S:Finset (Fin zc)) :
   0 ≤ zaW p S := Real.rpow_nonneg (Nat.cast_nonneg _) _
noncomputable def zaP {p:ℕ} [Fact p.Prime]
   (G:(za → ZMod p) → ℝ):ℝ :=
 ∑ S ∈ (univ:Finset (Fin zc)).powerset,
   if S.card ≤ zx + 1 then zaW p S * zM S G else 0
noncomputable def zbC {p:ℕ} [Fact p.Prime]
   (S:Finset (Fin zc)):((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ where
 toFun := zM S
 map_add' F G := by simp [zM,mul_add,expect_add_distrib]
 map_smul' c F := by
   simp only [zM,Pi.smul_apply,smul_eq_mul]
   simp_rw [show ∀ a b d:ℝ,a * b * (c * d) = c * (a * b * d) by intros; ring]
   simp_rw [← mul_expect]
   rfl
noncomputable def zex {p:ℕ} [Fact p.Prime] :
   ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ where
 toFun := zaP
 map_add' F G := by
   unfold zaP
   rw [← sum_add_distrib]
   apply sum_congr rfl
   intro S _
   split_ifs with hs
   · change _ * zbC S (F+G) = _
     rw [map_add,mul_add]
     rfl
   · simp
 map_smul' c F := by
   change zaP (c • F) = c * zaP F
   unfold zaP
   rw [mul_sum]
   apply sum_congr rfl
   intro S _
   split_ifs with hs
   · change _ * zbC S (c • F) = _
     rw [map_smul,smul_eq_mul]
     change zaW p S * (c * zM S F) =
       c * (zaW p S * zM S F)
     ring
   · simp
noncomputable def zey:ℕ := (zay ∅).card
noncomputable def zdj:ℝ := (1/2:ℝ)^(zey+1)
noncomputable def zG:ℝ :=
 max 3 (((2:ℝ)^(zey+1) * zey)^2)
lemma zcn:0 < zdj := pow_pos (by norm_num) _
lemma zoa {E c p:ℝ} (hE:0 ≤ E) (hc:0 < c)
   (hp:0 < p) (h:(E/c)^2 ≤ p):E * p^(-(1:ℝ)/2) ≤ c := by
 have hh := Real.rpow_le_rpow (sq_nonneg (E/c)) h (by norm_num:0 ≤ (1:ℝ)/2)
 have he:((E/c)^2)^((1:ℝ)/2) = E/c := by
   rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hE hc.le)]
   norm_num
 rw [he] at hh
 have hh' := mul_le_mul_of_nonneg_right hh
   (mul_nonneg hc.le (Real.rpow_nonneg hp.le (-(1:ℝ)/2)))
 have hp' : p^((1:ℝ)/2) * p^(-(1:ℝ)/2) = 1 := by
   rw [← Real.rpow_add hp]
   norm_num
 calc
   _ = (E/c) * (c * p^(-(1:ℝ)/2)) := by field_simp
   _ ≤ p^((1:ℝ)/2) * (c * p^(-(1:ℝ)/2)) := hh'
   _ = c := by rw [mul_left_comm,hp',mul_one]
lemma zob (e:ℕ) {m p:ℝ}
   (hp:max 3 (((2:ℝ)^(e+1) * e)^2) ≤ p)
   (hcount : |m-(1/2:ℝ)^e| ≤ (e:ℝ)*p^(-(1:ℝ)/2)) :
   (1/2:ℝ)^(e+1) ≤ m := by
 have hp0:0 < p := lt_of_lt_of_le (by norm_num:(0:ℝ)<3) ((le_max_left _ _).trans hp)
 have hc0:0 < (1/2:ℝ)^(e+1) := pow_pos (by norm_num) _
 have he:(e:ℝ) / (1/2:ℝ)^(e+1) = (2:ℝ)^(e+1)*e := by
   rw [one_div_pow]
   field_simp
 have hc := zoa (Nat.cast_nonneg e) hc0 hp0
   (by rw [he]; exact (le_max_right _ _).trans hp)
 have hc2:(1/2:ℝ)^e = 2*(1/2:ℝ)^(e+1) := by rw [pow_succ]; ring
 have he' := hcount.trans hc
 rw [abs_le,hc2] at he'
 linarith [he'.1]
lemma zib {p:ℕ} [Fact p.Prime]
   (hp:zG ≤ (p:ℝ)) :
   zdj ≤ zM (p := p) ∅ (fun _ => 1) := by
 apply zob zey hp
 have hp3:(3:ℝ) ≤ p := (le_max_left _ _).trans hp
 have hp2:p ≠ 2 := by intro h; subst p; norm_num at hp3
 exact (zmR hp2).trans (mul_le_mul_of_nonneg_left
   (zhw (p := p)) (Nat.cast_nonneg zey))
lemma zfk {p:ℕ} [Fact p.Prime]
   (hp:zG ≤ (p:ℝ)) :
   zdj ≤ zaP (p := p) (fun _ => 1) := by
 refine (zib hp).trans ?_
 have hterm : ∀ S:Finset (Fin zc),0 ≤
     if S.card ≤ zx+1 then zaW p S * zM (p := p) S (fun _ => 1) else 0 := by
   intro S
   split_ifs
   · exact mul_nonneg (zdh p S)
       (zdw S _ (fun _ => by norm_num))
   · exact le_rfl
 have hh := single_le_sum (s := (univ:Finset (Fin zc)).powerset)
   (fun S _ => hterm S) (a := ∅) (mem_powerset.mpr (empty_subset _))
 simpa only [card_empty,Nat.zero_le,ite_true,zaW,Nat.cast_zero,
   neg_zero,zero_div,Real.rpow_zero,one_mul,zaP] using hh
noncomputable def zaj {p:ℕ} [Fact p.Prime] :
   ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
 (zaP (p := p) (fun _ => 1))⁻¹ • zex
noncomputable def zj {V X:Type} [Fintype V]
   (L:((V → X) → ℝ) →ₗ[ℝ] ℝ) (a:V → X → ℝ):ℝ :=
 L (fun z => ∏ v,a v (z v))
noncomputable def zv {V X:Type} [Fintype V]
   (L:((V → X) → ℝ) →ₗ[ℝ] ℝ) (g:X → ℝ):ℝ :=
 zj L (fun _ => g)
noncomputable def zcB {B X:Type} [Fintype B] [DecidableEq B] {h:ℕ}
   (b:B) (α β:Fin h) (a:zu B h → X → ℝ)
   (x:zo b α β → X):ℝ := ∏ v,a v.1 (x v)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zP {V X:Type} [Fintype V]
   (L:((V → X) → ℝ) →ₗ[ℝ] ℝ) (g:X → ℝ):ℝ :=
 (zv L g)^((1:ℝ)/(Fintype.card V:ℝ))
noncomputable def zbM {Ω I:Type} [DecidableEq I]
   (L:(Ω → ℝ) →ₗ[ℝ] ℝ) (left right:Ω → I):Matrix I I ℝ :=
 fun x y => L (fun z => if left z = x ∧ right z = y then 1 else 0)
noncomputable def zy {Ω:Type} [DecidableEq Ω]
   (L:(Ω → ℝ) →ₗ[ℝ] ℝ) (x:Ω):ℝ :=
 L (fun y => if y=x then 1 else 0)
noncomputable def zm {J V:Type} [Fintype J] [DecidableEq J]
   [Fintype V] [DecidableEq V] {X:J → Type} [∀ j,Fintype (X j)]
   [∀ j,DecidableEq (X j)]
   (L : ∀ j,((V → X j) → ℝ) →ₗ[ℝ] ℝ):((V → ∀ j,X j) → ℝ) →ₗ[ℝ] ℝ where
 toFun F := ∑ z : ∀ j,V → X j,(∏ j,zy (L j) (z j)) * F (fun v j => z j v)
 map_add' F G := by simp only [Pi.add_apply,mul_add,sum_add_distrib]
 map_smul' c F := by simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm, ← mul_sum,RingHom.id_apply]
noncomputable def zK {J:Type} [Fintype J] [DecidableEq J]
   (p:J → ℕ) [∀ j,Fact (p j).Prime] :
   ((za → ∀ j,ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ :=
 zm (fun j => zaj (p := p j))
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zil {F:Type} [Field F] (q a:F) (hq:q ≠ 0):F ≃ F where
 toFun x := q^2*x+a
 invFun y := (y-a)/q^2
 left_inv x := by field_simp; ring
 right_inv y := by field_simp; ring
noncomputable def zB {X Y:Type} [Fintype X] [Fintype Y]
   (W:X → Y → ℝ) (f:X → ℝ):ℝ :=
 𝔼 y,(𝔼 x,f x*W x y)^2/(𝔼 x,W x y)
noncomputable def zH {Ω X Y:Type} [Fintype Ω] [DecidableEq Ω]
   (L:(Ω → ℝ) →ₗ[ℝ] ℝ) (e:Ω ≃ X×Y) (x:X) (y:Y):ℝ :=
 Fintype.card Ω * zy L (e.symm (x,y))
noncomputable def zco {V:Type} [DecidableEq V] (v:V) :
   Unit ⊕ {w:V // w≠v} ≃ V where
 toFun := Sum.elim (fun _ => v) Subtype.val
 invFun w := if h:w=v then Sum.inl () else Sum.inr ⟨w,h⟩
 left_inv i := by cases i with
   | inl i => cases i; simp
   | inr i => simp [i.property]
 right_inv w := by by_cases h:w=v <;> simp [h]
noncomputable def zdl {I J:Type} [Fintype I] [Fintype J]
   (E:Finset ((I⊕J)×(I⊕J))):Finset (I×J) :=
 univ.filter fun e => (Sum.inl e.1,Sum.inr e.2)∈E ∨ (Sum.inr e.2,Sum.inl e.1)∈E
noncomputable def zdB {I J:Type} (E:Finset ((I⊕J)×(I⊕J)))
   (i:I) (j:J):Bool := decide ((Sum.inl i,Sum.inr j)∈E)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zgc:zS ∅ :=
 ⟨0,by simp only [card_empty,pow_zero]; decide⟩
instance zAH:Subsingleton (zS ∅) where
 allEq i j := by
   apply Fin.ext
   have hi := i.isLt
   have hj := j.isLt
   simp only [card_empty,pow_zero] at hi hj
   omega
noncomputable def zcC:za ≃ zag ∅ where
 toFun v := (zax ∅ v,zgc)
 invFun u b := u.1 ⟨b,by simp⟩
 left_inv v := rfl
 right_inv u := by
   apply Prod.ext
   · rfl
   · exact Subsingleton.elim _ _
noncomputable def zbN:Finset (za×za) :=
 zbi zcC (zay ∅)
noncomputable def zdm {V:Type} [Fintype V] [DecidableEq V]
   (E:Finset (V×V)) (v:V):ℝ :=
 let m := (zdl (zbi (zco v) E)).card
 (2/(1/2:ℝ)^m+4/((1/2:ℝ)^m)^2)*((32*m:ℝ)^((1:ℝ)/4))^2
noncomputable def zeC {J:Type} [Fintype J] {p:ℕ} [Fact p.Prime]
   (E:Finset ((Unit⊕J)×(Unit⊕J))) (y:J → ZMod p):ℝ :=
 ∏i, ∏j,if (Sum.inr i,Sum.inr j)∈E then zJ (y j-y i) else 1
noncomputable def zaX {p:ℕ} [Fact p.Prime]
   (D:Finset (Finset (Fin zc))):((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
 ∑S∈D,zaW p S • zbC S
lemma zdC {p:ℕ} [Fact p.Prime]
   (D:Finset (Finset (Fin zc))) (F:(za → ZMod p) → ℝ) :
   zaX D F=∑S∈D,zaW p S*zM S F := by
 simp only [zaX,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
 rfl
noncomputable def zcf {p:ℕ} [Fact p.Prime]
   (D:Finset (Finset (Fin zc))):((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
 (zaX (p := p) D (fun _ => 1))⁻¹ • zaX D
noncomputable def zdS:ℝ :=
 (∑v:za,zdm zbN v)+
   ((univ:Finset (Finset (Fin zc))).card:ℝ)*zaN
noncomputable def zge:ℝ := zdS/zdj
noncomputable def zaQ:ℝ :=
 max zG (max 3 (zge^32))
noncomputable def zcD {F:Type} [Field F] [Fintype F] [DecidableEq F]
   (g:F → F → ℝ):ℝ := 𝔼 q:Fˣ,𝔼 x,g x (x+(q:F)^2)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open scoped Classical
noncomputable def zbV (n:ℕ):Finset (Finset (Fin zc)) :=
 univ.filter (fun S => S.card≤n)
noncomputable def zac {p:ℕ} [Fact p.Prime] :
   ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ := zcf (zbV zx)
noncomputable def zcE:Finset (Finset (Fin zc)) :=
 univ.filter (fun S => S.card=zx+1)
lemma zpA {S:Finset (Fin zc)} :
   S∈zcE ↔ S.card=zx+1 := by
 simp only [zcE,mem_filter,mem_univ,true_and]
noncomputable def zcp {p:ℕ} [Fact p.Prime] :
   ((za → ZMod p) → ℝ) →ₗ[ℝ] ℝ :=
 (zaP (p := p) (fun _ => 1))⁻¹ • zaX zcE
noncomputable def zbb (p:ℕ) [Fact p.Prime]:ℝ := zcp (p := p) (fun _ => 1)
noncomputable def zgi:ℝ :=
 ((univ:Finset (Finset (Fin zc))).card:ℝ)*zaN/zdj
lemma zpE {p:ℕ} [Fact p.Prime] (hp:zG≤(p:ℝ)) :
   zbb p≤zgi*(p:ℝ)^(-(81:ℝ)/16) := by
 have hs:zaX (p := p) zcE (fun _ => 1)≤
     (p:ℝ)^(-(81:ℝ)/16)*(((univ:Finset (Finset (Fin zc))).card:ℝ)*zaN) := by
   rw [zdC]
   calc
     _ ≤ ∑_S∈zcE,(p:ℝ)^(-(81:ℝ)/16)*zaN := by
       apply sum_le_sum
       intro S hS
       have hc:S.card=81 := zpA.mp hS
       simp only [zaW,hc,Nat.cast_ofNat]
       exact mul_le_mul_of_nonneg_left (zhJ S (by change S.card≤81; omega))
         (Real.rpow_nonneg (Nat.cast_nonneg _) _)
     _ = (p:ℝ)^(-(81:ℝ)/16)*((zcE.card:ℝ)*zaN) := by
       rw [sum_const,nsmul_eq_mul]; ring
     _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
       (by exact_mod_cast card_le_card (subset_univ zcE)) zdL.le)
       (Real.rpow_nonneg (Nat.cast_nonneg _) _)
 have hm := lt_of_lt_of_le zcn (zfk hp)
 unfold zbb zcp
 simp only [LinearMap.smul_apply,smul_eq_mul]
 calc
   _ ≤ (zaP (p := p) (fun _ => 1))⁻¹*
       ((p:ℝ)^(-(81:ℝ)/16)*(((univ:Finset (Finset (Fin zc))).card:ℝ)*zaN)) :=
     mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hm.le)
   _ ≤ zdj⁻¹*
       ((p:ℝ)^(-(81:ℝ)/16)*(((univ:Finset (Finset (Fin zc))).card:ℝ)*zaN)) :=
     mul_le_mul_of_nonneg_right (inv_anti₀ zcn (zfk hp))
       (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
         (mul_nonneg (Nat.cast_nonneg _) zdL.le))
   _ = _ := by unfold zgi; ring
end SquareDifference
namespace SquareDifference
open Finset
noncomputable def zar {X:Type} [Fintype X]
   (K:Matrix X X ℝ) (f g:X → ℝ):ℝ :=
 𝔼 x,𝔼 y,f x*K x y*g y
noncomputable def zbD {X Y:Type} [Fintype X] [Fintype Y]
   (W:X → Y → ℝ):Matrix X X ℝ :=
 fun x x' => 𝔼 y,W x y*W x' y/(𝔼 z,W z y)
noncomputable def zbw {X:Type} [Fintype X] [DecidableEq X]
   (δ:ℝ):Matrix X X ℝ :=
 fun x y => 1-δ^2+δ^2*(Fintype.card X:ℝ)*(if x=y then 1 else 0)
lemma zdU {J:Type} [Fintype J] [DecidableEq J]
   {X:J → Type} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
   (j:J) (f:(∀ j,X j) → ℝ) :
   (𝔼 x : ∀ j,X j,𝔼 t:X j,f (Function.update x j t))=𝔼 x,f x := by
 let e:((∀ j,X j) × X j) ≃ ((∀ j,X j) × X j) :=
   { toFun := fun a => (Function.update a.1 j a.2,a.1 j)
     invFun := fun a => (Function.update a.1 j a.2,a.1 j)
     left_inv := by rintro ⟨x,t⟩; simp
     right_inv := by rintro ⟨x,t⟩; simp }
 have he := Fintype.expect_equiv e
   (fun a:(∀ j,X j) × X j => f (Function.update a.1 j a.2))
   (fun a:(∀ j,X j) × X j => f a.1) (fun _ => rfl)
 rw [← univ_product_univ,expect_product,expect_product] at he
 simpa only [Fintype.expect_const] using he
noncomputable def zdD {J:Type} [DecidableEq J]
   {X:J → Type} [∀ j,Fintype (X j)]
   (K : ∀ j,Matrix (X j) (X j) ℝ) (j:J)
   (f:(∀ j,X j) → ℝ) (x : ∀ j,X j):ℝ :=
 𝔼 t:X j,K j (x j) t*f (Function.update x j t)
def patch {J:Type} [DecidableEq J] {X:J → Type}
   (s:Finset J) (x y : ∀ j,X j) (j:J):X j := if j∈s then y j else x j
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
noncomputable def zcF {J:Type} [Fintype J] [DecidableEq J]
   {X:J → Type} [∀ j,Fintype (X j)]
   (K : ∀ j,Matrix (X j) (X j) ℝ) (s:Finset J)
   (f:(∀ j,X j) → ℝ) (x : ∀ j,X j):ℝ :=
 𝔼 y : ∀ j,X j,(∏ j ∈ s,K j (x j) (y j))*f (patch s x y)
def zak {J:Type} [DecidableEq J]
   {X:J → Type} [∀ j,Fintype (X j)] (U:Finset J)
   (f:(∀ j,X j) → ℝ):Prop :=
 (∀ j∈U, ∀ x,(𝔼 t:X j,f (Function.update x j t))=0) ∧
 (∀ j∉U, ∀ x t,f (Function.update x j t)=f x)
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
lemma zdU {J:Type} [Fintype J] [DecidableEq J]
   {X:J → Type} [∀ j,Fintype (X j)] [∀ j,Nonempty (X j)]
   (j:J) (f:(∀ j,X j) → ℝ) :
   (𝔼 x : ∀ j,X j,𝔼 t:X j,f (Function.update x j t))=𝔼 x,f x := by
 let e:((∀ j,X j) × X j) ≃ ((∀ j,X j) × X j) :=
   { toFun := fun a => (Function.update a.1 j a.2,a.1 j)
     invFun := fun a => (Function.update a.1 j a.2,a.1 j)
     left_inv := by rintro ⟨x,t⟩; simp
     right_inv := by rintro ⟨x,t⟩; simp }
 have he := Fintype.expect_equiv e
   (fun a:(∀ j,X j) × X j => f (Function.update a.1 j a.2))
   (fun a:(∀ j,X j) × X j => f a.1) (fun _ => rfl)
 rw [← univ_product_univ,expect_product,expect_product] at he
 simpa only [Fintype.expect_const] using he
def patch {J:Type} [DecidableEq J] {X:J → Type}
   (s:Finset J) (x y : ∀ j,X j) (j:J):X j := if j∈s then y j else x j
def zak {J:Type} [DecidableEq J]
   {X:J → Type} [∀ j,Fintype (X j)] (U:Finset J)
   (f:(∀ j,X j) → ℝ):Prop :=
 (∀ j∈U, ∀ x,(𝔼 t:X j,f (Function.update x j t))=0) ∧
 (∀ j∉U, ∀ x t,f (Function.update x j t)=f x)
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
noncomputable def zd (t:ℝ):ℂ := Real.fourierChar t
@[simp] lemma zqO:zd 0 = 1 := by simp [zd]
@[simp] lemma zbW (t:ℝ) : ‖zd t‖ = 1 := Circle.norm_coe _
variable {J:Type} [Fintype J]
variable (p:J → ℕ) [∀ j,NeZero (p j)]
abbrev zb := ∀ j,ZMod (p j)
noncomputable def zq (a z:zb p):ℂ :=
 ∏ j,ZMod.stdAddChar (a j*z j)
noncomputable def zad (a:zb p):ℝ :=
 ∑ j,(a j).val/(p j:ℝ)
noncomputable def zT (a:zb p):Finset J :=
 univ.filter fun j => a j ≠ 0
noncomputable def zk (a:zb p):ℕ :=
 ∏ j∈zT p a,p j
@[simp] lemma zqR (z:zb p):zq p 0 z=1 := by
 simp [zq,AddChar.map_zero_eq_one]
noncomputable def zbx (a:zb p):ℕ := by
 classical
 exact ∑ j∈zT p a,(a j).val * ∏ i∈(zT p a).erase j,p i
noncomputable def zbc (q:ℕ) (x:ZMod q):ℝ :=
 (if x=0 then (q:ℝ) else 0)-1
noncomputable def zz [DecidableEq J] (U:Finset J) (z:zb p):ℝ :=
 ∏j∈U,zbc (p j) (z j)
noncomputable def zaR [DecidableEq J] (c:zb p → ℂ) (z:zb p):ℂ :=
 ∑a,c a*zq p a z
noncomputable def zbG [DecidableEq J] (L:ℕ) (f:ℕ → ℂ)
   (B:Finset J) (z a:zb p):ℂ :=
 (L:ℂ)⁻¹*∑n∈range L,f n*zd (-(n:ℝ)*zad p a)*
   (zz p B (z-fun j => (n:ZMod (p j))):ℂ)
noncomputable def zaO [DecidableEq J] (W:Finset J)
   (z x:zb p):zb p := fun j => if j∈W then z j else x j
noncomputable def zah [DecidableEq J] (L:ℕ) (f:ℕ → ℝ)
   (U:Finset J) (z:zb p):ℝ :=
 (L:ℝ)⁻¹*∑n∈range L,f n*zz p U (z-fun j => (n:ZMod (p j)))
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
end SquareDifference
namespace SquareDifference
open Finset
section Fiber
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J]
 (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
end Fiber
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open Finset
section FrozenAnalysis
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J]
 {X:J → Type} [instFintypeXj : ∀j,Fintype (X j)] [instNonemptyXj : ∀j,Nonempty (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
noncomputable def zs (B:Finset J) (z x : ∀j,X j) : ∀j,X j :=
 fun j => if j∈B then z j else x j
lemma zjg {J:Type}
   [Fintype J]
   [DecidableEq J]
   {X:J → Type}
   [(j:J) → Fintype (X j)]
   [∀ (j:J),Nonempty (X j)]
   [(j:J) → DecidableEq (X j)] (B:Finset J) (z x : ∀j,X j) (j:J) (hj:j∉B) (t:X j) :
   zs B z (Function.update x j t)=Function.update (zs B z x) j t := by
 ext i
 by_cases hi:i=j
 · subst i; simp [zs,hj]
 · simp [zs,hi]
lemma zrD {J:Type}
   [Fintype J]
   [DecidableEq J]
   {X:J → Type}
   [(j:J) → Fintype (X j)]
   [∀ (j:J),Nonempty (X j)]
   [(j:J) → DecidableEq (X j)] (B:Finset J) (z x : ∀j,X j) (j:J) (hj:j∈B) (t:X j) :
   zs B z (Function.update x j t)=zs B z x := by
 ext i
 by_cases hi:i=j
 · subst i; simp [zs,hj]
 · simp [zs,hi]
lemma zak.zrE (U B:Finset J) (f:(∀j,X j) → ℝ) (hf:zak U f)
   (z : ∀j,X j):zak (U\B) (fun x => f (zs B z x)) := by
 constructor
 · intro j hj x
   rw [mem_sdiff] at hj
   simp only [zjg B z x j hj.2]
   exact hf.1 j hj.1 _
 · intro j hj x t
   change f (zs B z (Function.update x j t))=f (zs B z x)
   by_cases hjB:j∈B
   · rw [zrD B z x j hjB t]
   · rw [zjg B z x j hjB t]
     exact hf.2 j (fun h => hj (mem_sdiff.mpr ⟨h,hjB⟩)) _ t
lemma zak.finset_sum {J:Type}
   [Fintype J]
   [DecidableEq J]
   {X:J → Type}
   [(j:J) → Fintype (X j)]
   [∀ (j:J),Nonempty (X j)]
   [(j:J) → DecidableEq (X j)] {I:Type} (s:Finset I) (U:Finset J)
   (f:I → (∀j,X j) → ℝ) (hf : ∀i∈s,zak U (f i)) :
   zak U (fun x => ∑i∈s,f i x) := by
 constructor
 · intro j hj x
   rw [expect_sum_comm]
   exact sum_eq_zero (fun i hi => (hf i hi).1 j hj x)
 · intro j hj x t
   exact sum_congr rfl (fun i hi => (hf i hi).2 j hj x t)
end FrozenAnalysis
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
namespace LiftAnalysis
namespace SquareDifference
open Finset
section ActualLift
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
noncomputable def zcV (Q:ℕ):Finset (Finset J) :=
 univ.filter (fun U => ∏j∈U,p j≤Q)
noncomputable def zjm (L Q:ℕ) (f:ℕ → ℝ) (x:zb p):ℝ :=
 ∑U∈zcV p Q,zah p L f U x
noncomputable def zdp (B:Finset J) (H:ℕ):Finset (Finset J) :=
 univ.filter (fun U => Disjoint U B ∧ ∏j∈U,p j≤H)
end ActualLift
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
section Projections
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J]
 {X:J → Type} [∀j,Fintype (X j)] [instNonemptyXj : ∀j,Nonempty (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
lemma zak.zrQ {J:Type}
   [Fintype J]
   [DecidableEq J]
   {X:J → Type}
   [(j:J) → Fintype (X j)]
   [∀ (j:J),Nonempty (X j)]
   [(j:J) → DecidableEq (X j)] (U B:Finset J) (f:(∀j,X j) → ℝ)
   (hf:zak U f) (hUB:Disjoint U B) (z x : ∀j,X j) :
   f (zs B z x)=f x := by
 induction B using Finset.induction_on with
 | empty => rfl
 | @insert j B hj ih =>
   have hjU:j∉U := fun hjU => disjoint_left.mp hUB hjU (mem_insert_self _ _)
   have hUB' := hUB.mono_right (subset_insert j B)
   have he:zs (insert j B) z x=Function.update (zs B z x) j (z j) := by
     ext i
     by_cases hij:i=j
     · subst i; simp [zs]
     · simp [zs,hij]
   rw [he,hf.2 j hjU]
   exact ih hUB'
lemma zak.project (U B:Finset J) (f:(∀j,X j) → ℝ)
   (hf:zak U f) (x : ∀j,X j) :
   (𝔼 z,f (zs B z x))=if Disjoint U B then f x else 0 := by
 classical
 by_cases hUB:Disjoint U B
 · simp only [hUB,ite_true,hf.zrQ U B f hUB,Fintype.expect_const]
 · rw [if_neg hUB]
   obtain ⟨j,hjU,hjB⟩ := not_disjoint_iff.mp hUB
   rw [←zdU j (fun z => f (zs B z x))]
   have he (z : ∀j,X j) (t:X j):zs B (Function.update z j t) x=
       Function.update (zs B z x) j t := by
     ext i
     by_cases hij:i=j
     · subst i; simp [zs,hjB]
     · simp [zs,hij]
   simp only [he,hf.1 j hjU,Fintype.expect_const]
end Projections
section GroupProjection
variable {J:Type} [Fintype J] [DecidableEq J]
 {X:J → Type} [∀j,Fintype (X j)] [∀j,AddCommGroup (X j)] [instDecidableEqXj : ∀j,DecidableEq (X j)]
noncomputable def zdY (B:Finset J) (f:(∀j,X j) → ℝ) (x : ∀j,X j):ℝ :=
 𝔼 z,f (zs B z x)
def zdZ (B:Finset J) (z : ∀j,X j) : ∀j,X j := fun j => if j∈B then z j else 0
end GroupProjection
end SquareDifference
namespace SquareDifference
open Finset
section FrozenFamily
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J]
 (p:J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]
noncomputable def zcW (B:Finset J) (z : ∀j,ZMod (p j))
   (s:Finset (Finset J)) (f:Finset J → (∀j,ZMod (p j)) → ℝ) (x : ∀j,ZMod (p j)):ℝ :=
 ∑U∈s,f U (zs B z x)
end FrozenFamily
end SquareDifference
namespace SquareDifference
open Finset
noncomputable abbrev zU {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) := LiftAnalysis.SquareDifference.zcV p
noncomputable abbrev zQ {J:Type} [DecidableEq J] (p:J → ℕ) := LiftAnalysis.SquareDifference.zah p
noncomputable abbrev zN {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) := LiftAnalysis.SquareDifference.zjm p
noncomputable abbrev zbO {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) := LiftAnalysis.SquareDifference.zdp p
section LiftProjection
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J] (p:J → ℕ)
 [∀j,Fact (p j).Prime]
end LiftProjection
end SquareDifference
namespace SquareDifference
open Finset
section LowFiber
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,NeZero (p j)]
end LowFiber
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
namespace SquareDifference
open Finset
instance zAI:Nontrivial za := by
 refine ⟨⟨zf 0,zf 1,?_⟩⟩
 intro h
 apply zfR
 have he := congrFun h (⟨0,by decide⟩ : Fin zc)
 simpa only [zf,pow_zero,pow_one] using he.symm
section ActualTails
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
end ActualTails
end SquareDifference
namespace SquareDifference
open Finset
section ActualTransfer
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
end ActualTransfer
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zgz {R:Type} [CommRing R] [Fintype R] [DecidableEq R]
   (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a b:R) (ha:IsUnit (2*a)) :
   ‖∑ m:R,ψ (a*m^2+b*m)‖^2 = Fintype.card R := by
 have hz (h:R):2*a*h=0 ↔ h=0 := by
   rcases ha with ⟨u,hu⟩
   rw [← hu]
   constructor
   · intro he
     have := congrArg (fun x:R => ↑u⁻¹*x) he
     simpa only [← mul_assoc,Units.inv_mul,one_mul,mul_zero] using this
   · rintro rfl; exact mul_zero _
 have he:(∑ m:R,ψ (a*m^2+b*m))*conj (∑ n:R,ψ (a*n^2+b*n)) = Fintype.card R := by
   calc
     _ = ∑ n:R, ∑ m:R,ψ ((a*m^2+b*m)-(a*n^2+b*n)) := by
       simp only [map_sum,sum_mul,mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
     _ = ∑ n:R, ∑ h:R,ψ ((a*(h+n)^2+b*(h+n))-(a*n^2+b*n)) := by
       apply sum_congr rfl
       intro n _
       exact Fintype.sum_equiv (Equiv.subRight n) _ _ (by intro m; simp)
     _ = ∑ h:R,ψ (a*h^2+b*h)*(∑ n:R,ψ ((2*a*h)*n)) := by
       rw [sum_comm]
       apply sum_congr rfl
       intro h _
       rw [mul_sum]
       apply sum_congr rfl
       intro n _
       rw [← AddChar.map_add_eq_mul]
       congr 1
       ring
     _ = _ := by
       simp_rw [mul_comm (2*a*_) _,AddChar.sum_mulShift _ hψ,hz]
       simp
 rw [Complex.mul_conj'] at he
 exact_mod_cast he
lemma zgA {R:Type} [CommRing R] [Fintype R] [DecidableEq R]
   (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a b:R) (ha:IsUnit (2*a)) :
   ‖𝔼 m:R,ψ (a*m^2+b*m)‖= (Fintype.card R:ℝ)^(-(1:ℝ)/2) := by
 have hc:(0:ℝ)<Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
 have he := congrArg Real.sqrt (zgz ψ hψ a b ha)
 rw [Real.sqrt_sq (norm_nonneg _)] at he
 rw [expect_eq_sum_div_card,norm_div,card_univ,Complex.norm_natCast,he,
   Real.sqrt_eq_rpow,div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc]
 congr 1
 norm_num
lemma zgB {R I:Type} [CommRing R] [Fintype R] [DecidableEq R] [Fintype I]
   (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit (2*a))
   (b:I → R) (c:I → ℂ) :
   ‖𝔼 m:R,(∑ i,c i*ψ (b i*m))*ψ (a*m^2)‖ ≤
     (∑ i, ‖c i‖)*(Fintype.card R:ℝ)^(-(1:ℝ)/2) := by
 have he:(𝔼 m:R,(∑ i,c i*ψ (b i*m))*ψ (a*m^2))=
     ∑ i,c i*(𝔼 m:R,ψ (a*m^2+b i*m)) := by
   simp only [sum_mul,expect_sum_comm,AddChar.map_add_eq_mul]
   simp only [mul_assoc, ← mul_expect]
   apply sum_congr rfl
   intro i _
   apply congrArg (fun z => c i*z)
   apply expect_congr rfl
   intro m _
   exact mul_comm _ _
 rw [he]
 calc
   _ ≤ ∑ i, ‖c i*(𝔼 m:R,ψ (a*m^2+b i*m))‖ := norm_sum_le _ _
   _ = _ := by simp only [norm_mul,zgA ψ hψ a _ ha, ← sum_mul]
noncomputable def zV (p:ℕ) (x:ZMod p):ℝ :=
 ((p:ℝ)*(if x=0 then 1 else 0)-1)/(p-1)
noncomputable def zbd (p k:ℕ):ZMod p →+ ZMod (p*k) :=
 ZMod.lift p ⟨{ toFun := fun z:ℤ => (k:ZMod (p*k))*(z:ZMod (p*k))
                map_zero' := by simp
                map_add' := by intros; simp only [Int.cast_add,mul_add] },by
   change (k:ZMod (p*k))*((p:ℤ):ZMod (p*k))=0
   rw [Int.cast_natCast]
   rw [← Nat.cast_mul,mul_comm k p,ZMod.natCast_self]⟩
def zae {R:Type} [CommRing R] [Fintype R]
   (ψ:AddChar R ℂ) (w:R → ℂ) (C:ℝ):Prop :=
 ∃ c:R → ℂ,(∀x,w x=∑a,c a*ψ (a*x)) ∧ (∑a, ‖c a‖)≤C
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zae.zeJ {R:Type} [CommRing R] [Fintype R] [DecidableEq R]
   {ψ:AddChar R ℂ} {w:R → ℂ} {C:ℝ} (hw:zae ψ w C)
   (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit (2*a)) :
   ‖𝔼 x,w x*ψ (a*x^2)‖≤C*(Fintype.card R:ℝ)^(-(1:ℝ)/2) := by
 rcases hw with ⟨c,hc,hC⟩
 simp_rw [hc]
 exact (zgB ψ hψ a ha id c).trans
   (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
noncomputable def zbl {R:Type} [CommRing R] [Fintype R]
   [DecidableEq R] (ψ:AddChar R ℂ):ℂ := 𝔼 x:Rˣ,ψ ((x:R)^2)
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
section RootSieve
variable {I:Type} [DecidableEq I]
   (p m:I → ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
   (hm : ∀i,p i∣m i) (R:Finset I) (c : ∀i,ZMod (p i))
   (ψ : ∀i,AddChar (ZMod (m i)) ℂ)
end RootSieve
section RootSieveComplete
variable {I:Type} [DecidableEq I]
   (p m:I → ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
   (hm : ∀i,p i∣m i) (R:Finset I) (c : ∀i,ZMod (p i))
   (ψ : ∀i,AddChar (ZMod (m i)) ℂ)
end RootSieveComplete
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
noncomputable def zi (q p:ℕ):ℕ := p^(max 1 (q.factorization p))
lemma zea {q p:ℕ} (hp:p.Prime):0<zi q p := pow_pos hp.pos _
instance zAJ (q p:ℕ) [Fact p.Prime]:NeZero (zi q p) :=
 ⟨(zea (Fact.out:p.Prime)).ne'⟩
noncomputable def zd (t:ℝ):ℂ := Real.fourierChar t
section CRTRootSieve
variable {I:Type} [Fintype I] [DecidableEq I]
   (p m:I → ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
   (hm : ∀i,p i∣m i) (R:Finset I) (c : ∀i,ZMod (p i))
end CRTRootSieve
section PrimaryCoefficient
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
 (q:ℕ) [NeZero q]
 (hq:q∣∏i,zi q (p i))
end PrimaryCoefficient
section KernelCoefficient
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀ i,Fact (p i).Prime] (hinj:Function.Injective p)
 (b:ℚ) (hb:b.den ∣ ∏ i,zi b.den (p i))
 (R:Finset I) (c : ∀ i,ZMod (p i))
noncomputable def zat:ℕ := ∏ i ∈ R,if p i = 2 then 8 else p i
end KernelCoefficient
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
lemma zae.mono {R:Type} [CommRing R] [Fintype R]
   {ψ:AddChar R ℂ} {w:R → ℂ} {C D:ℝ}
   (h:zae ψ w C) (hCD:C≤D):zae ψ w D := by
 rcases h with ⟨a,ha,hb⟩
 exact ⟨a,ha,hb.trans hCD⟩
section ActualWeight
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime]
 (R:Finset I) (c : ∀i,ZMod (p i))
variable (q:ℕ) [NeZero q] (hpq : ∀i,p i∣q)
end ActualWeight
section CompleteWeight
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c : ∀i,ZMod (p i))
variable (hinj:Function.Injective p) (b:ℚ)
 (hb:b.den∣∏i,zi b.den (p i))
end CompleteWeight
noncomputable def ze (p:ℕ):ℕ := if p=2 then 8 else p
lemma zeP {p:ℕ} (hp:p.Prime):0<ze p := by
 unfold ze
 split_ifs
 · norm_num
 · exact hp.pos
instance {p:ℕ} [Fact p.Prime]:NeZero (ze p) :=
 ⟨(zeP (Fact.out:p.Prime)).ne'⟩
lemma zec {I:Type} (p:I → ℕ)
   (hp : ∀i,(p i).Prime) (hinj:Function.Injective p) :
   Pairwise (fun i j => (ze (p i)).Coprime (ze (p j))) := by
 intro i j hij
 have hc:(p i).Coprime (p j) := (Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij)
 unfold ze
 split_ifs with hi hj hj
 · exact False.elim (hij (hinj (hi.trans hj.symm)))
 · simpa only [hi,show 2^3=8 by norm_num] using hc.pow_left 3
 · simpa only [hj,show 2^3=8 by norm_num] using hc.pow_right 3
 · exact hc
noncomputable def zbm (p:ℕ) (c:ZMod p):ZMod (ze p) :=
 if p=2 then 1 else (c.val:ZMod (ze p))^2
section CompleteCRT
variable {I:Type} [Fintype I] [DecidableEq I]
   (p m:I → ℕ) [∀i,Fact (p i).Prime] [∀i,NeZero (m i)]
   (hm : ∀i,p i∣m i) (R:Finset I) (c : ∀i,ZMod (p i))
end CompleteCRT
@[simp] lemma zbW (t:ℝ) : ‖zd t‖ = 1 := Circle.norm_coe _
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
open scoped Classical
section ActualKernelCoefficient
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c : ∀i,ZMod (p i))
end ActualKernelCoefficient
section ActualKernelTerms
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (R:Finset I) (c : ∀i,ZMod (p i))
end ActualKernelTerms
end SquareDifference
namespace SquareDifference
open Finset
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
namespace SquareDifference
open Finset
end SquareDifference
namespace SquareDifference
open Finset
section GridModel
variable {I:Type} [Fintype I] [instDecidableEqI:DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
include hinj
variable (R:Finset I) (c : ∀i,ZMod (p i))
omit hinj in
instance zAK:NeZero (∏i,ze (p i)) :=
 ⟨(prod_pos (fun i _ => zeP (Fact.out:(p i).Prime))).ne'⟩
end GridModel
end SquareDifference
namespace SquareDifference
open Finset
section SmallCoordinates
variable {I:Type} [instFintypeI:Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
variable (R:Finset I) (c : ∀i,ZMod (p i))
end SmallCoordinates
end SquareDifference
open Filter
open scoped Topology
namespace SquareDifference
end SquareDifference
namespace SquareDifference
open Finset
section UniformFinal
variable {I:Type} [instFintypeI:Fintype I] [instDecidableEqI:DecidableEq I]
 (p:I → ℕ) [instFactNatPrimepi : ∀i,Fact (p i).Prime]
 (R:Finset I) (c : ∀i,ZMod (p i))
noncomputable def zaE:ℝ := 2^64+3*(4+8*Real.pi)+156+16
end UniformFinal
end SquareDifference
open Finset Complex
open scoped BigOperators ComplexConjugate
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace SquareDifference
section CyclicFourier
variable {q:ℕ} [NeZero q]
end CyclicFourier
end SquareDifference
namespace SquareDifference
open Finset
section SequenceKernel
variable {q:ℕ} [instNeZeroq:NeZero q]
end SequenceKernel
end SquareDifference
namespace SquareDifference
open Finset
section OrderedModel
variable {q:ℕ} [NeZero q]
end OrderedModel
end SquareDifference
namespace SquareDifference
open Finset
section KernelTransforms
variable {q:ℕ} [NeZero q]
end KernelTransforms
end SquareDifference
namespace SquareDifference
open Finset
section ActualBilinear
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime]
 (R:Finset I) (c : ∀i,ZMod (p i))
end ActualBilinear
end SquareDifference
namespace SquareDifference
open Finset
section DualCoordinates
variable {q:ℕ} [NeZero q]
end DualCoordinates
section ProductDual
variable {I:Type} [Fintype I] [DecidableEq I]
 (m:I → ℕ) [∀i,NeZero (m i)] (hcop:Pairwise fun i j => (m i).Coprime (m j))
local instance zAL:NeZero (∏i,m i) :=
 ⟨prod_ne_zero_iff.mpr (fun _ _ => NeZero.ne _)⟩
end ProductDual
end SquareDifference
namespace SquareDifference
open Finset
section SmallDual
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
local instance zAM (i:I):NeZero (ze (p i)) :=
 ⟨(zeP (Fact.out:(p i).Prime)).ne'⟩
end SmallDual
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
open Finset
section PairFourier
variable {J:Type} [Fintype J] [DecidableEq J]
 (p:J → ℕ) [∀j,NeZero (p j)]
noncomputable def zt (F:zb p → ℂ) (a:zb p):ℂ :=
 𝔼 x,F x*conj (zq p a x)
noncomputable def zaH (a:zb p):ℂ :=
 𝔼 u : ∀j,(ZMod (p j))ˣ,zq p a (fun j => (u j:ZMod (p j))^2)
noncomputable def zeg (F G:zb p → ℂ):ℂ :=
 𝔼 u : ∀j,(ZMod (p j))ˣ,𝔼 x,F x*G (x+(fun j => (u j:ZMod (p j))^2))
end PairFourier
end SquareDifference
namespace SquareDifference
lemma zgz {R:Type} [CommRing R] [Fintype R] [DecidableEq R]
   (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a b:R) (ha:IsUnit (2*a)) :
   ‖∑ m:R,ψ (a*m^2+b*m)‖^2 = Fintype.card R := by
 have hz (h:R):2*a*h=0 ↔ h=0 := by
   rcases ha with ⟨u,hu⟩
   rw [← hu]
   constructor
   · intro he
     have := congrArg (fun x:R => ↑u⁻¹*x) he
     simpa only [← mul_assoc,Units.inv_mul,one_mul,mul_zero] using this
   · rintro rfl; exact mul_zero _
 have he:(∑ m:R,ψ (a*m^2+b*m))*conj (∑ n:R,ψ (a*n^2+b*n)) = Fintype.card R := by
   calc
     _ = ∑ n:R, ∑ m:R,ψ ((a*m^2+b*m)-(a*n^2+b*n)) := by
       simp only [map_sum,sum_mul,mul_sum,sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj]
     _ = ∑ n:R, ∑ h:R,ψ ((a*(h+n)^2+b*(h+n))-(a*n^2+b*n)) := by
       apply sum_congr rfl
       intro n _
       exact Fintype.sum_equiv (Equiv.subRight n) _ _ (by intro m; simp)
     _ = ∑ h:R,ψ (a*h^2+b*h)*(∑ n:R,ψ ((2*a*h)*n)) := by
       rw [sum_comm]
       apply sum_congr rfl
       intro h _
       rw [mul_sum]
       apply sum_congr rfl
       intro n _
       rw [← AddChar.map_add_eq_mul]
       congr 1
       ring
     _ = _ := by
       simp_rw [mul_comm (2*a*_) _,AddChar.sum_mulShift _ hψ,hz]
       simp
 rw [Complex.mul_conj'] at he
 exact_mod_cast he
lemma zgA {R:Type} [CommRing R] [Fintype R] [DecidableEq R]
   (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a b:R) (ha:IsUnit (2*a)) :
   ‖𝔼 m:R,ψ (a*m^2+b*m)‖= (Fintype.card R:ℝ)^(-(1:ℝ)/2) := by
 have hc:(0:ℝ)<Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
 have he := congrArg Real.sqrt (zgz ψ hψ a b ha)
 rw [Real.sqrt_sq (norm_nonneg _)] at he
 rw [expect_eq_sum_div_card,norm_div,card_univ,Complex.norm_natCast,he,
   Real.sqrt_eq_rpow,div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hc]
 congr 1
 norm_num
lemma zgB {R I:Type} [CommRing R] [Fintype R] [DecidableEq R] [Fintype I]
   (ψ:AddChar R ℂ) (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit (2*a))
   (b:I → R) (c:I → ℂ) :
   ‖𝔼 m:R,(∑ i,c i*ψ (b i*m))*ψ (a*m^2)‖ ≤
     (∑ i, ‖c i‖)*(Fintype.card R:ℝ)^(-(1:ℝ)/2) := by
 have he:(𝔼 m:R,(∑ i,c i*ψ (b i*m))*ψ (a*m^2))=
     ∑ i,c i*(𝔼 m:R,ψ (a*m^2+b i*m)) := by
   simp only [sum_mul,expect_sum_comm,AddChar.map_add_eq_mul]
   simp only [mul_assoc, ← mul_expect]
   apply sum_congr rfl
   intro i _
   apply congrArg (fun z => c i*z)
   apply expect_congr rfl
   intro m _
   exact mul_comm _ _
 rw [he]
 calc
   _ ≤ ∑ i, ‖c i*(𝔼 m:R,ψ (a*m^2+b i*m))‖ := norm_sum_le _ _
   _ = _ := by simp only [norm_mul,zgA ψ hψ a _ ha, ← sum_mul]
noncomputable def zV (p:ℕ) (x:ZMod p):ℝ :=
 ((p:ℝ)*(if x=0 then 1 else 0)-1)/(p-1)
noncomputable def zbd (p k:ℕ):ZMod p →+ ZMod (p*k) :=
 ZMod.lift p ⟨{ toFun := fun z:ℤ => (k:ZMod (p*k))*(z:ZMod (p*k))
                map_zero' := by simp
                map_add' := by intros; simp only [Int.cast_add,mul_add] },by
   change (k:ZMod (p*k))*((p:ℤ):ZMod (p*k))=0
   rw [Int.cast_natCast]
   rw [← Nat.cast_mul,mul_comm k p,ZMod.natCast_self]⟩
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
def zae {R:Type} [CommRing R] [Fintype R]
   (ψ:AddChar R ℂ) (w:R → ℂ) (C:ℝ):Prop :=
 ∃ c:R → ℂ,(∀x,w x=∑a,c a*ψ (a*x)) ∧ (∑a, ‖c a‖)≤C
lemma zae.zeJ {R:Type} [CommRing R] [Fintype R] [DecidableEq R]
   {ψ:AddChar R ℂ} {w:R → ℂ} {C:ℝ} (hw:zae ψ w C)
   (hψ:ψ.IsPrimitive) (a:R) (ha:IsUnit (2*a)) :
   ‖𝔼 x,w x*ψ (a*x^2)‖≤C*(Fintype.card R:ℝ)^(-(1:ℝ)/2) := by
 rcases hw with ⟨c,hc,hC⟩
 simp_rw [hc]
 exact (zgB ψ hψ a ha id c).trans
   (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
end SquareDifference
end LiftAnalysis
end
end OAI
namespace OAI
section
open Finset
open scoped ComplexConjugate BigOperators
open Filter
open scoped Topology
open Finset Complex
open scoped BigOperators ComplexConjugate
namespace LiftAnalysis
open Finset
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace SquareDifference
noncomputable def zbl {R:Type} [CommRing R] [Fintype R]
   [DecidableEq R] (ψ:AddChar R ℂ):ℂ := 𝔼 x:Rˣ,ψ ((x:R)^2)
end SquareDifference
namespace SquareDifference
open scoped ComplexConjugate
section PairTail
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ)
 [∀j,Fact (p j).Prime]
end PairTail
end SquareDifference
namespace SquareDifference
open Finset
section RootModel
variable {I:Type} [instFintypeI:Fintype I] [instDecidableEqI:DecidableEq I]
 (m:I → ℕ) [∀i,NeZero (m i)] (R:Finset I)
abbrev zr:{i:I // i∉R} → ℕ := fun i => m i.val
noncomputable def zbn (a s:zb m):ℂ :=
 ∏i∈R,ZMod.stdAddChar (a i*s i)
def zau (a:zb m):zb (zr m R) := fun i => a i.val
noncomputable def zaf {Ω:Type} [Fintype Ω]
   (L:ℕ) (F:Ω → ℂ) (n:Ω → ℕ) (a:zb m):ℂ :=
 (L:ℂ)⁻¹*∑z,F z*conj (zq m a (fun i => (n z:ZMod (m i))))
end RootModel
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open Finset
open scoped ComplexConjugate
section ModelPair
variable {I:Type} [Fintype I] [DecidableEq I]
 (m:I → ℕ) [∀i,NeZero (m i)]
 (hcop:Pairwise fun i j => (m i).Coprime (m j))
local instance zAN:NeZero (∏i,m i) :=
 ⟨(prod_pos (fun i _ => Nat.pos_of_ne_zero (NeZero.ne (m i)))).ne'⟩
end ModelPair
end SquareDifference
namespace SquareDifference
open Finset
section RootCombination
variable {I:Type} [Fintype I] [DecidableEq I]
 (m:I → ℕ) [instNeZeromi : ∀i,NeZero (m i)] (R:Finset I)
end RootCombination
section ActualRootCombination
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
end ActualRootCombination
end SquareDifference
namespace SquareDifference
open Finset
section BilinearGrid
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
include hinj
end BilinearGrid
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
namespace PairBridge
open LiftAnalysis.SquareDifference
section Fourier
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ)
 [instNeZeropj : ∀j,NeZero (p j)]
noncomputable def zaZ (L:ℕ) (f:ℕ → ℝ) (a:zb p):ℂ :=
 (L:ℂ)⁻¹*∑n∈range L,(f n:ℂ)*conj (zq p a (fun j => (n:ZMod (p j))))
noncomputable def zdJ (B:Finset J) (z:zb p) (f:ℕ → ℝ) (n:ℕ):ℝ :=
 (∏j∈B,p j:ℝ)*(if ∀j∈B,(n:ZMod (p j))=z j then f n else 0)
end Fourier
end PairBridge
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
def zaT (A:Finset ℕ):Prop :=
 ∀ a ∈ A, ∀ b ∈ A, ∀ m:ℕ,1 ≤ m → b ≠ a + m^2
noncomputable def zaC (A:Finset ℕ) (n:ℕ):ℝ := if n∈A then 1 else 0
noncomputable def zeh (A:Finset ℕ) (c D L:ℕ):Finset ℕ :=
 (range L).filter (fun t => c+D^2*t∈A)
section Functional
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
noncomputable def zcK (N Q:ℕ) (A:Finset ℕ):ℝ :=
 zv (zK p) (zN p N Q (zaC A))
end Functional
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section ResidueCombine
variable {J:Type} [instDecidableEqJ:DecidableEq J] (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
 (hp:Pairwise fun i j => (p i).Coprime (p j))
 (M:ℕ) [instNeZeroM:NeZero M] (hM : ∀j,M.Coprime (p j))
include hp hM
end ResidueCombine
noncomputable def zF (M:ℕ) (A:Finset ℕ) (s:ZMod M) (n:ℕ):ℝ :=
 (M:ℝ)*(if (n:ZMod M)=s then zaC A n else 0)
section ActualResidueTransfer
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
 (hp:Pairwise fun i j => (p i).Coprime (p j))
 (M:ℕ) [NeZero M] (hM : ∀j,M.Coprime (p j))
include hp hM
end ActualResidueTransfer
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zdt (L Q:ℕ):Prop :=
 0<L ∧ 0<Q ∧ 2*(Q:ℝ)≤L ∧ (Q:ℝ)^5≤L
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
noncomputable def zei (a L:ℕ) (f:ℕ → ℝ) (n:ℕ):ℝ :=
 if n∈Ico a (a+L) then f n else 0
section Interval
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J] (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
noncomputable def zaa (a L:ℕ) (f:ℕ → ℝ) (U:Finset J) (x:zb p):ℝ :=
 (L:ℝ)⁻¹*∑t∈range L,f (a+t)*zz p U (x-fun j => ((a+t:ℕ):ZMod (p j)))
noncomputable def zal (a L Q:ℕ) (f:ℕ → ℝ) (x:zb p):ℝ :=
 ∑U∈zU p Q,zaa p a L f U x
end Interval
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace LiftAnalysis
namespace SquareDifference
open Finset
section SupportCounting
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ)
 [∀j,Fact (p j).Prime] (hinj:Function.Injective p)
include hinj
end SupportCounting
end SquareDifference
end LiftAnalysis
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Counting
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
end Counting
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference.PairBridge
open LiftAnalysis.SquareDifference
section Outside
variable {J:Type} [instFintypeJ:Fintype J] [DecidableEq J] (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)] (B:Finset J)
def zbI (a:zb (zr p B)):zb p :=
 fun j => if hj:j∈B then 0 else a ⟨j,hj⟩
noncomputable def zaI (z:zb p) (x:zb (zr p B)):zb p :=
 fun j => if hj:j∈B then z j else x ⟨j,hj⟩
end Outside
end SquareDifference.PairBridge
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open Finset
section TensorExpansion
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 {X:J → Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
 (L E : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
noncomputable def zci (B:Finset J):((V → ∀j,X j) → ℝ) →ₗ[ℝ] ℝ :=
 zm (fun j => if j∈B then E j else L j)
end TensorExpansion
end SquareDifference
namespace SquareDifference
open Finset
section TensorFreeze
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 {X:J → Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
 (M L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
noncomputable def zhe (B:Finset J):((V → ∀j,X j) → ℝ) →ₗ[ℝ] ℝ where
 toFun F := zm M (fun z => zm L (fun x => F (fun v j => if j∈B then z v j else x v j)))
 map_add' F G := by
   simp only [Pi.add_apply]
   simp only [←Pi.add_def,map_add]
 map_smul' c F := by
   simp only [Pi.smul_apply,←Pi.smul_def,map_smul,RingHom.id_apply]
end TensorFreeze
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section TensorPair
variable {J V:Type} [Fintype J] [instDecidableEqJ:DecidableEq J] [Fintype V] [DecidableEq V]
 {X Ω:J → Type} [instFintypeXj : ∀j,Fintype (X j)] [∀j,DecidableEq (X j)] [∀j,Fintype (Ω j)]
 (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ) (u v:V)
 (a b : ∀j,Ω j → X j)
noncomputable def zkH:(((∀j,X j) × (∀j,X j)) → ℝ) →ₗ[ℝ] ℝ where
 toFun F := zm L (fun z => F (z u,z v))
 map_add' F G := by simp only [Pi.add_apply,←Pi.add_def,map_add]
 map_smul' c F := by simp only [Pi.smul_apply,←Pi.smul_def,map_smul,RingHom.id_apply]
noncomputable def zkI:(((∀j,X j) × (∀j,X j)) → ℝ) →ₗ[ℝ] ℝ where
 toFun F := 𝔼 w : ∀j,Ω j,F (fun j => a j (w j),fun j => b j (w j))
 map_add' F G := by simp only [Pi.add_apply,expect_add_distrib]
 map_smul' c F := by simp only [Pi.smul_apply,smul_eq_mul,mul_expect,RingHom.id_apply]
end TensorPair
section PiProduct
variable {J:Type} [Fintype J] [DecidableEq J] {X Y:J → Type}
 [∀j,Fintype (X j)] [∀j,Fintype (Y j)]
def zxF:(∀j,X j × Y j) ≃ (∀j,X j) × (∀j,Y j) where
 toFun z := (fun j => (z j).1,fun j => (z j).2)
 invFun z j := (z.1 j,z.2 j)
 left_inv _ := rfl
 right_inv _ := rfl
end PiProduct
section FrozenPair
variable [Fintype za] [DecidableEq za]
open LiftAnalysis.SquareDifference PairBridge
variable {J:Type} [Fintype J] [DecidableEq J]
 (p:J → ℕ) [∀j,Fact (p j).Prime] (hp : ∀j,zG ≤ (p j:ℝ))
end FrozenPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section Localized
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 {X:J → Type} [∀j,Fintype (X j)] [∀j,DecidableEq (X j)]
 (L : ∀j,((V → X j) → ℝ) →ₗ[ℝ] ℝ)
 (hL : ∀j F,(∀z,0≤F z) → 0≤L j F) (hm : ∀j,L j (fun _ => 1)=1)
end Localized
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
def zao {V:Type} (u v:V) := {w:V // w≠u ∧ w≠v}
instance {V:Type} [Fintype V] [DecidableEq V] (u v:V):Fintype (zao u v) := inferInstanceAs (Fintype {w:V // w≠u ∧ w≠v})
instance {V:Type} [DecidableEq V] (u v:V):DecidableEq (zao u v) := inferInstanceAs (DecidableEq {w:V // w≠u ∧ w≠v})
section PieceBound
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 (p:J → ℕ) [∀j,Fact (p j).Prime]
end PieceBound
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Truncate
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]
noncomputable def zcY (Q T:ℕ) (keep:Finset za) (v:za):Finset (Finset J) :=
 if v∈keep then zU p Q else (zU p Q).filter (fun U => ∏j∈U,p j≤T)
noncomputable def zcZ (a:za → ℕ) (L Q T:ℕ) (keep:Finset za)
   (f:za → ℕ → ℝ) (v:za) (x:zb p):ℝ :=
 ∑U∈zcY p Q T keep v,zaa p (a v) L (f v) U x
end Truncate
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section KernelPair
variable {I:Type} [Fintype I] [DecidableEq I]
 (p:I → ℕ) [∀i,Fact (p i).Prime] (hinj:Function.Injective p)
 (R:Finset I) (c : ∀i,ZMod (p i))
end KernelPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Reindex
variable {J K:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] [instFintypeK:Fintype K] [instDecidableEqK:DecidableEq K]
 (p:J → ℕ) (m:K → ℕ) [instNeZeropj : ∀j,NeZero (p j)] [∀k,NeZero (m k)]
 (e:K ≃ J) (hm:m=fun k => p (e k))
noncomputable def zbs:zb p ≃ zb m := by
 subst m
 exact (Equiv.piCongrLeft (fun j => ZMod (p j)) e).symm
end Reindex
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Indexed
variable {S J:Type} [instFintypeS:Fintype S] [instDecidableEqS:DecidableEq S] [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ)
abbrev zI:S ⊕ J → ℕ := Sum.elim ps p
noncomputable def zbt (B:Finset J):Finset (S ⊕ J) := univ.disjSum B
@[simp] lemma zfH {S:Type}
   {J:Type}
   [Fintype S]
   [DecidableEq S]
   [Fintype J]
   [DecidableEq J] (B:Finset J) (s:S):Sum.inl s∈zbt (S:=S) B := by simp [zbt]
@[simp] lemma zhh {S:Type}
   {J:Type}
   [Fintype S]
   [DecidableEq S]
   [Fintype J]
   [DecidableEq J] (B:Finset J) (j:J):Sum.inr j∈zbt (S:=S) B ↔ j∈B := by simp [zbt]
noncomputable def outsideSumEquiv (B:Finset J) :
   {i:S ⊕ J // i∉zbt (S:=S) B} ≃ {j:J // j∉B} where
 toFun i := match i with
   | ⟨Sum.inl s,hi⟩ => False.elim (hi (zfH B s))
   | ⟨Sum.inr j,hi⟩ => ⟨j,fun hj => hi ((zhh B j).mpr hj)⟩
 invFun j := ⟨Sum.inr j.val,by simpa using j.property⟩
 left_inv i := by
   rcases i with ⟨s|j,hi⟩
   · exact False.elim (hi (zfH B s))
   · rfl
 right_inv _ := rfl
instance zAO [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime] :
   ∀i,Fact (zI ps p i).Prime := fun i => by cases i <;> dsimp [zI] <;> infer_instance
end Indexed
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Extended
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime]
end Extended
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Selected
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
noncomputable def zbf (M a L:ℕ) (A:Finset ℕ) (s:ZMod M)
   (B:Finset J) (z:zb p) (n:ℕ):ℝ :=
 if n∈A ∧ n∈Ico a (a+L) ∧ (n:ZMod M)=s ∧ ∀j∈B,(n:ZMod (p j))=z j then 1 else 0
end Selected
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section Coefficient
variable {J:Type} [Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ) [instNeZeropj : ∀j,NeZero (p j)]
end Coefficient
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
noncomputable def zda (p:ℕ) (x:ZMod (ze p)):Prop :=
 if p=2 then x=1 else x≠0 ∧ IsSquare x
section Small
variable {S:Type} [Fintype S] [instDecidableEqS:DecidableEq S] (ps:S → ℕ)
noncomputable def zl:ℕ := ∏s,ze (ps s)
lemma zkY {S:Type}
   [Fintype S]
   [DecidableEq S]
   (ps:S → ℕ) (s:S):ze (ps s)∣zl ps := dvd_prod_of_mem _ (mem_univ s)
noncomputable def zdb (s:S):ZMod (zl ps) →+* ZMod (ze (ps s)) :=
 ZMod.castHom (zkY ps s) _
@[simp] lemma zyy (s:S) (n:ℕ):zdb ps s (n:ZMod (zl ps))=(n:ZMod (ze (ps s))) := map_natCast _ _
noncomputable def zdc (s t:ZMod (zl ps)):Prop :=
 ∀i,zda (ps i) (zdb ps i (t-s))
end Small
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Roots
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [instFactNatPrimepsi : ∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
noncomputable def zeT (s:ZMod (zl ps)) (z:zb p) :
   ∀i,ZMod (ze (zI ps p i)) := fun i => match i with
 | Sum.inl j => zdb ps j s
 | Sum.inr j => ((z j).val:ZMod (ze (p j)))
end Roots
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators ComplexConjugate
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section LowPair
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end LowPair
section PairTail
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
end PairTail
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference PairBridge
section FullPair
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end FullPair
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section GenericLow
variable {J V:Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
 (p:J → ℕ) [∀j,Fact (p j).Prime]
end GenericLow
section Retained
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [instFactNatPrimepj : ∀j,Fact (p j).Prime]
end Retained
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
end SquareDifference
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Low
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Low
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
noncomputable def zg:ℝ := 1/100000
noncomputable def zW:ℝ := 1/64
noncomputable def zh (d:ℕ):ℝ := zg*zW/(1000*((d:ℝ)+1))
noncomputable def zav (d:ℕ):ℝ := zW*zh d/4
noncomputable def zA (d:ℕ):ℝ := zW*zh d/(100*((d:ℝ)+1))
noncomputable def zw (N:ℕ) (a:ℝ):ℕ := ⌊(N:ℝ)^a⌋₊
noncomputable def zaw (N D:ℕ):ℕ := ⌈(N:ℝ)/(D:ℝ)^2⌉₊
lemma zdd (C a b:ℝ) (hab:a<b) :
   ∀ᶠ N:ℕ in atTop,C*(N:ℝ)^a≤(N:ℝ)^b := by
 have h := ((tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C
 filter_upwards [h,eventually_ge_atTop 1] with N hN hN1
 have hN0:(0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
 calc
   _ ≤ (N:ℝ)^(b-a)*(N:ℝ)^a := mul_le_mul_of_nonneg_right hN (by positivity)
   _ = _ := by rw [←Real.rpow_add hN0]; congr 1; ring
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
noncomputable def zcd (d M N:ℕ):ℝ :=
 (1+(M:ℝ)^2*(N:ℝ)^(2*zh d-1))^d
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
noncomputable def zcw (N K:ℕ):ℕ := ⌈(N:ℝ)/K⌉₊
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
noncomputable def zde (d M K H:ℕ) (R:ℝ):ℝ :=
 (M:ℝ)^d*(K:ℝ)^(3*d)*(H:ℝ)^(-(1:ℝ)/3)*((K:ℝ)^2*M*zaE+R^2)
section Ordered
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Ordered
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Global
variable {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
 (ps:S → ℕ) (p:J → ℕ) [∀i,Fact (ps i).Prime] [∀j,Fact (p j).Prime]
end Global
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
noncomputable def zfJ (d M N K H:ℕ) (C:ℝ):ℝ :=
 (K:ℝ)⁻¹*(2*(C*(N:ℝ)^(zA d))^(2*d))+
   (d:ℝ)*(K:ℝ)^(-zW)*(C*(N:ℝ)^(zA d))^d+
   zde d M K H (C*(N:ℝ)^(zA d))
noncomputable def zel (d M:ℕ) (C:ℝ):ℝ :=
 2*C^(2*d)+(d:ℝ)*C^d+(M:ℝ)^(d+1)*zaE+(M:ℝ)^d*C^2
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section Mixed
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
noncomputable def zba (B:Finset J):ℝ := ∏j∈B,zbb (p j)
noncomputable def zbg (B:Finset J):((za → ∀j,ZMod (p j)) → ℝ) →ₗ[ℝ] ℝ :=
 zci (fun j => zaj (p:=p j)) (fun j => zcp (p:=p j)) B
end Mixed
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Mixed
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
end Mixed
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
section Small
variable {S:Type} [Fintype S] [instDecidableEqS:DecidableEq S] (ps:S → ℕ) [∀s,Fact (ps s).Prime]
lemma zfK {S:Type}
   [Fintype S]
   [DecidableEq S]
   (ps:S → ℕ)
   [∀ (s:S),Fact (Nat.Prime (ps s))]:0<zl ps := prod_pos (fun s _ => zeP (Fact.out:(ps s).Prime))
noncomputable def zlo (hinj:Function.Injective ps) :
   ZMod (zl ps) ≃+* (∀s,ZMod (ze (ps s))) :=
 ZMod.prodEquivPi _ (zec ps (fun _ => Fact.out) hinj)
noncomputable def zeY (s:za → ZMod (zl ps)):Prop :=
 ∀k<24,zdc ps (s (zf k)) (s (zf (k+1)))
noncomputable def zen:ℝ := by
 classical
 letI:NeZero (zl ps) := ⟨(zfK ps).ne'⟩
 exact 𝔼 s:za → ZMod (zl ps),if zeY ps s then (1:ℝ) else 0
end Small
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
section Average
variable {J:Type} [Fintype J] [DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
end Average
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
lemma zzX :
   ∃P:ℕ,64≤P ∧ ∀{p:ℕ} [Fact p.Prime],P≤p →
     max zG zaQ≤(p:ℝ) ∧
     zbj≤(p:ℝ) ∧ zbb p≤1/(p:ℝ)^4 := by
 have he := zdd zgi (-(81:ℝ)/16) (-4) (by norm_num)
 have ht : ∀ᶠ p:ℕ in atTop,
     max (max zG zaQ) zbj≤(p:ℝ) :=
   tendsto_natCast_atTop_atTop.eventually_ge_atTop _
 obtain ⟨P,hP⟩ := eventually_atTop.mp (he.and ht)
 refine ⟨max P 64,le_max_right _ _,?_⟩
 intro p _ hp
 have hp' := hP p ((le_max_left _ _).trans hp)
 have hm := (le_max_left _ _).trans hp'.2
 have hr := (le_max_right _ _).trans hp'.2
 refine ⟨hm,hr,?_⟩
 have hh := (zpE ((le_max_left _ _).trans hm)).trans hp'.1
 simpa only [Real.rpow_neg (Nat.cast_nonneg _),show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,one_div] using hh
section Budget
variable {J:Type} [instFintypeJ:Fintype J] [instDecidableEqJ:DecidableEq J] (p:J → ℕ) [∀j,Fact (p j).Prime]
end Budget
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped BigOperators Topology
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
namespace SquareDifference
structure zeZ {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
   (ps:S → ℕ) (p:J → ℕ) [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime] (N:ℕ):Prop where
 injective:Function.Injective (zI ps p)
 lower : ∀j,64≤p j
 mass : ∀j,max zG zaQ≤(p j:ℝ)
 reflection : ∀j,zbj≤(p j:ℝ)
 coprime : ∀j,(zl ps).Coprime (p j)
 zlr : ∀j,zbb (p j)≤1/(p j:ℝ)^4
 cover : ∀r:ℕ,r.Prime → r≤N → ∃i,zI ps p i=r
lemma zeZ.mono {S J:Type} [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
   {ps:S → ℕ} {p:J → ℕ} [∀s,Fact (ps s).Prime] [∀j,Fact (p j).Prime]
   {N n:ℕ} (h:zeZ ps p N) (hn:n≤N):zeZ ps p n :=
 ⟨h.injective,h.lower,h.mass,h.reflection,h.coprime,h.zlr,fun r hr hrn => h.cover r hr (hrn.trans hn)⟩
def zAk (P:ℕ):Finset ℕ := (range P).filter Nat.Prime
def zAl (P N:ℕ):Finset ℕ := (Icc P N).filter Nat.Prime
abbrev zfL (P:ℕ) := ↥(zAk P)
abbrev zeo (P N:ℕ) := ↥(zAl P N)
def zbE (P:ℕ):zfL P → ℕ := Subtype.val
def zcM (P N:ℕ):zeo P N → ℕ := Subtype.val
instance zAP (P:ℕ) (s:zfL P):Fact (zbE P s).Prime :=
 ⟨(mem_filter.mp s.property).2⟩
instance zAQ (P N:ℕ) (s:zeo P N):Fact (zcM P N s).Prime :=
 ⟨(mem_filter.mp s.property).2⟩
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
open scoped BigOperators
namespace SquareDifference
open LiftAnalysis.SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset Filter
open scoped Topology
namespace SquareDifference
end SquareDifference
end
end OAI
namespace OAI
section
open Finset
namespace SquareDifference
end SquareDifference
end
end OAI
open Filter
open scoped Pointwise Topology

open Finset OAI.SquareDifference
noncomputable def Fexpl:ℕ → ℕ → Finset ℕ → ℝ :=
fun (P N:ℕ) (A:Finset ℕ) => open Finset in
 let H := 24; let T := 80
 let V := Fin (2*T+1) → Equiv.Perm (Fin H)
 let J := {q // q ∈ (Icc P N).filter Nat.Prime}
 haveI : ∀ j:J,NeZero j.1 := fun j => ⟨(mem_filter.1 j.2).2.ne_zero⟩
 let g:(∀ j:J,ZMod j.1) → ℝ := fun x => ∑ U ∈ univ.filter (fun U:Finset J => ∏ j ∈ U,j.1 ≤ ⌊(N:ℝ)^(1/100000:ℝ)⌋₊),
   (N:ℝ)⁻¹ * ∑ n ∈ range N,(if n ∈ A then 1 else 0) * ∏ j ∈ U,((if x j - n = 0 then (j.1:ℝ) else 0) - 1)
 let M:(q:ℕ) → [NeZero q] → ((V → ZMod q) → ℝ) → ℝ := fun q _ G =>
   ∑ S ∈ (univ:Finset (Fin (2*T+1))).powerset,let E := ({b // b ∉ S} → Equiv.Perm (Fin H)) × Fin ((H.factorial/2)^S.card)
   if S.card ≤ T+1 then (q:ℝ)^(-(S.card:ℝ)/16) *
     univ.expect fun Y:E → ZMod q => univ.expect fun i:V → Fin ((H.factorial/2)^S.card) =>
     (∏ e ∈ (by classical exact if S.card ≤ T then univ.filter fun e:E × E =>
         T+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate H).card else ∅),
       (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
     Real.exp (1/2 * ∑ v, ∑ w,(∑ b ∈ S, ∑ π:{π:Fin H × Fin H // π.1 < π.2},
         if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
       if i v = i w then 1 else 0) *
     G fun v => Y (fun b => v b.1,i v)
   else 0
 ∑ z : ∀ j:J,V → ZMod j.1,(∏ j,(M j.1 fun _ => 1)⁻¹ * M j.1 fun y => if y = z j then 1 else 0) * ∏ v,g fun j => z j v

lemma validity_expl (q:ℕ) [Fact q.Prime] (S:Finset (Fin zc)) (Y:zag S → ZMod q) :
   zaz S Y = (∏ e ∈ (by classical exact if S.card ≤ 80 then univ.filter fun e:zag S × zag S =>
         80+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate zn).card else ∅),
       (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) := by
 unfold zaz zay zbS zJ zbh zx
 congr!
lemma weight_expl (S:Finset (Fin zc)) (i:za → zS S):zbu S i = Real.exp (1/2 * ∑ v, ∑ w,(∑ b ∈ S, ∑ π:{π:Fin 24 × Fin 24 // π.1 < π.2},
         if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*((24:ℕ):ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
       if i v = i w then 1 else 0) := by
 unfold zbu zaJ zdg zap zab zaF zam
 rfl
lemma component_expl (q:ℕ) [Fact q.Prime] (S:Finset (Fin zc)) (G:(za → ZMod q) → ℝ) :
   zM S G = (let H := 24; let T := 80; let E := ({b // b ∉ S} → Equiv.Perm (Fin H)) × Fin ((H.factorial/2)^S.card)
     univ.expect fun Y:E → ZMod q => univ.expect fun i:(Fin (2*T+1) → Equiv.Perm (Fin H)) → Fin ((H.factorial/2)^S.card) =>
     (∏ e ∈ (by classical exact if S.card ≤ T then univ.filter fun e:E × E =>
         T+1 ≤ (univ.filter fun b => e.2.1 b = e.1.1 b * finRotate H).card else ∅),
       (by classical exact if Y e.2 - Y e.1 ≠ 0 ∧ IsSquare (Y e.2 - Y e.1) then (1:ℝ) else 0)) *
     Real.exp (1/2 * ∑ v, ∑ w,(∑ b ∈ S, ∑ π:{π:Fin H × Fin H // π.1 < π.2},
         if w = Function.update v b (v b * Equiv.swap π.1.1 π.1.2) then (1/(10*(H:ℝ)^2))^(π.1.2.val - π.1.1.val) else 0) *
       if i v = i w then 1 else 0) *
     G fun v => Y (fun b => v b.1,i v)) := by
 unfold zM
 simp only [validity_expl,weight_expl]
 rfl
open Filter Finset
open OAI.SquareDifference
open scoped Topology
open OAI.SquareDifference Finset Filter
namespace Adapter
lemma mass (q:ℕ) [Fact q.Prime] : zbb q = (zaP (p:=q) (fun _ => 1))⁻¹ * ∑ S ∈ (univ : Finset (Fin zc)).powerset,(if S.card ≤ zx+1 ∧ zx+1 ≤ S.card then zaW q S * zM (p:=q) S (fun _ => 1) else 0) := by
  unfold zbb zcp
  rw [LinearMap.smul_apply,smul_eq_mul,zdC]
  simp only [zcE, powerset_univ, sum_filter, ← le_antisymm_iff]
lemma local_bound : OMA.R_Green65_green_65_R1_H2_R1.H1 := by
  obtain ⟨Q,_,hh⟩ := zzX
  filter_upwards [eventually_ge_atTop Q] with q hq
  intro hpr inst
  letI : Fact q.Prime := ⟨hpr⟩
  have h := (hh hq).2.2
  rw [mass] at h
  unfold zaP zaW at h
  simp only [component_expl] at h
  simp only [Nat.zero_le,and_true]; exact h
end Adapter

theorem OMA.solution : OMA.R_Green65_green_65_R1_H2_R1.H1 := Adapter.local_bound
