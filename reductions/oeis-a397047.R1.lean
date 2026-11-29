import OMAStatements.S_oeis_a397047
import Mathlib

/-!
# Spezia's digit-sum sieve

The analytic inputs are the relative density in Mauduit and Rivat,
"Sur un problème de Gelfond : la somme des chiffres des nombres premiers",
Annals of Mathematics 171 (2010), equation (4), and the prime number theorem.
The decimal word enumeration, entropy lower bound, conditional concentration,
and zero insertion/deletion bijection are proved below.
-/


open Filter Topology Finset OMA.S_oeis_a397047
open scoped BigOperators Classical
namespace OMA.R_oeis_a397047_R1

/-- Mauduit–Rivat, equation (4), specialized to parity of decimal digit sums. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ => (((Finset.range (n+1)).filter (fun p => Nat.Prime p ∧
    Even (Nat.digits 10 p).sum)).card : ℝ) / n.primeCounting) atTop (𝓝 (1/2:ℝ))

/-- The ordinary prime number theorem. -/
def H2 : Prop := Tendsto (fun n : ℕ => (n.primeCounting:ℝ)*Real.log n/n) atTop (𝓝 1)

end OMA.R_oeis_a397047_R1

namespace OMA.R_oeis_a397047_R1
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397047.main := by
  classical
  intro h₁ h₂

  let Word (n : ℕ) := Fin 9 × (Fin n → Fin 10)
  let digitSum {n : ℕ} (w : Word n) := (w.1 : ℕ)+1+∑ i, (w.2 i : ℕ)
  let Good (D : ℕ → Prop) (n : ℕ) := {w : Word n // D (digitSum w)}
  let wordCount (D : ℕ → Prop) (n : ℕ) := Nat.card (Good D n)
  let zeroCount {n : ℕ} (w : Word n) := (Finset.univ.filter (fun i => w.2 i = 0)).card

  have sum_insert_zero {n : ℕ} (w : Fin n → Fin 10) (i : Fin (n+1)) :
      (∑ j, ((i.insertNth (α:=fun _ => Fin 10) 0 w j : Fin 10) : ℕ)) = ∑ j, (w j : ℕ) := by
    rw [Fin.sum_univ_succAbove _ i]
    simp
  have sum_remove_zero {n : ℕ} (w : Fin (n+1) → Fin 10) (i : Fin (n+1)) (h : w i=0) :
      (∑ j, (i.removeNth w j : ℕ)) = ∑ j, (w j : ℕ) := by
    conv_rhs => rw [Fin.sum_univ_succAbove _ i]
    simp [h,Fin.removeNth]
  let markEquiv (D : ℕ → Prop) (n : ℕ) :
      (Good D n × Fin (n+1)) ≃ ((w : Good D (n+1)) × {i : Fin (n+1) // w.val.2 i=0}) := {
    toFun := fun t =>
      ⟨⟨(t.1.val.1,t.2.insertNth (0:Fin 10) t.1.val.2),by
          simpa only [digitSum,sum_insert_zero] using t.1.property⟩,
        t.2,by simp⟩
    invFun := fun t =>
      (⟨(t.1.val.1,t.2.val.removeNth t.1.val.2),by
          simpa only [digitSum,sum_remove_zero _ _ t.2.property] using t.1.property⟩,t.2.val)
    left_inv := fun t => by
      rcases t with ⟨⟨⟨u,w⟩,hw⟩,i⟩
      simp
    right_inv := fun t => by
      rcases t with ⟨⟨⟨u,w⟩,hw⟩,⟨i,hi⟩⟩
      have H : i.insertNth (α:=fun _ => Fin 10) 0 (i.removeNth w) = w :=
        Fin.insertNth_eq_iff.mpr ⟨hi.symm,rfl⟩
      apply Sigma.ext
      · apply Subtype.ext
        exact congrArg (Prod.mk u) H
      · apply (Subtype.heq_iff_coe_eq (fun j => show i.insertNth (α:=fun _ => Fin 10) 0 (i.removeNth w) j=0 ↔ w j=0 by rw [H])).2
        rfl }
  have marked_identity (D : ℕ → Prop) (n : ℕ) :
      wordCount D n*(n+1) = ∑ w : Good D (n+1), zeroCount w.val := by
    classical
    have h := Fintype.card_congr (markEquiv D n)
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma,Nat.card_eq_fintype_card,
      wordCount,zeroCount,Fintype.card_subtype] using h

  let retained (m : ℕ) := m  ∈  keptUpTo m
  let allowed (k : ℕ) := ∀ d, retained d → ¬d ∣ k
  have mem_step (m d : ℕ) : d  ∈  keptUpTo (m+1) ↔
      d ∈ keptUpTo m ∨ d=m+1 ∧ 2 ≤ m+1 ∧ ∀ v  ∈  keptUpTo m, ¬v ∣ (Nat.digits 10 (m+1)).sum := by
    rw [keptUpTo]
    split_ifs with h <;>
      simp only [List.all_eq_true,bne_iff_ne,Nat.dvd_iff_mod_eq_zero,List.mem_cons] at * <;> tauto
  have retained_range {d m : ℕ} : d ∈ keptUpTo m → 2 ≤ d ∧ d ≤ m := by
    induction m with
    | zero => simp [keptUpTo]
    | succ m ih =>
      rw [mem_step]
      rintro (h|⟨rfl,h,_⟩)
      · exact ⟨(ih h).1,(ih h).2.trans (by omega)⟩
      · exact ⟨h,le_rfl⟩
  have stable {d m : ℕ} (h : d ≤ m) : d ∈ keptUpTo m ↔ retained d := by
    induction m,h using Nat.le_induction with
    | base => rfl
    | succ m h ih => rw [mem_step]; simp [show d ≠ m+1 by omega,ih]
  have nodup_kept (m : ℕ) : (keptUpTo m).Nodup := by
    induction m with
    | zero => simp [keptUpTo]
    | succ m ih =>
      rw [keptUpTo]
      split_ifs
      · exact List.nodup_cons.mpr ⟨fun h => (retained_range h).2.not_gt (by omega),ih⟩
      · exact ih
  have ds_lt {m : ℕ} (hm : 10 ≤ m) : (Nat.digits 10 m).sum < m := by
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : m ≠ 0)]
    simp only [List.sum_cons]
    have H := Nat.digit_sum_le 10 (m/10)
    omega
  have ds_pos {m : ℕ} (hm : 0 < m) : 0 < (Nat.digits 10 m).sum := by
    by_contra! h
    have z := List.sum_eq_zero_iff.mp (by omega : (Nat.digits 10 m).sum=0)
    have hn := (Nat.digits_ne_nil_iff_ne_zero (b:=10)).mpr (by omega : m ≠ 0)
    exact Nat.getLast_digit_ne_zero 10 (by omega : m ≠ 0) (z _ (List.getLast_mem hn))
  have retained_iff {m : ℕ} (hm : 10 ≤ m) : retained m ↔ allowed (Nat.digits 10 m).sum := by
    cases m with
    | zero => omega
    | succ m =>
      unfold retained allowed
      rw [mem_step]
      have old : m+1  ∉  keptUpTo m := fun h => (retained_range h).2.not_gt (by omega)
      simp only [old, false_or, true_and, show 2 ≤ m+1 by omega]
      constructor
      · intro h d hd dvd
        have hsmall := Nat.le_of_dvd (ds_pos (by omega : 0 < m+1)) dvd
        have hlt := ds_lt hm
        exact h d ((stable (by omega : d ≤ m)).2 hd) dvd
      · intro h d hd
        exact h d ((stable (retained_range hd).2).1 hd)
  have allowed_prime {p : ℕ} (hp : p.Prime) (hbig : 10 ≤ p) (he : Even (Nat.digits 10 p).sum) : allowed p := by
    have h2 : retained 2 := by change 2 ∈ keptUpTo 2; decide +kernel
    have hnr : ¬retained p := fun hr => (retained_iff hbig|>.1 hr) 2 h2 he.two_dvd
    intro d hd h
    rcases (Nat.dvd_prime hp).1 h with rfl|rfl
    · have := (retained_range hd).1
      omega
    · exact hnr hd

  let rep {n : ℕ} (w : Word n) : List ℕ := List.ofFn (fun i => (w.2 i : ℕ)) ++ [w.1.val+1]
  let encode {n : ℕ} (w : Word n) : ℕ := Nat.ofDigits 10 (rep w)
  have digits_encode {n : ℕ} (w : Word n) : Nat.digits 10 (encode w) = rep w := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro l hl
      simp [rep] at hl
      rcases hl with ⟨i,rfl⟩|rfl
      · exact (w.2 i).isLt
      · have := w.1.isLt; omega
    · intro h
      simp [rep]
  have len_encode {n : ℕ} (w : Word n) : (Nat.digits 10 (encode w)).length=n+1 := by
    simp [digits_encode,rep]
  have sum_encode {n : ℕ} (w : Word n) : (Nat.digits 10 (encode w)).sum=digitSum w := by
    simp [digits_encode,rep,digitSum, List.sum_ofFn,add_comm]
  have encode_injective (n : ℕ) : Function.Injective (@encode n) := by
    rintro ⟨u,v⟩ ⟨u',v'⟩ h
    have hh := congrArg (Nat.digits 10) h
    simp only [digits_encode,rep] at hh
    obtain ⟨h1,h2⟩ := List.append_inj hh (by simp)
    apply Prod.ext
    · apply Fin.ext
      simpa using h2
    · funext i
      exact Fin.ext (congrFun (List.ofFn_inj.mp h1) i)
  have covers {n m : ℕ} (hl : (Nat.digits 10 m).length=n+1) : ∃ w : Word n, encode w=m := by
    let L := Nat.digits 10 m
    have hn : L ≠ [] := fun h => by change L.length = n+1 at hl; simp [h] at hl
    have hm : m ≠ 0 := Nat.digits_ne_nil_iff_ne_zero.mp hn
    let last := L.getLast hn
    have hp : 0 < last := Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hm)
    have hb : last < 10 := Nat.digits_lt_base (by decide) (List.getLast_mem hn)
    have hs : L.dropLast.length=n := by change L.length=n+1 at hl; simp [hl]
    let v (i : Fin n) : Fin 10 := ⟨L.dropLast[i.val]'(by omega),Nat.digits_lt_base (by decide)
        (List.dropLast_subset L (List.getElem_mem _))⟩
    let u : Fin 9 := ⟨last-1,by omega⟩
    refine ⟨(u,v),?_⟩
    have E : List.ofFn (fun i=> ((v i):ℕ)) = L.dropLast := by
      apply List.ext_getElem (by simp [hs])
      intro i hi hi';simp [v]
    dsimp only [encode, rep]
    rw [E,show (u:ℕ)+1=last by dsimp [u]; omega]
    change Nat.ofDigits 10 (L.dropLast ++ [L.getLast hn]) = m
    rw [List.dropLast_append_getLast hn]
    exact Nat.ofDigits_digits 10 m

  let keptSlice (n : ℕ) :=
    ((keptUpTo (10^n-1)).filter (fun m => (Nat.digits 10 m).length == n)).toFinset
  have slice_card (n : ℕ) : (keptSlice n).card=count n := by
    unfold keptSlice count
    rw [List.countP_eq_length_filter]
    exact List.toFinset_card_of_nodup ((nodup_kept _).filter _)
  have slice_mem {m n : ℕ} : m∈keptSlice n ↔ retained m ∧ (Nat.digits 10 m).length=n := by
    simp only [keptSlice,List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨hm,h⟩
      exact ⟨(stable (retained_range hm).2).1 hm,h⟩
    · rintro ⟨hm,h⟩
      have hlt := Nat.lt_base_pow_length_digits (by decide : 1<10) (m:=m)
      rw [h] at hlt
      exact ⟨(stable (by omega)).2 hm,h⟩
  have source_count {n : ℕ} (hn : 1≤n) : count (n+1) = wordCount allowed n := by
    let f : Good allowed n → ↥(keptSlice (n+1)) :=
      fun w => ⟨encode w.val,slice_mem.mpr ⟨(retained_iff (by
        have H := (Nat.lt_digits_length_iff (k:=1) (by decide : 1<10) (encode w.val)).mp
          (by rw [len_encode];omega)
        simpa using H)).mpr ((sum_encode w.val).symm ▸ w.property),len_encode w.val⟩⟩
    have inj : Function.Injective f := fun _ _ h =>
      Subtype.ext (encode_injective n (congrArg Subtype.val h))
    have surj : Function.Surjective f := by
      rintro ⟨m,hm⟩
      obtain ⟨hr,hl⟩ := slice_mem.mp hm
      obtain ⟨w,hw⟩ := covers hl
      have hbig : 10 ≤ m := by
        simpa using (Nat.lt_digits_length_iff (k:=1) (by decide : 1<10) m).mp (by omega)
      have ha := (retained_iff hbig).mp hr
      rw [←hw,sum_encode] at ha
      exact ⟨⟨w,ha⟩,Subtype.ext hw⟩
    dsimp only [wordCount]
    rw [←slice_card,←Fintype.card_coe,Nat.card_eq_fintype_card]
    exact (Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)).symm

  let Block (m : ℕ) := Fin m → Fin 10
  let weight {m : ℕ} (w : Block m) := ∑ i,(w i:ℕ)
  have weight_bound {m : ℕ} (w : Block m) : weight w≤9*m := by
    unfold weight
    have h := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin m=>9) (f:=fun i=>(w i:ℕ)) (fun i _=>by have :=(w i).isLt;omega)
    simpa [mul_comm] using h
  have pad (d a : ℕ) (h : a≤9*d) : ∃ w : Block d, weight w=a := by
    induction d generalizing a with
    | zero => exact ⟨Fin.elim0,by simp [weight] at *;omega⟩
    | succ d ih =>
      obtain ⟨w,hw⟩:=ih (a-min 9 a) (by omega)
      let j : Fin 10 := ⟨min 9 a,by omega⟩
      refine ⟨Fin.cons j w,?_⟩
      unfold weight
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      change min 9 a+weight w=a
      omega
  let reflDigit (x : Fin 10) : Fin 10 := ⟨9-x.val,by omega⟩
  have comp_weight {m : ℕ} (w : Block m) :
      weight (fun i=>reflDigit (w i))+weight w=9*m := by
    unfold weight
    rw [←Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin m, 9 := Finset.sum_congr rfl (fun i _=> by dsimp [reflDigit];have := (w i).isLt;omega)
      _ = _ := by simp [mul_comm]
  have append_weight {m n : ℕ} (u : Block m) (v : Block n) :
      weight (Fin.append u v)=weight u+weight v := by
    dsimp only [weight]
    rw [Fin.sum_univ_add];simp only [Fin.append_left, Fin.append_right]
  let Wt {m : ℕ} (w : Block m) : Fin (9*m+1) := ⟨weight w,by have :=weight_bound w;omega⟩
  let Fiber (m : ℕ) (s : Fin (9*m+1)) := {w : Block m // Wt w=s}
  have many (m : ℕ) : ∃ s : Fin (9*m+1),
      (10:ℝ)^m/(9*m+1) ≤ (Nat.card (Fiber m s):ℝ) := by
    classical
    have h : Fintype.card (Fin (9*m+1)) • ((10:ℝ)^m/(9*m+1)) ≤ (Fintype.card (Block m):ℝ) := by
      simp [Block,nsmul_eq_mul]
      field_simp
      exact le_rfl
    obtain ⟨s,hs⟩:=Fintype.exists_le_card_fiber_of_nsmul_le_card (Wt (m:=m)) h
    exact ⟨s,by simpa [Fiber,Nat.card_eq_fintype_card,Fintype.card_subtype] using hs⟩
  have balanced_count (D : ℕ→Prop) {n m a : ℕ} (h2 : m+m≤n) (lo : 9*m≤a) (hi : a≤9*(n-m)) (ok : D (1+a)) :
      ((10:ℝ)^m/(9*m+1))^2 ≤ (wordCount D n:ℝ) := by
    let d := n-(m+m)
    have nd : m+m+d=n := by dsimp [d];omega
    have diff : a-9*m≤9*d := by dsimp [d];omega
    obtain ⟨p,hp⟩:=pad d (a-9*m) diff
    obtain ⟨s,hs⟩:=many m
    let pair (t : Fiber m s × Fiber m s) := Fin.append t.1.val (fun i=>reflDigit (t.2.val i))
    let w (t : Fiber m s × Fiber m s) : Word (m+m+d) := (0,Fin.append (pair t) p)
    have ds (t) : D (digitSum (w t)) := by
      have A := congrArg Fin.val t.1.property
      have B := congrArg Fin.val t.2.property
      change weight t.1.val = _ at A
      change weight t.2.val = _ at B
      have c:=comp_weight t.2.val
      change D (0+1+weight (Fin.append (Fin.append t.1.val (fun i=>reflDigit (t.2.val i))) p))
      rw [append_weight,append_weight,hp]
      convert ok using 1;omega
    let f (t : Fiber m s × Fiber m s) : Good D (m+m+d) := ⟨w t,ds t⟩
    have inj : Function.Injective f := by
      intro x y e
      have E := congrArg (fun z : Good D (m+m+d)=>z.val.2) e
      have E1 (i : Fin (m+m)) := congrFun E (Fin.castAdd d i)
      have P (i) : pair x i = pair y i := by simpa only [f,w,Fin.append_left] using E1 i
      apply Prod.ext
      · apply Subtype.ext;funext i
        simpa only [pair,Fin.append_left] using P (Fin.castAdd m i)
      · apply Subtype.ext;funext i;apply Fin.ext
        have e' := congrArg Fin.val (P (Fin.natAdd m i))
        simp only [pair,Fin.append_right,reflDigit] at e'
        have := (x.2.val i).isLt;have := (y.2.val i).isLt;omega
    have cnt := Nat.card_le_card_of_injective f inj
    rw [Nat.card_prod,←sq,nd] at cnt
    exact (pow_le_pow_left₀ (by positivity) hs 2).trans (by exact_mod_cast cnt)

  have entropy_lower (D : ℕ→Prop) (k : ℕ→ℕ) (ok : ∀ n, D (k n))
      (hk : Tendsto (fun n:ℕ=>(k n:ℝ)/n) atTop (𝓝 (9/2:ℝ))) :
      ∀ b : ℝ, 0<b → b<10 → ∀ᶠ n:ℕ in atTop, b^n ≤ (wordCount D n:ℝ) := by
    let a := fun n=>k n-1
    let s := fun n=>min (a n) (9*n-a n)
    let m := fun n=>s n/9
    have top : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have kbd : ∀ᶠ n:ℕ in atTop, 0<k n ∧ k n ≤ 9*n := by
      filter_upwards [hk.eventually_const_lt (by norm_num : (1:ℝ)<9/2),hk.eventually_lt_const (by norm_num : (9/2:ℝ)<9),eventually_gt_atTop 0] with n hlo hhi hn
      have np : 0<(n:ℝ) := by exact_mod_cast hn
      constructor
      · have hh := (lt_div_iff₀ np).mp hlo
        exact_mod_cast (show (0:ℝ)<k n by linarith)
      · have hh := (div_lt_iff₀ np).mp hhi
        exact_mod_cast hh.le
    have A : Tendsto (fun n:ℕ=>(a n:ℝ)/n) atTop (𝓝 (9/2:ℝ)) := by
      have T := hk.sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop top)
      rw [sub_zero] at T
      apply T.congr'
      filter_upwards [kbd] with n ⟨hn,_⟩
      dsimp [a]; rw [Nat.cast_sub hn,Nat.cast_one,sub_div]
    have S : Tendsto (fun n:ℕ=>(s n:ℝ)/n) atTop (𝓝 (9/2:ℝ)) := by
      have T := A.min ((tendsto_const_nhds (x:=(9:ℝ))).sub A)
      norm_num at T
      apply T.congr'
      filter_upwards [kbd,eventually_gt_atTop 0] with n ⟨_,hi⟩ hn
      have an : a n≤9*n := by dsimp [a];omega
      have np : 0<(n:ℝ) := by exact_mod_cast hn
      change min ((a n:ℝ)/n) (9-(a n:ℝ)/n) = (s n:ℝ)/n
      dsimp only [s]
      rw [Nat.cast_min,Nat.cast_sub an,Nat.cast_mul,Nat.cast_ofNat,←min_div_div_right np.le,sub_div,mul_div_cancel_right₀ _ np.ne']
    have rem0 : Tendsto (fun n:ℕ=>((s n%9:ℕ):ℝ)/n) atTop (𝓝 0) := by
      apply squeeze_zero (fun n=>by positivity) (fun n=>div_le_div_of_nonneg_right (by exact_mod_cast (Nat.mod_lt (s n) (by decide : 0<9)).le) (by positivity)) ((tendsto_const_nhds (x:=(9:ℝ))).div_atTop top)
    have M : Tendsto (fun n:ℕ=>(m n:ℝ)/n) atTop (𝓝 (1/2:ℝ)) := by
      have T:=(S.sub rem0).div_const 9
      norm_num at T
      apply T.congr
      intro n
      have hn : 9*(m n:ℝ)+((s n%9:ℕ):ℝ)=(s n:ℝ) := by exact_mod_cast Nat.div_add_mod (s n) 9
      change ((s n:ℝ)/n-((s n%9:ℕ):ℝ)/n)/9 = _
      rw [←hn];ring
    have valid : ∀ᶠ n:ℕ in atTop, m n+m n≤n ∧ 9*m n≤a n ∧ a n≤9*(n-m n) ∧ 1+a n=k n := by
      filter_upwards [kbd] with n ⟨lo,hi⟩
      have A1 := Nat.div_mul_le_self (s n) 9
      have A2 := min_le_left (a n) (9*n-a n)
      have A3 := min_le_right (a n) (9*n-a n)
      dsimp [m,s,a] at *
      omega
    have cost : Tendsto (fun n:ℕ=>Real.log (9*(m n:ℝ)+1)/n) atTop (𝓝 0) := by
      have LL := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top
      have T := ((tendsto_const_nhds (x:=Real.log 10)).div_atTop top).add LL
      rw [zero_add] at T
      apply squeeze_zero' (Eventually.of_forall (fun n=>div_nonneg (Real.log_nonneg (by linarith [show 0≤9*(m n:ℝ) by positivity])) (by positivity))) _ T
      filter_upwards [valid,eventually_gt_atTop 0] with n Hv hn
      have mn : m n≤n := by omega
      have np : 0<(n:ℝ) := by exact_mod_cast hn
      change Real.log (9*(m n:ℝ)+1)/n ≤ Real.log 10/n+Real.log n/n
      rw [←add_div,←Real.log_mul (by norm_num) np.ne']
      apply div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) np.le
      have A' : (m n:ℝ)≤n := by exact_mod_cast mn
      have F' : (1:ℝ)≤n := by exact_mod_cast hn
      linarith
    intro b hb h10
    have T := (M.mul_const (2*Real.log 10)).sub (cost.const_mul 2)
    rw [show 1/2*(2*Real.log 10)-2*0=Real.log 10 by ring] at T
    have LT : ∀ᶠ n:ℕ in atTop, Real.log b < ((m n:ℝ)/n)*(2*Real.log 10)-2*(Real.log (9*(m n:ℝ)+1)/n) := by
      exact T.eventually_const_lt (Real.log_lt_log hb h10)
    filter_upwards [valid,LT,eventually_gt_atTop 0] with n ⟨hm,hl,hu,e⟩ hL hn
    apply le_trans _ (balanced_count D hm hl hu (e ▸ ok n))
    have np : 0<(n:ℝ) := by exact_mod_cast hn
    have lg := (lt_div_iff₀ np).mp (show Real.log b < (2*(m n:ℝ)*Real.log 10-2*Real.log (9*(m n:ℝ)+1))/n by convert hL using 1; ring)
    apply (Real.log_le_log_iff (pow_pos hb n) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_pow]
    push_cast
    linarith

  let total (D : ℕ → Prop) (n:ℕ) : ℝ := ∑ w:Good D n,(zeroCount w.val:ℝ)
  let freq (D : ℕ→Prop) (n:ℕ) : ℝ := total D n / ((wordCount D n:ℝ)*n)
  let growth (a t:ℝ) := (9+Real.exp t)/Real.exp (t*a)
  have sum_tilt (n:ℕ) (t:ℝ) :
      (∑ w:Word n, (Real.exp t)^(zeroCount w)) = 9*(9+Real.exp t)^n := by
    let z:=Real.exp t
    have h (f:Fin n→Fin 10) : (∏ i,z^(if f i=0 then 1 else 0 : ℕ)) =
        z^((Finset.univ.filter (fun i=>f i=0)).card) := by
      rw [Finset.prod_pow_eq_pow_sum,Finset.sum_boole]
      simp
    have s : (∑ a:Fin 10, z^(if a=0 then 1 else 0 : ℕ)) = 9+z := by
      rw [show (fun a:Fin 10=>z^(if a=0 then 1 else 0 : ℕ)) =
         fun a=>1+(if a=0 then z-1 else 0) by funext a;by_cases e:a=0 <;> simp [e]]
      rw [Finset.sum_add_distrib];simp;ring
    have P:=Fintype.prod_sum (fun (_i:Fin n) (a:Fin 10)=>z^(if a=0 then 1 else 0 : ℕ))
    simp only [s,h,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at P
    rw [Fintype.sum_prod_type]
    change (∑ _j:Fin 9, ∑ f:Fin n→Fin 10, z^((Finset.univ.filter (fun i=>f i=0)).card))=_
    simp [←P,z]
  have count_le (D:ℕ→Prop) (n:ℕ) (a t:ℝ) (h : 0≤t*(total D n-(wordCount D n:ℝ)*(n:ℝ)*a)) :
      (wordCount D n:ℝ) ≤ 9*(growth a t)^n := by
    let c:ℝ := wordCount D n
    let b := Real.exp (t*a)
    have bp : 0<b := Real.exp_pos _
    have num : (Fintype.card (Good D n):ℝ) = c := by simp only [c,wordCount,Nat.card_eq_fintype_card]
    have S : (∑ v:Good D n, (t*((zeroCount v.val:ℝ)-n*a)+1)) =
        t*(total D n - c*n*a)+c := by
      simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul,num,total];ring
    have exp_eq (v:Good D n) : Real.exp (t*((zeroCount v.val:ℝ)-n*a)) =
        (Real.exp t)^(zeroCount v.val) / b^n := by
      rw [mul_sub,Real.exp_sub,←Real.exp_nat_mul,←Real.exp_nat_mul]
      congr 2 <;> ring
    have T := Finset.sum_le_sum (s:=(Finset.univ : Finset (Good D n)))
      (fun v _=> Real.add_one_le_exp (t*((zeroCount v.val:ℝ)-n*a)))
    simp_rw [exp_eq] at T
    rw [S,←Finset.sum_div] at T
    let f := fun w : Word n=> (Real.exp t)^(zeroCount w)
    have full := Fintype.sum_subtype_add_sum_subtype (fun w:Word n=>D (digitSum w)) f
    have negnon : 0≤∑ v:{w:Word n // ¬D (digitSum w)}, f v.val := Finset.sum_nonneg (fun _ _=>by dsimp [f]; positivity)
    have total_le : (∑ v:Good D n, f v.val) ≤ 9*(9+Real.exp t)^n := by
      rw [←sum_tilt];change _≤∑ w:Word n,f w;linarith
    change 0≤t*(total D n-c*n*a) at h
    have Q : c≤(∑ v:Good D n, f v.val)/b^n := by dsimp [f];linarith
    calc c ≤ (∑ v:Good D n, f v.val)/b^n := Q
         _ ≤ (9*(9+Real.exp t)^n)/b^n := div_le_div_of_nonneg_right total_le (pow_nonneg bp.le _)
         _ = 9*(growth a t)^n := by dsimp [growth,b];rw [div_pow];ring
  have at_zero (a:ℝ) : growth a 0=10 := by norm_num [growth]
  have slope (a:ℝ) : HasDerivAt (growth a) (1-10*a) 0 := by
    have h:=((Real.hasDerivAt_exp (0:ℝ)).const_add 9).div (((hasDerivAt_id (0:ℝ)).mul_const a).exp) (by norm_num)
    apply h.congr_deriv
    norm_num
  have pick {a:ℝ} (h : a≠1/10) : ∃ t:ℝ, 0 < t*(a-1/10) ∧ 0<growth a t ∧ growth a t<10 := by
    have pos (t) : 0<growth a t := by dsimp [growth];positivity
    rcases lt_or_gt_of_ne h with hs|hs
    · have P := (slope a).tendsto_slope_zero_left.eventually_const_lt (show 0<1-10*a by linarith)
      have U : ∀ᶠ t in 𝓝[<] (0:ℝ), t<0 := self_mem_nhdsWithin
      obtain ⟨t,ht,hv⟩ := (U.and P).exists
      refine ⟨t,mul_pos_of_neg_of_neg ht (sub_neg.mpr hs),pos t,?_⟩
      simp only [zero_add,at_zero,smul_eq_mul] at hv
      by_contra! b
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr ht).le (sub_nonneg.mpr b))) hv
    · have P := (slope a).tendsto_slope_zero_right.eventually_lt_const (show 1-10*a<0 by linarith)
      have U : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
      obtain ⟨t,ht,hv⟩ := (U.and P).exists
      refine ⟨t,mul_pos ht (sub_pos.mpr hs),pos t,?_⟩
      simp only [zero_add,at_zero,smul_eq_mul] at hv
      by_contra! b
      exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr ht).le (sub_nonneg.mpr b))) hv
  have zero_frequency (D:ℕ→Prop)
      (hm:∀ b:ℝ, 0<b → b<10 → ∀ᶠ n:ℕ in atTop, b^n≤(wordCount D n:ℝ)) :
      Tendsto (freq D) atTop (𝓝 (1/10)) := by
    have exclusion {a:ℝ} (ha:a≠1/10) :
        ∀ᶠ n : ℕ in atTop, (freq D n-a)*(a-1/10)<0 := by
      obtain ⟨t,ht,hp,hr⟩:=pick ha
      let r:=growth a t
      let b:=(r+10)/2
      have rb : r<b := by dsimp [b,r];linarith
      have bp : 0<b := hp.trans rb
      have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hp.le bp.le)
        ((div_lt_one bp).mpr rb)).const_mul 9
      rw [mul_zero] at lim
      filter_upwards [lim.eventually_lt_const (show (0:ℝ)<1 by norm_num),hm b bp (by dsimp [b,r];linarith),
        eventually_gt_atTop 0] with n M hn hn0
      have cp : 0<(wordCount D n:ℝ) := (pow_pos bp _).trans_le hn
      have np : 0<(n:ℝ) := by exact_mod_cast hn0
      have hc : 0<(wordCount D n:ℝ)*(n:ℝ) := mul_pos cp np
      have eq : total D n=(freq D n)*((wordCount D n:ℝ)*n) := by
        unfold freq;rw [div_mul_cancel₀ _ hc.ne']
      by_contra! bad
      have tt : 0≤t*(freq D n-a) := by
        by_cases pos : 0<a-1/10
        · have tp : 0<t := pos_of_mul_pos_left ht pos.le
          exact mul_nonneg tp.le (nonneg_of_mul_nonneg_left bad pos)
        · have neg : a-1/10<0 := lt_of_le_of_ne (le_of_not_gt pos) (sub_ne_zero.mpr ha)
          have tp : t<0 := neg_of_mul_pos_left ht neg.le
          exact mul_nonneg_of_nonpos_of_nonpos tp.le (nonpos_of_mul_nonneg_left bad neg)
      have hh := count_le D n a t (by rw [eq];nlinarith [mul_nonneg tt hc.le])
      change 9*(r/b)^n < 1 at M
      rw [div_pow,←mul_div_assoc,div_lt_one (pow_pos bp _)] at M
      exact (not_lt_of_ge (hn.trans hh)) M
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards [exclusion ha.ne] with n h
      exact sub_pos.mp (pos_of_mul_neg_left h (sub_neg.mpr ha).le)
    · intro a ha
      filter_upwards [exclusion ha.ne'] with n h
      exact sub_neg.mp (neg_of_mul_neg_left h (sub_pos.mpr ha).le)

  have word_count_ratio (D : ℕ → Prop)
      (hm : ∀ b : ℝ, 0 < b → b < 10 → ∀ᶠ n : ℕ in atTop, b^n ≤ (wordCount D n : ℝ)) :
      Tendsto (fun n : ℕ => (wordCount D (n+1) : ℝ) / wordCount D n) atTop (𝓝 10) := by
    have base := (zero_frequency D hm).comp (tendsto_add_atTop_nat 1)
    have invlim := base.inv₀ (by norm_num : (1/10:ℝ) ≠ 0)
    convert invlim.congr' _ using 1
    · norm_num
    filter_upwards [hm 1 (by norm_num) (by norm_num)] with n hn
    have h := marked_identity D n
    have hr : (wordCount D n : ℝ) * (n+1) = total D (n+1) := by
      unfold total
      exact_mod_cast h
    change (freq D (n+1))⁻¹ = _
    dsimp only [freq]
    rw [←hr, inv_div, Nat.cast_add_one]
    exact mul_div_mul_right _ _ (by positivity : (n:ℝ)+1 ≠ 0)

  let evenPrime (p : ℕ) := p.Prime ∧ Even (Nat.digits 10 p).sum
  let evenPrimeCount (n : ℕ) : ℕ := by
    classical
    exact ((Finset.range (n+1)).filter evenPrime).card
  let decimalPNT : Prop := Tendsto (fun n:ℕ=>(n.primeCounting:ℝ)*Real.log n/n) atTop (𝓝 1)
  let parityDensity : Prop := Tendsto (fun n:ℕ=>(evenPrimeCount n:ℝ)/n.primeCounting) atTop (𝓝 (1/2:ℝ))
  let primeScale (x : ℝ) (n : ℕ) := ⌊x*n⌋₊
  have scale_ratio {x : ℝ} (hx : 0<x) :
      Tendsto (fun n:ℕ=>(primeScale x n:ℝ)/n) atTop (𝓝 x) := by
    have T:=(tendsto_const_nhds (x:=x) (f:=atTop (α:=ℕ))).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at T
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' T tendsto_const_nhds
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hp : (0:ℝ)<n := by exact_mod_cast hn
      apply (le_div_iff₀ hp).2
      have L := Nat.lt_floor_add_one (x*n)
      dsimp [primeScale]
      field_simp [hp.ne'];nlinarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      apply (div_le_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).2
      exact Nat.floor_le (by positivity)
  have scale_top {x : ℝ} (hx : 0<x) : Tendsto (primeScale x) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    have T := (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hx
    filter_upwards [T.eventually_ge_atTop a] with n hn
    exact Nat.le_floor (by simpa [mul_comm] using hn)
  have scaled_count {x : ℝ} (hx : 0<x)
      (h : Tendsto (fun n:ℕ=>(evenPrimeCount n:ℝ)*Real.log n/n) atTop (𝓝 (1/2:ℝ))) :
      Tendsto (fun n:ℕ=>(evenPrimeCount (primeScale x n):ℝ)*Real.log n/n) atTop (𝓝 (x/2)) := by
    let b := primeScale x
    have T:=scale_ratio hx
    have P:=scale_top hx
    have nt := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    have B := (Real.continuousAt_log hx.ne').tendsto.comp T
    have R : Tendsto (fun n:ℕ=>Real.log (b n)/Real.log n) atTop (𝓝 1) := by
      have TT := (B.div_atTop nt).add_const 1
      rw [zero_add] at TT
      apply TT.congr'
      filter_upwards [eventually_gt_atTop 0,P.eventually_gt_atTop 0,nt.eventually_gt_atTop 0] with n hn hb hl
      have nn : (0:ℝ)<n := by exact_mod_cast hn
      have bn : (0:ℝ)<b n := by exact_mod_cast hb
      change Real.log ((b n:ℝ)/n)/Real.log n+1=_
      change 0<Real.log n at hl
      rw [Real.log_div bn.ne' nn.ne'];field_simp [hl.ne'];ring
    have A := ((h.comp P).mul T).div R one_ne_zero
    rw [div_one,show 1/2*x=x/2 by ring] at A
    apply A.congr'
    filter_upwards [P.eventually_gt_atTop 1] with n hn
    have b1 : 1<(b n:ℝ) := by exact_mod_cast hn
    change (((evenPrimeCount (b n):ℝ)*Real.log (b n)/b n)*((b n:ℝ)/n))/(Real.log (b n)/Real.log n)=_
    field_simp [(Real.log_pos b1).ne',show (b n:ℝ)≠0 by linarith]
    ring
  have between {a b : ℕ} (h : evenPrimeCount a < evenPrimeCount b) :
      ∃ p, a < p ∧ p≤b ∧ evenPrime p := by
    classical
    by_contra! he
    apply (not_le_of_gt h)
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter,Finset.mem_range] at hp ⊢
    exact ⟨by by_contra! hp';exact he p (by omega) (by omega) hp.2,hp.2⟩
  have allowed_sequence (hm : parityDensity) (hp : decimalPNT) :
      ∃ k : ℕ→ℕ, (∀ n, allowed (k n)) ∧
        Tendsto (fun n:ℕ=>(k n:ℝ)/n) atTop (𝓝 (9/2:ℝ)) := by
    classical
    have base : Tendsto (fun n:ℕ=>(evenPrimeCount n:ℝ)*Real.log n/n) atTop (𝓝 (1/2:ℝ)) := by
      have H:=hm.mul hp
      rw [mul_one] at H
      apply H.congr'
      filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with n h
      have hn : (0:ℝ)<n.primeCounting := by exact_mod_cast h
      change ((evenPrimeCount n:ℝ)/n.primeCounting)*((n.primeCounting:ℝ)*Real.log n/n)=_
      field_simp [hn.ne']
    let x : ℝ := 9/2
    have hx : 0<x := by norm_num [x]
    have inter (y : ℝ) (hy : x<y) : ∀ᶠ n:ℕ in atTop, ∃ p, primeScale x n < p ∧ p≤primeScale y n ∧ evenPrime p := by
      have E := (scaled_count hx base).eventually_lt (scaled_count (hx.trans hy) base) (div_lt_div_of_pos_right hy (by norm_num : (0:ℝ)<2))
      filter_upwards [E] with n h
      have H : (evenPrimeCount (primeScale x n):ℝ)<evenPrimeCount (primeScale y n) := by
        by_contra! hh
        exact h.not_ge (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg _)) (by positivity))
      exact between (by exact_mod_cast H)
    have ex (n:ℕ) : ∃ p, (10≤p ∧ primeScale x n ≤ p) ∧ evenPrime p := by
      obtain ⟨i,hi,e⟩:=((scale_top hx).eventually_ge_atTop (max 10 (primeScale x n)) |>.and (inter (x+1) (lt_add_one _))).exists
      obtain ⟨p,hl,_,hg⟩:=e
      exact ⟨p,⟨by omega,by omega⟩,hg⟩
    let k := fun n=>Nat.find (ex n)
    have spec (n) : (10≤k n ∧ primeScale x n≤k n) ∧ evenPrime (k n) := Nat.find_spec (ex n)
    refine ⟨k,fun n=>allowed_prime (spec n).2.1 (spec n).1.1 (spec n).2.2,?_⟩
    apply tendsto_order.mpr
    constructor
    · intro z hz
      filter_upwards [(scale_ratio hx).eventually_const_lt hz] with n hn
      exact hn.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast (spec n).1.2) (by positivity))
    · intro z hz
      obtain ⟨y,hy,hz'⟩:=exists_between (show x<z from hz)
      filter_upwards [inter y hy,(scale_top hx).eventually_ge_atTop 10,(scale_ratio (hx.trans hy)).eventually_lt_const hz'] with n ⟨p,hl,hu,hP⟩ h10 hn
      have mk : k n≤p := Nat.find_min' (ex n) ⟨⟨by omega,hl.le⟩,hP⟩
      exact (div_le_div_of_nonneg_right (by exact_mod_cast mk.trans hu) (by positivity)).trans_lt hn
  obtain ⟨k, hk, ht⟩ := allowed_sequence h₁ h₂
  have T := word_count_ratio _ (entropy_lower _ k hk ht)
  have G : Tendsto (fun n : ℕ => n-1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    exact eventually_atTop.mpr ⟨b+1, fun n hn => by omega⟩
  apply (T.comp G).congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  change (wordCount allowed (n-1+1) : ℝ) / wordCount allowed (n-1) =
    (OMA.S_oeis_a397047.count (n+1) : ℝ) / OMA.S_oeis_a397047.count n
  have e : n-1+1 = n := by omega
  have hlast := source_count (n:=n-1) (by omega)
  rw [e] at hlast ⊢
  rw [source_count (n:=n) (by omega), hlast]
end OMA.R_oeis_a397047_R1
