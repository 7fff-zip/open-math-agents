import OMAStatements.S_oeis_a109036
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

namespace OMA.S_oeis_a109036.Proof

open Multiset

/-- Unpack a submultiset of a multiset with one distinguished part. -/
theorem split_head {a : ℕ} {s t : Multiset ℕ} (h : s ≤ a ::ₘ t) :
    s ≤ t ∨ ∃ r ≤ t, s = a ::ₘ r := by
  classical
  by_cases ha : a ∈ s
  · right
    refine ⟨s.erase a, ?_, (cons_erase ha).symm⟩
    rwa [← cons_erase ha, cons_le_cons_iff] at h
  · exact Or.inl ((le_cons_of_notMem ha).1 h)

/-- Merge reducible groups in the residual partition. All surviving subsums
already occurred in the original multiset. -/
theorem reduce_parts (A : ℕ → Prop) (s : Multiset ℕ)
    (h : ∀ x ∈ s, 0 < x ∧ A x) :
    ∃ v : Multiset ℕ, v.sum = s.sum ∧ (∀ x ∈ v, 0 < x ∧ A x) ∧
      (∀ t ≤ v, 2 ≤ t.card → ¬ A t.sum) ∧
      ∀ t ≤ v, ∃ u ≤ s, u.sum = t.sum := by
  classical
  induction s using (measure Multiset.card).wf.induction with
  | h s ih =>
    by_cases bad : ∃ b ≤ s, 2 ≤ b.card ∧ A b.sum
    · obtain ⟨b,hb,hcard,hab⟩ := bad
      let r := s-b
      have hrs : r+b=s := Multiset.sub_add_cancel hb
      have hr : r ≤ s := hrs ▸ le_add_right le_rfl
      have hsum := congrArg Multiset.sum hrs
      have hc := congrArg Multiset.card hrs
      simp only [sum_add,card_add] at hsum hc
      have hbp : 0 < b.sum := by
        have hn : b ≠ 0 := by rintro rfl; simp at hcard
        obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hn
        exact (h x (mem_of_le hb hx)).1.trans_le (le_sum_of_mem hx)
      let v := b.sum ::ₘ r
      have hv : v.card < s.card := by simp [v]; omega
      obtain ⟨w,hw,hwA,hwir,hlift⟩ := ih v hv (by
        intro x hx
        rcases mem_cons.1 hx with rfl | hx
        · exact ⟨hbp,hab⟩
        · exact h x (mem_of_le hr hx))
      refine ⟨w,by simpa [v,add_comm] using hw.trans (show v.sum=s.sum by simp [v]; omega),
        hwA,hwir,?_⟩
      intro t ht
      obtain ⟨u,hu,hu'⟩ := hlift t ht
      rcases split_head hu with hu | ⟨z,hz,rfl⟩
      · exact ⟨u,hu.trans hr,hu'⟩
      · refine ⟨z+b,hrs ▸ add_le_add_left hz b,?_⟩
        simpa [add_comm] using hu'
    · refine ⟨s,rfl,h,?_,fun t ht => ⟨t,ht,rfl⟩⟩
      exact fun t ht hc ha => bad ⟨t,ht,hc,ha⟩

/-- The two selected squares and the square unit for the remaining parts. -/
private structure Seed (n : ℕ) where
  L : ℕ
  B : ℕ
  Q : ℕ
  c : ℕ
  hB : 0 < B
  hQ : 0 < Q
  sqQ : IsSquare Q
  total : L^2 + B^2 + c*Q = n
  dominant : B^2+c*Q < L^2
  gap : c*Q < 2*L+1
  top : ∀ z : ℕ, 0 < z → z ≤ c*Q → Q ∣ z → ¬ IsSquare (n-z)

private theorem Seed.realize {n : ℕ} (d : Seed n) :
    ∃ p : Nat.Partition n, IsIrreducibleSquarePartition p ∧ d.L^2 ∈ p.parts ∧
      ∀ x ∈ p.parts, x ≤ d.L^2 := by
  let s := d.B^2 ::ₘ replicate d.c d.Q
  have hs : s.sum = d.B^2+d.c*d.Q := by simp [s]
  have hsq (x : ℕ) : IsSquare (x^2) := ⟨x,by ring⟩
  have hA : ∀ x ∈ s, 0 < x ∧ IsSquare x := by
    intro x hx
    rcases mem_cons.1 hx with rfl | hx
    · exact ⟨pow_pos d.hB _,hsq _⟩
    · obtain rfl := eq_of_mem_replicate hx
      exact ⟨d.hQ,d.sqQ⟩
  obtain ⟨v,hv,ha,hi,hlift⟩ := reduce_parts IsSquare s hA
  have ht := d.total
  have hd := d.dominant
  have hB := d.hB
  have hpart : (d.L^2 ::ₘ v).sum = n := by simp; omega
  let p : Nat.Partition n := ⟨d.L^2 ::ₘ v,by
    intro i h
    rcases mem_cons.1 h with rfl | h
    · omega
    · exact (ha i h).1, hpart⟩
  have hmax : ∀ x ∈ p.parts, x ≤ d.L^2 := by
    intro x hx
    rcases mem_cons.1 hx with rfl | hx
    · rfl
    · have := le_sum_of_mem hx; omega
  refine ⟨p,⟨?_,?_⟩, mem_cons_self _ _, hmax⟩
  · intro x hx
    have := hmax x hx
    refine ⟨by nlinarith [pow_pos hB 2],?_⟩
    rcases mem_cons.1 hx with rfl | hx
    · exact hsq _
    · exact (ha _ hx).2
  · intro w hw hcard hsmall hws
    rcases split_head hw with hw | ⟨r,hr,rfl⟩
    · exact hi w hw hcard hws
    · have hr0 : r ≠ 0 := by rintro rfl; simp at hcard
      obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hr0
      have hpos := (ha x (mem_of_le hr hx)).1.trans_le (le_sum_of_mem hx)
      obtain ⟨u,hu,he⟩ := hlift r hr
      simp only [sum_cons] at hws hsmall
      rcases split_head hu with hu | ⟨z,hz,rfl⟩
      · obtain ⟨j,hj,rfl⟩ := le_replicate_iff.1 hu
        simp at he
        obtain ⟨a,ha'⟩ := hws
        have := Nat.mul_le_mul_right d.Q hj
        have := d.gap
        by_cases hl : a ≤ d.L
        · nlinarith [Nat.mul_self_le_mul_self hl]
        · have hl' : d.L+1 ≤ a := by omega
          nlinarith [Nat.mul_self_le_mul_self hl']
      · obtain ⟨j,hj,rfl⟩ := le_replicate_iff.1 hz
        simp at he
        have hj' : (d.c-j)*d.Q+j*d.Q=d.c*d.Q := by rw [← Nat.add_mul,Nat.sub_add_cancel hj]
        have eqn : n-((d.c-j)*d.Q)=d.L^2+r.sum := by omega
        apply d.top ((d.c-j)*d.Q) (by omega) (by omega) (dvd_mul_left _ _)
        rwa [eqn]


/-- Each modulus is a square, and minus one is a quadratic residue modulo it. -/
def rootMod (i x : ℕ) := (840*i*x)^2+1
def modulus (i x : ℕ) := (rootMod i x)^2

private theorem mod_pair (i j x : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 4) :
    Nat.Coprime (modulus i x) (modulus j x) := by
  apply Nat.Coprime.pow_left
  apply Nat.Coprime.pow_right
  apply Nat.isCoprime_iff_coprime.mp
  unfold rootMod
  push_cast
  have hi3 : i ≤ 3 := by omega
  interval_cases i <;> interval_cases j
  · exact ⟨1-940800*(x:ℤ)^2,235200*(x:ℤ)^2,by ring⟩
  · exact ⟨1-793800*(x:ℤ)^2,88200*(x:ℤ)^2,by ring⟩
  · exact ⟨1-752640*(x:ℤ)^2,47040*(x:ℤ)^2,by ring⟩
  · exact ⟨1-5080320*(x:ℤ)^2,2257920*(x:ℤ)^2,by ring⟩
  · exact ⟨1-3763200*(x:ℤ)^2,940800*(x:ℤ)^2,by ring⟩
  · exact ⟨1-14515200*(x:ℤ)^2,8164800*(x:ℤ)^2,by ring⟩


theorem mod_representation (i x n : ℕ) :
    ∃ a b, a^2+b^2 ≡ n [MOD modulus i x] := by
  let v := 420*i*x
  let Q := modulus i x
  have hQ : Q=(4*v^2+1)^2 := by dsimp [Q,modulus,rootMod,v]; ring
  let I := v*(4*v^2+3)
  have hI : I^2+1=Q*(v^2+1) := by rw [hQ]; dsimp [I]; ring
  have ho : Q%2=1 := by simp [hQ,Nat.pow_mod, Nat.add_mod,Nat.mul_mod]
  let e := if n%2=1 then 0 else 1
  let m := n+e*Q
  have hm : m%2=1 := by
    dsimp [m,e]
    split <;> simp_all [Nat.add_mod]
  let z := m/2
  have hz : 2*z+1=n+e*Q := by dsimp [z]; change 2*(m/2)+1=m; omega
  refine ⟨z+1,I*z,Nat.ModEq.symm ?_⟩
  have hh : (z+1)^2+(I*z)^2 = n+Q*(e+(v^2+1)*z^2) := by
    calc
      _ = (2*z+1)+(I^2+1)*z^2 := by ring
      _ = _ := by rw [hz,hI]; ring
  rw [hh]
  simp [Nat.ModEq,Q]

private theorem mod_small {i x : ℕ} (hi : i ≤ 4) (hx : 1 ≤ x) :
    modulus i x ≤ 4000^4*x^4 := by
  have h : 840*i*x ≤ 3360*x := Nat.mul_le_mul_right x (by omega)
  have h' : (840*i*x)^2+1 ≤ (4000*x)^2 := by
    have := Nat.pow_le_pow_left h 2
    nlinarith [Nat.pow_le_pow_left hx 2]
  simpa [modulus,rootMod,mul_pow,← pow_mul] using Nat.pow_le_pow_left h' 2

private theorem mod_large {i x : ℕ} (hi : 1 ≤ i) (_hx : 1 ≤ x) :
    2*x^4 ≤ modulus i x := by
  have h : 2*x ≤ 840*i*x := Nat.mul_le_mul_right x (by omega)
  have h' : (2*x)^2 ≤ (840*i*x)^2+1 := by have := Nat.pow_le_pow_left h 2; omega
  have := Nat.pow_le_pow_left h' 2
  dsimp [modulus,rootMod]
  nlinarith only [this, Nat.zero_le (x^4)]

set_option maxHeartbeats 1600000 in
/-- Four pairwise-coprime moduli guarantee one avoids a prescribed nonzero
offset. Each modulus has size O(M^(1/4)). -/
theorem pick_modulus (D M t : ℕ) (ht : t ≤ 2*M)
    (hM : (16*(D*(4000^4*16)^3+1))^4 ≤ M) :
    ∃ i x, 1 ≤ i ∧ 1 ≤ x ∧ D*(modulus i x)^3 ≤ M ∧
      (t=0 ∨ ¬ modulus i x ∣ t) := by
  let T := Nat.nthRoot 16 M
  let x := T+1
  have hT : 1 ≤ T := by
    apply (Nat.le_nthRoot_iff (by decide : 16 ≠ 0)).2
    apply le_trans (b := (16*(D*(4000^4*16)^3+1))^4) ?_ hM
    simp only [one_pow]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlow : T^16 ≤ M := Nat.pow_nthRoot_le (.inl (by decide))
  have hhigh : M < x^16 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hx : 1 ≤ x := by dsimp [x]; omega
  have upper (i : ℕ) (hi : i ≤ 4) : D*(modulus i x)^3 ≤ M := by
    have h2 : x ≤ 2*T := by dsimp [x]; omega
    have hs : modulus i x ≤ (4000^4*16)*T^4 := by
      calc
        _ ≤ 4000^4*x^4 := mod_small hi hx
        _ ≤ 4000^4*(2*T)^4 := by gcongr
        _ = _ := by ring
    have hd : D*(4000^4*16)^3 ≤ T^4 := by
      have he : (16*(D*(4000^4*16)^3+1))^4 < (x^4)^4 := by
        simpa only [← pow_mul] using hM.trans_lt hhigh
      have hlt := (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).1 he
      have hle : x^4 ≤ 16*T^4 := by simpa [mul_pow] using Nat.pow_le_pow_left h2 4
      exact (Nat.le_succ _).trans ((Nat.mul_lt_mul_left (by decide : 0 < 16)).1 (hlt.trans_le hle)).le
    calc
      _ ≤ D*((4000^4*16)*T^4)^3 := by gcongr
      _ = (D*(4000^4*16)^3)*T^12 := by ring
      _ ≤ T^4*T^12 := by gcongr
      _ = T^16 := by ring
      _ ≤ _ := hlow
  by_cases ht0 : t=0
  · exact ⟨1,x,by decide,hx,upper 1 (by decide),Or.inl ht0⟩
  by_contra! no
  have allD (i : ℕ) (hi : 1 ≤ i) (hj : i ≤ 4) : modulus i x ∣ t := by
    exact (no i x hi hx (upper i hj)).2
  have cop (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 4) :=
    mod_pair i j x hi hij hj
  have h12 := (cop 1 2 (by decide) (by decide) (by decide)).mul_dvd_of_dvd_of_dvd
    (allD 1 (by decide) (by decide)) (allD 2 (by decide) (by decide))
  have h34 := (cop 3 4 (by decide) (by decide) (by decide)).mul_dvd_of_dvd_of_dvd
    (allD 3 (by decide) (by decide)) (allD 4 (by decide) (by decide))
  have hcross : Nat.Coprime (modulus 1 x*modulus 2 x) (modulus 3 x*modulus 4 x) := by
    apply Nat.Coprime.mul_left <;> apply Nat.Coprime.mul_right <;> apply cop <;> decide
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero ht0)
    (hcross.mul_dvd_of_dvd_of_dvd h12 h34)
  have low (i : ℕ) (hi : 1 ≤ i) := mod_large hi hx
  have ht' : (2*x^4 * (2*x^4))*(2*x^4 * (2*x^4)) ≤ t :=
    (Nat.mul_le_mul (Nat.mul_le_mul (low 1 (by decide)) (low 2 (by decide)))
      (Nat.mul_le_mul (low 3 (by decide)) (low 4 (by decide)))).trans hprod
  nlinarith only [ht',hhigh,ht]

/-- Choose a square root in the required residue class just below a given level. -/
def below (U Q a j : ℕ) := (U/Q-j)*Q + a%Q

theorem below_bounds {U Q a j : ℕ} (hq : 0 < Q) (hj : j*Q ≤ U) :
    below U Q a j + j*Q = U-U%Q+a%Q ∧ below U Q a j ≡ a [MOD Q] := by
  have hd := (Nat.le_div_iff_mul_le hq).2 hj
  have hu := Nat.div_add_mod U Q
  have he : (U/Q-j)*Q+j*Q=U/Q*Q := by rw [← Nat.add_mul,Nat.sub_add_cancel hd]
  constructor
  · dsimp [below]; rw [mul_comm Q] at hu; omega
  · simp [below,Nat.ModEq]

private theorem top_gap {n M D Q : ℕ} (hlo : M^2 ≤ n) (hhi : n < (M+1)^2)
    (_hm : 4 ≤ M) (hd : 2*D ≤ M) (ht : n-M^2=0 ∨ ¬ Q ∣ n-M^2) :
    ∀ z : ℕ, 0 < z → z ≤ D → Q ∣ z → ¬ IsSquare (n-z) := by
  rintro z hz hzd hq ⟨a,ha⟩
  have hmn : M ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) M).trans hlo
  have hzs : n = a^2+z := by rw [pow_two]; omega
  have ham : a ≤ M := by
    by_contra! hh
    have hh' : M+1 ≤ a := hh
    nlinarith [Nat.pow_le_pow_left hh' 2]
  have hea : a=M := by
    by_contra hh
    have hh' : a+1 ≤ M := by omega
    have hy : 2*M ≤ M^2-a^2+1 := by
      obtain ⟨v,hmv⟩ := Nat.exists_eq_add_of_le hh'
      rw [hmv]
      have hs : a^2 ≤ (a+1+v)^2 := by nlinarith
      nlinarith only [Nat.sub_add_cancel hs, Nat.zero_le (a*v),Nat.zero_le (v^2)]
    have hs := Nat.pow_le_pow_left ham 2
    have := Nat.sub_add_cancel hs
    omega
  subst a
  have hz' : n-M^2=z := by omega
  rw [hz'] at ht
  rcases ht with hh|hh <;> simp_all

set_option maxHeartbeats 1600000 in
private theorem build_seed {n M Q a b K : ℕ} (hmlo : M^2 ≤ n)
    (hmhi : n < (M+1)^2) (hq : 0 < Q) (hsq : IsSquare Q)
    (hrep : a^2+b^2 ≡ n [MOD Q]) (hoff : n-M^2=0 ∨ ¬ Q ∣ n-M^2)
    (hbig : 10000*(K+4)*Q^3 ≤ M) (i : Fin K) :
    ∃ d : Seed n, d.L=below M Q a (i.val+2) := by
  let j := i.val+2
  let L := below M Q a j
  have hi := i.isLt
  have hj2 : 2 ≤ j := by dsimp [j]; omega
  have hjK : j+1 ≤ K+3 := by dsimp [j]; omega
  have hq3 : Q ≤ Q^3 := Nat.le_self_pow (by decide) _
  have hq2 : Q^2 ≤ Q^3 := Nat.pow_le_pow_right hq (by decide)
  have hMQ : 10000*(K+4)*Q ≤ M :=
    (Nat.mul_le_mul_left _ hq3).trans hbig
  have hsmall : (K+4)*Q ≤ M := by rw [Nat.mul_assoc] at hMQ; omega
  have hjQ : j*Q ≤ M := (Nat.mul_le_mul_right Q (by omega : j ≤ K+4)).trans hsmall
  obtain ⟨hL,hLa⟩ := below_bounds (a:=a) hq hjQ
  change L+j*Q = _ at hL
  have hrem := Nat.mod_lt M hq
  have hrem' := Nat.mod_lt a hq
  have hremM := Nat.mod_le M Q
  have hjLo := Nat.mul_le_mul_right Q hj2
  have hbound := Nat.mul_le_mul_right Q hjK
  have hLM : L < M := by omega
  have hgap : M+1 ≤ L+(K+4)*Q := by
    simp only [Nat.add_mul,one_mul] at hbound ⊢
    omega
  have hgap8 : 8*(M-L) ≤ M := by
    have he := Nat.sub_add_cancel hLM.le
    nlinarith only [hMQ,hgap,he]
  have hm : 100 ≤ M := by nlinarith only [hMQ,hq,Nat.zero_le (K*Q)]
  have hdom : n < 2*L^2 := by
    have he := Nat.sub_add_cancel hLM.le
    have h5 : 5*(M+1) ≤ 6*L := by omega
    have hh := Nat.pow_le_pow_left h5 2
    nlinarith only [hh,hmhi]
  let R := n-L^2
  have hLn : L^2 ≤ n := (Nat.pow_le_pow_left hLM.le 2).trans hmlo
  have hR : R+L^2=n := Nat.sub_add_cancel hLn
  have hRM : M ≤ R := by
    have hl : L+1 ≤ M := hLM
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hl
    have hh : L^2+M ≤ M^2 := by rw [hv]; nlinarith only [Nat.zero_le (L*v),Nat.zero_le (v^2),Nat.zero_le L,Nat.zero_le v]
    omega
  have hRup : R ≤ 3*(K+4)*M*Q := by
    have he := Nat.sub_add_cancel hLM.le
    have hp : (M+1-L)*(M+1+L) ≤ ((K+4)*Q)*(3*M) := by
      apply Nat.mul_le_mul <;> omega
    have he' := Nat.sub_add_cancel (show L ≤ M+1 by omega)
    nlinarith only [hR,hmhi,hp,congrArg (fun x => x*(M+1+L)) he']
  let S := Nat.sqrt R
  have hS : S^2 ≤ R := Nat.sqrt_le' _
  have hSucc : R < (S+1)^2 := Nat.lt_succ_sqrt' _
  have hSl : 3*Q ≤ S := by
    apply Nat.le_sqrt'.2
    have h := (Nat.mul_le_mul_left (10000*(K+4)) hq2).trans hbig
    nlinarith only [h,hRM,Nat.zero_le (K*Q^2)]
  let B := below S Q b 1
  obtain ⟨hB,hBb⟩ := below_bounds (U:=S) (a:=b) (j:=1) hq (by omega)
  change B+1*Q=_ at hB
  have hsr := Nat.mod_lt S hq
  have hbr := Nat.mod_lt b hq
  have hsr' := Nat.mod_le S Q
  have hBpos : 0 < B := by omega
  have hBS : B ≤ S := by omega
  have hBd : S+1 ≤ B+2*Q := by omega
  have hBR : B^2 ≤ R := (Nat.pow_le_pow_left hBS 2).trans hS
  let D := R-B^2
  have hDB : D+B^2=R := Nat.sub_add_cancel hBR
  have hD : D ≤ 6*Q*S := by
    have hp : (S+1-B)*(S+1+B) ≤ (2*Q)*(3*S) := by
      apply Nat.mul_le_mul <;> omega
    have he := Nat.sub_add_cancel (show B ≤ S+1 by omega)
    nlinarith only [hDB,hSucc,hp,congrArg (fun x => x*(S+1+B)) he]
  have hSbound : 12*Q*S ≤ M := by
    have hsq' : (12*Q*S)^2 ≤ M^2 := by
      calc
        _ = (144*Q^2)*S^2 := by ring
        _ ≤ (144*Q^2)*(3*(K+4)*M*Q) := Nat.mul_le_mul_left _ (hS.trans hRup)
        _ = (432*(K+4)*Q^3)*M := by ring
        _ ≤ M*M := by
          apply Nat.mul_le_mul_right
          calc
            _ ≤ 10000*(K+4)*Q^3 := by gcongr; decide
            _ ≤ _ := hbig
        _ = _ := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1 hsq'
  have hDsmall : 2*D ≤ M := by nlinarith only [hD,hSbound]
  have hdvd : Q ∣ D := by
    have hh : L^2+B^2 ≡ n [MOD Q] := ((hLa.pow 2).add (hBb.pow 2)).trans hrep
    have he : n-(L^2+B^2)=D := by omega
    rw [← he]
    exact (Nat.modEq_iff_dvd' (by omega)).1 hh
  obtain ⟨c,hc⟩ := hdvd
  rw [mul_comm Q c] at hc
  refine ⟨⟨L,B,Q,c,hBpos,hq,hsq,by omega,by omega,by omega,?_⟩,rfl⟩
  exact top_gap hmlo hmhi (by omega) (hc ▸ hDsmall) hoff

/-- For every prescribed number of partitions, every sufficiently large
integer has that many different irreducible partitions into smaller squares. -/
theorem many_partitions (K n : ℕ)
    (hn : (16*(10000*(K+4)*(4000^4*16)^3+1))^8 ≤ n) : K ≤ partitionCount n := by
  classical
  let D := 10000*(K+4)
  let A := (16*(D*(4000^4*16)^3+1))^4
  have hn' : A^2 ≤ n := by simpa only [A,D,← pow_mul] using hn
  let M := Nat.sqrt n
  have hm : A ≤ M := Nat.le_sqrt'.2 hn'
  have hmlo : M^2 ≤ n := Nat.sqrt_le' _
  have hmhi : n < (M+1)^2 := Nat.lt_succ_sqrt' _
  have ht : n-M^2 ≤ 2*M := by nlinarith [Nat.sub_add_cancel hmlo]
  obtain ⟨j,x,hj,hx,hsize,hoff⟩ := pick_modulus D M (n-M^2) ht hm
  let Q := modulus j x
  have hQ : 0 < Q := by dsimp [Q,modulus,rootMod]; positivity
  have hsq : IsSquare Q := ⟨rootMod j x,by simp [Q,modulus,pow_two]⟩
  obtain ⟨a,b,hrep⟩ := mod_representation j x n
  have seeds (i : Fin K) := build_seed hmlo hmhi hQ hsq hrep hoff hsize i
  choose d hd using seeds
  choose p hp hmem hmax using fun i => (d i).realize
  let f (i : Fin K) : {p : Nat.Partition n // IsIrreducibleSquarePartition p} := ⟨p i,hp i⟩
  have hinj : Function.Injective f := by
    intro i k he
    have heq : p i=p k := congrArg Subtype.val he
    have hle : (d i).L^2 ≤ (d k).L^2 := hmax k _ (heq ▸ hmem i)
    have hge : (d k).L^2 ≤ (d i).L^2 := hmax i _ (heq.symm ▸ hmem k)
    have hroots : (d i).L=(d k).L := (Nat.pow_left_injective (by decide : 2 ≠ 0)) (le_antisymm hle hge)
    rw [hd i,hd k] at hroots
    have hQ3 : Q ≤ Q^3 := Nat.le_self_pow (by decide) _
    have hu := (Nat.mul_le_mul_left D hQ3).trans hsize
    have bound (l : Fin K) : (l.val+2)*Q ≤ M := by
      apply le_trans (Nat.mul_le_mul_right Q (show l.val+2 ≤ D by dsimp [D]; omega))
      exact hu
    have hi := (below_bounds (a:=a) hQ (bound i)).1
    have hk := (below_bounds (a:=a) hQ (bound k)).1
    have he' : (i.val+2)*Q=(k.val+2)*Q := by omega
    apply Fin.ext
    have := Nat.eq_of_mul_eq_mul_right hQ he'
    omega
  simpa only [Nat.card_fin, partitionCount] using Nat.card_le_card_of_injective f hinj

theorem tendsto_partitionCount : Filter.Tendsto partitionCount Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.2 fun K => ⟨_,many_partitions K⟩


end OMA.S_oeis_a109036.Proof

open OMA.S_oeis_a109036.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a109036.main := tendsto_partitionCount
