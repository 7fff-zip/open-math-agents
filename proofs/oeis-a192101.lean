import OMAStatements.S_oeis_a192101

/-!
Frank Ruskey, OEIS A192101 (2011), asked whether the first occurrences of
signed almost-binary cost levels have bounded additive error about 4^n/3.
Chandran, Das and Ruskey (arXiv:1210.0405) studied the signed cost. Hrubeš
and Yehudayoff (ICALP 2016, p. 89:8, DOI 10.4230/LIPIcs.ICALP.2016.89)
announced a logarithmic deficit at alternating centers. Their signed-length
comparison and the one-step Lipschitz bound imply the qualitative negative
answer. Here an explicit subsequence gives a linear normalized error with
limsup at least 1/8. The proof is independent of both literature bounds.
-/
namespace AlmostBinary
open OMA.S_oeis_a192101 Filter

private def Short (x : ℤ) (budget : ℕ) : Prop := ∃ j ≤ budget, Rep x j

private theorem zero_short : Short 0 0 := by
  exact ⟨0,le_rfl,Fin.elim0,Fin.elim0,(fun i => i.elim0),by simp⟩

private theorem one_term (j : ℕ) : Short ((2:ℤ)^(j+1)-1) 1 := by
  exact ⟨1,le_rfl,fun _ => j,fun _ => 1,fun _ => Or.inl rfl,by simp⟩

private theorem shorter {x : ℤ} {a b : ℕ} (h : Short x a) (he : a ≤ b) : Short x b := by
  obtain ⟨j,hj,H⟩ := h
  exact ⟨j,hj.trans he,H⟩

private theorem add_short {x y : ℤ} {a b : ℕ} (hx : Short x a) (hy : Short y b) :
    Short (x+y) (a+b) := by
  obtain ⟨j,hj,k,s,hs,hx⟩ := hx
  obtain ⟨l,hl,k',s',hs',hy⟩ := hy
  refine ⟨j+l,Nat.add_le_add hj hl,Fin.append k k',Fin.append s s',?_,?_⟩
  · exact Fin.addCases (fun i => by simpa using hs i) (fun i => by simpa using hs' i)
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,hx,hy]

private theorem neg_short {x : ℤ} {a : ℕ} (hx : Short x a) : Short (-x) a := by
  obtain ⟨j,hj,k,s,hs,he⟩ := hx
  refine ⟨j,hj,k,fun i => -s i,?_,?_⟩
  · intro i; rcases hs i with h|h <;> simp [h]
  · simp only [neg_mul,Finset.sum_neg_distrib,he]

private def T : ℕ → ℕ
  | 0 => 0
  | n+1 => T n + 4^n

theorem centered (n : ℕ) : 3*T n+1=4^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [T,pow_succ]; omega

theorem self_le_t (n : ℕ) : n ≤ T n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [T]
    have hp : 0 < 4^n := by positivity
    omega

theorem min_at_first {n : ℕ} (h : 0 < a n) : minTerms (a n) = n := by
  let S := {i : ℕ | 0 < i ∧ minTerms i=n}
  by_cases hs : S.Nonempty
  · exact (Nat.sInf_mem hs).2
  · have hz : S=∅ := Set.not_nonempty_iff_eq_empty.mp hs
    change 0 < sInf S at h
    simp [hz] at h

private theorem expand (s R : ℕ) (H : ∀ t : ℤ, t.natAbs ≤ R → Short t s) (k : ℕ)
    (gaps : ∀ j < k, 2^j ≤ 2*R+1) (x : ℕ) (hx : x ≤ R+(2^k-1)) : Short x (s+1) := by
  induction k with
  | zero =>
    simp only [pow_zero,Nat.sub_self,add_zero] at hx
    exact shorter (H x hx) (by omega)
  | succ k ih =>
    by_cases h : x ≤ R+(2^k-1)
    · exact ih (fun j hj => gaps j (by omega)) h
    · have hg := gaps k (by omega)
      have hpow : 0<2^k := by positivity
      have hlarge : x ≤ R+(2^k*2-1) := by simpa only [pow_succ] using hx
      let d := (x:ℤ) - ((2:ℤ)^(k+1)-1)
      have hpow' : ((2^k:ℕ):ℤ) = (2:ℤ)^k := by norm_num
      have hd : d.natAbs ≤ R := by dsimp [d]; rw [pow_succ]; omega
      have he : ((2:ℤ)^(k+1)-1) + d = x := by dsimp [d]; ring
      rw [← he]
      exact shorter (add_short (one_term k) (H d hd)) (by omega)

private def radius (s : ℕ) := T s+1-s

private theorem nat_radius_short (s : ℕ) (hs : 0 < s) (x : ℕ) (hx : x ≤ radius s) : Short x s := by
  induction s generalizing x with
  | zero => omega
  | succ s ih =>
    cases s with
    | zero =>
      have hv : radius 1 = 1 := by decide
      rw [hv] at hx
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx with rfl | rfl
      · exact shorter zero_short (by decide)
      · simpa using one_term 0
    | succ j =>
      let s := j+1
      have cover (t : ℤ) (ht : t.natAbs ≤ radius s) : Short t s := by
        cases t with
        | ofNat a => exact ih (by omega) a ht
        | negSucc a => exact neg_short (ih (by omega) (a+1) ht)
      apply expand s (radius s) cover (2*s)
      · intro k hk
        have h1 : k ≤ 2*j+1 := by dsimp [s] at hk; omega
        have h2 : 2^k ≤ 2^(2*j+1) := Nat.pow_le_pow_right (by decide) h1
        have h3 : 2^(2*j+1) = 2*(4^j) := by rw [pow_succ, pow_mul]; ring
        have hh := self_le_t j
        change 2^k ≤ 2*(T (j+1)+1-(j+1))+1
        rw [T]
        omega
      · have hT := self_le_t s
        have hh : 2^(2*s) = 4^s := by rw [pow_mul]; rfl
        rw [hh]
        change x ≤ T s+1-s+(4^s-1)
        change x ≤ T (s+1)+1-(s+1) at hx
        rw [T] at hx
        have hp : 0 < 4^s := by positivity
        omega

theorem signed_radius (s : ℕ) (hs : 0 < s) (t : ℤ) (ht : t.natAbs ≤ radius s) :
    Short t s := by
  cases t with
  | ofNat a => exact nat_radius_short s hs a ht
  | negSucc a => exact neg_short (nat_radius_short s hs (a+1) ht)

private def sharpIndex (s : ℕ) := s+2+2*T (s+1)

private theorem center_short (s : ℕ) : Short (T (sharpIndex s):ℤ) (2*T (s+1)+1) := by
  let r := s+2
  have upper (k : ℕ) : Short ((T (r+k):ℤ) - T r - k) k := by
    induction k with
    | zero => simpa using zero_short
    | succ k ih =>
      have hpow : (4:ℤ)^(r+k)=(2:ℤ)^(2*(r+k)-1+1) := by
        rw [show (4:ℤ)=2^2 by decide,←pow_mul]; congr 1; dsimp [r]; omega
      have hterm := one_term (2*(r+k)-1)
      rw [← hpow] at hterm
      have he : (T (r+(k+1)):ℤ)-T r-(k+1) =
          ((T (r+k):ℤ)-T r-k)+((4:ℤ)^(r+k)-1) := by
        rw [show r+(k+1)=(r+k)+1 by omega,T,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]; ring
      simpa only [Nat.cast_add,Nat.cast_one,he] using add_short ih hterm
  have hbase := one_term (2*(s+1))
  have hb : (2:ℤ)^(2*(s+1)+1) = 2*(4:ℤ)^(s+1) := by rw [pow_succ, pow_mul]; ring
  rw [hb] at hbase
  have hu := add_short (upper (2*T (s+1))) hbase
  have hc : 3*(T (s+1):ℤ)+1=(4:ℤ)^(s+1) := by exact_mod_cast centered (s+1)
  convert hu using 1
  change (T (s+2+2*T (s+1)):ℤ) = (T (s+2+2*T (s+1)):ℤ) - (T (s+2):ℤ) - _ + _
  have te : T (s+2) = T (s+1)+4^(s+1) := rfl
  rw [te,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  push_cast
  linarith

theorem sharp_hole (s : ℕ) (hs : 0 < s) (m : ℕ)
    (hm : ((m:ℤ)-T (sharpIndex s)).natAbs ≤ radius s) : minTerms m < sharpIndex s := by
  obtain ⟨j,hj,hr⟩ := add_short (center_short s) (signed_radius s hs _ hm)
  have hrep : Rep (m:ℤ) j := by simpa using hr
  have hmin : minTerms m ≤ j := Nat.sInf_le (s:={i | Rep (m:ℤ) i}) hrep
  unfold sharpIndex
  omega

private theorem index_eq (s : ℕ) : sharpIndex s = s+4+8*T s := by
  dsimp [sharpIndex]; rw [T]; have h := centered s; omega

theorem linear_deviation (s : ℕ) (hs : 0 < s) :
    (sharpIndex s:ℝ) ≤ 8*|(a (sharpIndex s):ℝ)-4^(sharpIndex s)/3|+9*s := by
  let N := sharpIndex s
  have hN := index_eq s
  have ht : s ≤ T s := self_le_t s
  have hR : radius s+s = T s+1 := by unfold radius; omega
  have hmag : radius s < ((a N:ℤ)-T N).natAbs := by
    by_contra! h
    by_cases hz : 0 < a N
    · exact (min_at_first hz).not_lt (sharp_hole s hs (a N) h)
    · have ha : a N=0 := by omega
      have hi : radius s < N := by dsimp [N]; omega
      have hh := self_le_t N
      rw [ha] at h
      simp at h
      omega
  have hc : 3*(T N:ℝ)+1=4^N := by exact_mod_cast centered N
  have hr : (radius s:ℝ)+(s:ℝ)=(T s:ℝ)+1 := by exact_mod_cast hR
  have hi : (N:ℝ)=(s:ℝ)+4+8*(T s:ℝ) := by exact_mod_cast hN
  change (N:ℝ) ≤ 8*|(a N:ℝ)-4^N/3|+9*s
  by_cases h : (T N:ℤ) ≤ a N
  · have hu : (radius s:ℤ)+1 ≤ (a N:ℤ)-T N := by omega
    have he : (radius s:ℝ)+1 ≤ (a N:ℝ)-T N := by exact_mod_cast hu
    have hpos := le_abs_self ((a N:ℝ)-4^N/3)
    linarith
  · have hu : (radius s:ℤ)+1 ≤ (T N:ℤ)-a N := by omega
    have he : (radius s:ℝ)+1 ≤ (T N:ℝ)-a N := by exact_mod_cast hu
    have hneg := neg_le_abs ((a N:ℝ)-4^N/3)
    linarith

/-- The normalized absolute error reaches every constant below 1/8 infinitely often. -/
theorem frequently_linear (c : ℝ) (hc : c < 1/8) :
    ∃ᶠ n : ℕ in atTop, c*(n:ℝ) ≤ |(a n:ℝ)-4^n/3| := by
  have hlim : Tendsto (fun s : ℕ => (s:ℝ)/(4:ℝ)^s) atTop (nhds 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ)<4)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hlim.eventually_lt_const
    (by linarith : (0:ℝ) < (1-8*c)/9))
  apply frequently_atTop.2
  intro b
  let s := max b k + 1
  let N := sharpIndex s
  have h := hk s (by dsimp [s]; omega)
  have hi : 4^s ≤ N := by
    dsimp [N]; rw [index_eq]; have := centered s; omega
  have hbase : 0 < (4:ℝ)^s := by positivity
  change (s:ℝ)/(4:ℝ)^s < _ at h
  have hmul := (div_lt_iff₀ hbase).mp h
  have hi' : (4:ℝ)^s ≤ (N:ℝ) := by exact_mod_cast hi
  have hl := mul_le_mul_of_nonneg_left hi' (by linarith : (0:ℝ) ≤ (1-8*c)/9)
  have hd := linear_deviation s (by dsimp [s]; omega)
  change (N:ℝ) ≤ _ at hd
  refine ⟨N, ?_, ?_⟩
  · dsimp [N]; rw [index_eq]; dsimp [s]; omega
  · change c*N ≤ |(a (sharpIndex s):ℝ)-4^(sharpIndex s)/3|
    linarith


end AlmostBinary

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192101.main) := by
  intro h
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨n₀,hn₀⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨k,hk⟩ := exists_nat_gt (16*C)
  obtain ⟨n,hn,he⟩ := Filter.frequently_atTop.1
    (AlmostBinary.frequently_linear (1/16) (by norm_num)) (max n₀ k)
  have hmax := hn₀ n (le_trans (le_max_left _ _) hn)
  simp only [Real.norm_eq_abs,abs_one,mul_one] at hmax
  have hkn : (k:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_right _ _) hn)
  linarith
