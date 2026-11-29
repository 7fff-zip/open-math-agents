import OMAStatements.S_oeis_a385330
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Mathlib.NumberTheory.Padics.PadicNorm

/-! # Regular rational grids and the rotating-marker construction

Coordinates are measured in turns on the rational line. Translating a
whole grid by an integer leaves its set of points unchanged.
-/

namespace Conjectures.RotatingStars

export OMA.S_oeis_a385330 (Star onGrid lastPoint nextOn nextPoint Scene step stage)

theorem order_at (n : ℕ) : (stage n).current.order=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (·+1) ih

theorem on_last (s : Star) : onGrid s (lastPoint s) := ⟨-1,by simp [lastPoint,sub_eq_add_neg,div_eq_mul_inv]⟩

theorem next_on (s : Star) (t : ℚ) : onGrid s (nextOn s t) :=
  ⟨⌊(t-s.phase)*s.order⌋+1,by simp [nextOn]⟩

theorem next_gt (s : Star) (t : ℚ) (h : 0 < s.order) : t < nextOn s t := by
  have hp : (0:ℚ)<s.order := by exact_mod_cast h
  have lt:=Int.lt_floor_add_one ((t-s.phase)*s.order)
  unfold nextOn
  apply (sub_lt_iff_lt_add').mp
  exact (lt_div_iff₀ hp).mpr lt

theorem next_min (s : Star) {t q : ℚ} (h : 0 < s.order) (ht : t < q) (hq : onGrid s q) :
    nextOn s t ≤ q := by
  obtain ⟨j,rfl⟩:=hq
  have hp : (0:ℚ)<s.order := by exact_mod_cast h
  have lt : (t-s.phase)*s.order < j := (lt_div_iff₀ hp).mp (by linarith)
  have hfloor : ⌊(t-s.phase)*s.order⌋+1 ≤ j := by
    have := Int.floor_lt.mpr lt
    omega
  unfold nextOn
  gcongr
  exact_mod_cast hfloor

theorem next_current_le (c : Star) (xs : List Star) (t : ℚ) :
    nextPoint c xs t ≤ nextOn c t := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact (min_le_right _ _).trans ih

theorem next_old_le (c z : Star) (xs : List Star) (t : ℚ) (hz : z∈xs) :
    nextPoint c xs t ≤ nextOn z t := by
  induction xs with
  | nil => cases hz
  | cons x xs ih =>
    rcases List.mem_cons.mp hz with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem next_mem (c : Star) (xs : List Star) (t : ℚ) :
    ∃ z∈c::xs,nextPoint c xs t=nextOn z t := by
  induction xs with
  | nil => exact ⟨c,by simp,rfl⟩
  | cons x xs ih =>
    rcases le_total (nextOn x t) (nextPoint c xs t) with h|h
    · exact ⟨x,by simp,min_eq_left h⟩
    · obtain ⟨z,hz,e⟩:=ih
      exact ⟨z,by simp only [List.mem_cons] at *;tauto,(min_eq_right h).trans e⟩

theorem positive_orders (n : ℕ) : ∀ z∈(stage n).current::(stage n).older, 0 < z.order := by
  induction n with
  | zero => intro z hz;simp [stage] at hz;subst z;decide
  | succ n ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · rw [order_at];omega
    · exact ih _ h

theorem advance (n : ℕ) :
    let c:=(stage n).current
    let u:=nextPoint c (stage n).older (lastPoint c)
    lastPoint c < u ∧ u ≤ c.phase := by
  dsimp only
  let c:=(stage n).current
  have pos : 0 < c.order := by dsimp [c];rw [order_at];omega
  have hp : (0:ℚ)<c.order := by exact_mod_cast pos
  constructor
  · obtain ⟨z,hz,e⟩:=next_mem c (stage n).older (lastPoint c)
    rw [e]
    exact next_gt _ _ (positive_orders _ _ hz)
  · apply (next_current_le c _ _).trans
    apply next_min _ pos (by change c.phase-1/c.order < c.phase;linarith [one_div_pos.mpr hp])
    exact ⟨0,by simp [c]⟩

theorem previous_between (n : ℕ) (hn : 1 ≤ n) :
    lastPoint (stage (n+1)).current < lastPoint (stage n).current ∧
      lastPoint (stage n).current < (stage (n+1)).current.phase := by
  let c:=(stage n).current
  let l:=lastPoint c
  let u:=nextPoint c (stage n).older l
  have h : l < u ∧ u ≤ c.phase := advance n
  have hn' : (1:ℚ)<c.order := by dsimp [c];rw [order_at];exact_mod_cast (by omega : 1 < n+1)
  have gap : u-l ≤ 1/c.order := by dsimp [l,lastPoint];linarith [h.2]
  have sep : 1/(c.order:ℚ) < 2/(c.order+1) := by
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  change (l+u)/2-1/((c.order+1:ℕ):ℚ)<l ∧ l<(l+u)/2
  push_cast
  constructor <;> linarith [h.1,show 2/(c.order+1)=2*(1/(c.order+1:ℚ)) by ring]

end Conjectures.RotatingStars

/-! # The exact power of two in the denominators of rotating stars -/

namespace Conjectures.RotatingStars

theorem fraction_norm (j : ℤ) (m : ℕ) (hm : 0 < m) : padicNorm 2 ((j:ℚ)/m) ≤ m := by
  have h : (m:ℚ)≠0 := by exact_mod_cast hm.ne'
  have nrm : (padicNorm 2 (m:ℚ))⁻¹=(2:ℚ)^(padicValNat 2 m) := by
    rw [padicNorm.eq_zpow_of_nonzero h,← padicValRat_of_nat]
    simp
  rw [padicNorm.div,div_eq_mul_inv,nrm]
  have bound : 2^padicValNat 2 m ≤ m := Nat.le_of_dvd hm pow_padicValNat_dvd
  calc
    _ ≤ 1*(2:ℚ)^padicValNat 2 m := mul_le_mul_of_nonneg_right (padicNorm.of_int j) (by positivity)
    _ ≤ _ := by simpa only [one_mul] using (show (2:ℚ)^padicValNat 2 m ≤ m by exact_mod_cast bound)

theorem grid_level {s : Star} {e : ℕ} (pos : 0 < s.order) (ord : s.order < 2^e)
    (phase : padicNorm 2 s.phase=(2:ℚ)^e) {q : ℚ} (mem : onGrid s q) :
    padicNorm 2 q=(2:ℚ)^e := by
  obtain ⟨j,rfl⟩:=mem
  have lt : padicNorm 2 ((j:ℚ)/s.order) < (2:ℚ)^e :=
    (fraction_norm j _ pos).trans_lt (by exact_mod_cast ord)
  rw [padicNorm.add_eq_max_of_ne (by rw [phase];exact lt.ne'),phase,max_eq_left lt.le]

theorem order_lt_power (t : ℕ) (h : 2 ≤ t) : t+1 < 2^t := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le h
  clear h
  induction r with
  | zero => decide
  | succ r ih => change (2+r)+1+1 < 2^((2+r)+1);rw [pow_succ];omega

theorem neighbor_old (t : ℕ) (ht : 1 ≤ t) :
    let s:=stage (t+1)
    let u:=nextPoint s.current s.older (lastPoint s.current)
    ∃ z∈s.older, onGrid z u := by
  let s:=stage (t+1)
  let l:=lastPoint s.current
  let u:=nextPoint s.current s.older l
  let p:=(stage t).current
  have between := previous_between t ht
  have posp : 0 < p.order := by dsimp [p];rw [order_at];omega
  have pos : (0:ℚ)<s.current.order := by dsimp [s];rw [order_at];positivity
  have less : u < s.current.phase := by
    have le:=next_old_le s.current p s.older l (by exact List.mem_cons_self)
    exact lt_of_le_of_lt (le.trans (next_min _ posp between.1 (on_last _))) between.2
  have gt : l < u := (advance (t+1)).1
  obtain ⟨z,hz,e⟩:=next_mem s.current s.older l
  rcases List.mem_cons.mp hz with eq|mem
  · subst z
    have hit : onGrid s.current u := by change onGrid _ (nextPoint _ _ _);rw [e];exact next_on _ _
    obtain ⟨j,hj⟩:=hit
    have a : -1 < (j:ℚ) := by
      unfold l lastPoint at gt
      rw [hj] at gt
      have frac : (-1:ℚ)/s.current.order < j/s.current.order := by rw [neg_div];linarith
      exact (div_lt_div_iff_of_pos_right pos).mp frac
    have b : (j:ℚ)<0 := by
      rw [hj] at less
      have frac : (j:ℚ)/s.current.order < 0 := by linarith
      exact (div_neg_iff.mp frac).resolve_left (by intro h;linarith [h.2]) |>.1
    exfalso
    have aa : (-1:ℤ)<j := by exact_mod_cast a
    have bb : j<0 := by exact_mod_cast b
    omega
  · refine ⟨z,mem,?_⟩
    change onGrid z (nextPoint _ _ _)
    rw [e];exact next_on _ _

end Conjectures.RotatingStars

/-! # Separation of all stars from the third revolution onward -/

namespace Conjectures.RotatingStars

private theorem norm_two : padicNorm 2 (2:ℚ)=1/2 := by
  simpa using padicNorm.padicNorm_p (p:=2) (by decide)

private theorem norm_three : padicNorm 2 (3:ℚ)=1 := by
  exact (padicNorm.nat_eq_one_iff (p:=2) 3).mpr (by decide)

theorem levels (t : ℕ) :
    (∀ q, onGrid (stage t).current q → padicNorm 2 q ≤ (2:ℚ)^t) ∧
    (∀ z∈(stage t).older, ∀ q, onGrid z q → padicNorm 2 q < (2:ℚ)^t) ∧
    (2 ≤ t → ∀ q, onGrid (stage t).current q → padicNorm 2 q=(2:ℚ)^t) := by
  induction t with
  | zero =>
    refine ⟨?_,by simp [stage],by omega⟩
    intro q h
    obtain ⟨j,hj⟩:=h
    simpa [stage] using (hj ▸ (show padicNorm 2 ((stage 0).current.phase+(j:ℚ)/(stage 0).current.order) ≤ (2:ℚ)^0 by
      simpa [stage] using (padicNorm.of_int (p:=2) j)))
  | succ t ih =>
    obtain ⟨weak,old,strong⟩:=ih
    have old' : ∀ z∈(stage (t+1)).older, ∀ q,onGrid z q → padicNorm 2 q < (2:ℚ)^(t+1) := by
      intro z hz q hq
      have stepup : (2:ℚ)^t < (2:ℚ)^(t+1) := by
        rw [pow_succ]
        have pos : (0:ℚ)<2^t := by positivity
        linarith
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (weak _ hq).trans_lt stepup
      · exact (old _ hz _ hq).trans stepup
    rcases t with _|t
    · refine ⟨?_,old',by omega⟩
      intro q hq
      obtain ⟨j,hj⟩:=hq
      rw [hj]
      have ph : (stage 1).current.phase= -1/2 := by norm_num [stage,step,lastPoint,nextPoint,nextOn]
      have sz : (stage 1).current.order=2 := rfl
      rw [ph,sz]
      apply padicNorm.nonarchimedean.trans
      apply max_le
      · simpa only [Int.cast_neg,Int.cast_one,Nat.cast_ofNat,Nat.zero_add,pow_one] using fraction_norm (-1) 2 (by decide)
      · simpa using fraction_norm j 2 (by decide)
    · have exactNew : ∀ q, onGrid (stage (t+1+1)).current q →
          padicNorm 2 q=(2:ℚ)^(t+1+1) := by
        apply fun q h => grid_level (by rw [order_at];omega)
          (by rw [order_at];apply order_lt_power;omega) ?_ h
        cases t with
        | zero =>
          have ph : (stage 2).current.phase= -3/4 := by norm_num [stage,step,lastPoint,nextPoint,nextOn, min_def]
          rw [ph,show (4:ℚ)=2*2 by norm_num,padicNorm.div,padicNorm.neg,
            padicNorm.mul,norm_three,norm_two]
          norm_num
        | succ t =>
          let s:=stage (t+1+1)
          let l:=lastPoint s.current
          let u:=nextPoint s.current s.older l
          have hl : padicNorm 2 l=(2:ℚ)^(t+1+1) := strong (by omega) _ (on_last _)
          obtain ⟨z,hz,hit⟩:=neighbor_old (t+1) (by omega)
          have hu : padicNorm 2 u < (2:ℚ)^(t+1+1) := old z hz _ hit
          change padicNorm 2 ((l+u)/2)=_
          rw [padicNorm.div,padicNorm.add_eq_max_of_ne (by rw [hl];exact hu.ne'),
            hl,max_eq_left hu.le,norm_two,pow_succ _ (t+1+1)]
          ring
      exact ⟨fun q h => (exactNew q h).le,old',fun _ => exactNew⟩

theorem prior_mem (i j : ℕ) (lt : i < j) : (stage i).current∈(stage j).older := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|rfl
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons_self

end Conjectures.RotatingStars

/-! # A385330. The unique collision in the rotating-star construction

The first and second stars meet exactly at integer turns. For every
other pair of distinct revolutions, their grids are disjoint.
-/

namespace Conjectures.RotatingStars

theorem no_replacement (i j : ℕ) (lt : i < j) (q : ℚ) :
    (onGrid (stage i).current q ∧ onGrid (stage j).current q) ↔
      i=0 ∧ j=1 ∧ ∃ k : ℤ,q=k := by
  constructor
  · rintro ⟨old,new⟩
    by_cases h : 2 ≤ j
    · have lo:=(levels j).2.1 _ (prior_mem i j lt) _ old
      have hi:=(levels j).2.2 h _ new
      linarith
    · have i0 : i=0 := by omega
      have j1 : j=1 := by omega
      subst i j
      obtain ⟨k,hk⟩:=old
      exact ⟨rfl,rfl,k,by simpa [stage] using hk⟩
  · rintro ⟨rfl,rfl,k,rfl⟩
    constructor
    · exact ⟨k,by simp [stage]⟩
    · refine ⟨2*k+1,?_⟩
      have ph : (stage 1).current.phase= -1/2 := by norm_num [stage,step,lastPoint,nextPoint,nextOn]
      rw [ph,order_at]
      push_cast
      ring

end Conjectures.RotatingStars

theorem OMA.solution : type_of% @OMA.S_oeis_a385330.main := Conjectures.RotatingStars.no_replacement
