import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

/-- Each word prescribes a forbidden cyclic distance at every position.
Packings without close pairs respecting both endpoints have a strict gap.
A shared prescription gives the sharper one-third-radius bound. -/
def H1 : Prop :=
  ∀ m : ℕ, 137 ≤ m → ∀ B : Finset (Fin (3*m) → Fin 7),
    ∀ t : (Fin (3*m) → Fin 7) → Fin (3*m) → Bool,
    (let ok := fun (x y : Fin (3*m) → Fin 7) =>
       ∀ i, let f : Fin 7 := if t x i then 2 else 3
            x i-y i ≠ f ∧ x i-y i ≠ -f
     ∀ x∈B, ∀ y∈B, x≠y → ¬(ok x y ∧ ok y x ∧
       (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card ≤ m)) →
    (B.card : ℝ) ≤ 2 * (if ∀ x∈B, ∀ y∈B, t x = t y
                          then (400/123 : ℝ) else 1250/377)^(3*m)

/-- On the parent class of balanced, erasure-concentrated codes, bound the
checksum-zero codes where, outside a single exponentially small exceptional
set, every word has exponentially many close neighbours for every prescription. -/
def H2 : Prop :=
  ∃ b : ℝ, 0<b ∧ b<lovaszThetaOddCycle 7 ∧
    ∀ J : ℕ, ∃ j≥J, ∀ C : Finset (Fin (7*j.factorial) → Fin 7),
      (strongPow (cycleGraph 7) (7*j.factorial)).IsIndepSet (C:Set _) →
      (∀ x∈C, ∀ s, (univ.filter (fun i => x i=s)).card=j.factorial) →
      (∀ x∈C, ∑ i, x i = 0) →
      (let n := 7*j.factorial
       let dist := fun (x y : Fin (7*j.factorial) → Fin 7) =>
         (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card
       3^(n/2000)*(C.filter (fun x => (C.filter (fun y => dist x y ≤ n/200)).card
         ≤ 2^(n/2000))).card ≤ 2^(n/2000)*C.card) →
      (let n := 7*j.factorial
       let row := fun (x : Fin (7*j.factorial) → Fin 7) (t : Fin (7*j.factorial) → Bool) =>
         C.filter (fun y =>
           (∀ i, let f : Fin 7 := if t i then 2 else 3
                 x i-y i ≠ f ∧ x i-y i ≠ -f) ∧
           (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card ≤ n/3)
       2^(n/20000)*(C.filter (fun x => ∃ t, (row x t).card ≤ 2^(n/20000))).card ≤ C.card) →
      (C.card:ℝ) ≤ b^(7*j.factorial)

lemma checksum_balanced {n k : ℕ} (x : Fin n → Fin 7)
    (h : ∀ s, (univ.filter (fun i => x i=s)).card=k) : ∑ i,x i = 0 := by
  have eq : (∑ s : Fin 7, ∑ i : Fin n, if x i=s then s else 0) = ∑ i,x i := by
    rw [sum_comm]; simp
  rw [←eq]
  simp_rw [sum_ite, sum_const_zero, add_zero, sum_const, h]
  rw [←smul_sum, show (∑ s : Fin 7, s) = 0 by decide +kernel, smul_zero]

private lemma trial_below_theta : (3317/1000 : ℝ) < lovaszThetaOddCycle 7 := by
  let x := Real.pi / 7
  let c := Real.cos x
  have cp : 0<c := Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  have triple : Real.cos (3*x) = -Real.cos (2*(2*x)) := by
    rw [show 3*x=Real.pi-2*(2*x) by dsimp [x]; ring, Real.cos_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul, Real.cos_two_mul] at triple
  have product : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by dsimp [c]; linear_combination triple
  have cubic := (mul_eq_zero.mp product).resolve_left (by linarith)
  have lower := Real.cos_le_cos_of_nonneg_of_le_pi (x:=x) (y:=Real.pi/6)
    (by dsimp [x]; positivity) (by linarith [Real.pi_pos]) (by dsimp [x]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at lower
  change Real.sqrt 3/2 ≤ c at lower
  have lo : 4/5 ≤ c := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3), Real.sqrt_nonneg 3]
  have bound : (9009/10000 : ℝ) < c := by
    by_contra! bad
    have coeff : 0 ≤ 8*(c^2+c*(9009/10000)+(9009/10000)^2)-4*(c+9009/10000)-4 := by
      nlinarith only [sq_nonneg (c-4/5),lo]
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) coeff,cubic]
  change 3317/1000 < 7*c/(1+c)
  rw [lt_div_iff₀ (by linarith)]; linarith

private lemma reserve {n : ℕ} (divides : 20000 ∣ n) (large : 20000 ≤ n) :
    2*(4:ℝ)^(n/20000)*(1250/377:ℝ)^n ≤ (3317/1000:ℝ)^n := by
  obtain ⟨k,rfl⟩ := divides
  rw [Nat.mul_div_cancel_left _ (by decide : 0<20000)]
  have kp : 1≤k := by omega
  let r : ℝ := (3317/1000)/(1250/377)
  have block : 8 ≤ r^20000 :=
    (by norm_num [r] : (8:ℝ) ≤ 1+20000*(r-1)).trans
      (one_add_mul_sub_le_pow (by norm_num [r] : -1 ≤ r) 20000)
  have base : 2*(4:ℝ)^k ≤ 8^k := by
    rw [show (8:ℝ)=2*4 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right (by simpa using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) kp)) (by positivity)
  have ratio := base.trans (pow_le_pow_left₀ (by norm_num) block k)
  rw [←pow_mul] at ratio
  dsimp [r] at ratio
  rw [div_pow, le_div_iff₀ (by positivity)] at ratio
  exact ratio

private lemma adaptive_packing (packing : H1) {n : ℕ} (dv : 3∣n) (large : 411≤n)
    (B : Finset (Fin n → Fin 7)) (t : (Fin n → Fin 7) → Fin n → Bool)
    (sep : ∀ x∈B, ∀ y∈B, x≠y → ¬(
       (∀ i, let f : Fin 7 := if t x i then 2 else 3
             x i-y i ≠ f ∧ x i-y i ≠ -f) ∧
       (∀ i, let f : Fin 7 := if t y i then 2 else 3
             y i-x i ≠ f ∧ y i-x i ≠ -f) ∧
       (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card ≤ n/3)) :
    (B.card:ℝ) ≤ 2*(1250/377:ℝ)^n := by
  obtain ⟨m,rfl⟩ := dv
  rw [Nat.mul_div_cancel_left _ (by decide : 0<3)] at sep
  apply (packing m (by omega) B t sep).trans
  split_ifs
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
  · exact le_rfl

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R1.H2 := by
  rintro packing ⟨b,bp,bt,bound⟩
  let a : ℝ := 3317/1000
  have ap : 0<a := by norm_num [a]
  refine ⟨max a b,ap.trans_le (le_max_left _ _),max_lt trial_below_theta bt,?_⟩
  intro J
  obtain ⟨j,hj,restricted⟩ := bound (max J 20000)
  refine ⟨j,(le_max_left _ _).trans hj,?_⟩
  intro C independent balanced erasures
  let n := 7*j.factorial
  let T := 2^(n/20000)
  have late : 20000≤j := (le_max_right _ _).trans hj
  have divs (d : ℕ) (dp : 0<d) (dj : d≤j) : d∣n :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial dp dj) _
  have dv := divs 20000 (by decide) late
  have large : 20000≤n := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.factorial_pos _)) dv
  by_cases small : (C.card:ℝ) ≤ a^n
  · exact small.trans (pow_le_pow_left₀ ap.le (le_max_left _ _) _)
  let ok := fun (t : Fin n → Bool) (x y : Fin n → Fin 7) =>
    ∀ i, let f : Fin 7 := if t i then 2 else 3
         x i-y i ≠ f ∧ x i-y i ≠ -f
  let dist := fun (x y : Fin n → Fin 7) =>
    (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card
  let row := fun x t => C.filter (fun y => ok t x y ∧ dist x y ≤ n/3)
  let E := C.filter (fun x => ∃ t, (row x t).card ≤ T)
  let t := fun x => if h : ∃ p, (row x p).card ≤ T then Classical.choose h else fun _ => false
  let near := fun x y => ok (t x) x y ∧ ok (t y) y x ∧ dist x y ≤ n/3
  have diag (x) : near x x := by simp [near,ok,dist]; intro i; cases t x i <;> decide
  have sym {x y} (h : near x y) : near y x := by
    have e : dist y x = dist x y := by
      unfold dist; congr 1; ext i; simp only [mem_filter,mem_univ,true_and]; rw [ne_comm,adj_comm]
    exact ⟨h.2.1,h.1,e ▸ h.2.2⟩
  have degree (x) (hx : x∈E) : (C.filter (near x)).card ≤ T := by
    have good := (mem_filter.mp hx).2
    have price : (row x (t x)).card ≤ T := by simpa only [t,dif_pos good] using Classical.choose_spec good
    apply (card_le_card ?_).trans price
    exact fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1,(mem_filter.mp hy).2.2.2⟩
  obtain ⟨B,_,sep,count⟩ := OMA.R_itp_shannon_capacity_c7_R2_H1_R1.greedy_packing
    C near diag (fun h => sym h) T E (filter_subset _ _) degree
  have cap := adaptive_packing packing (divs 3 (by decide) (by omega)) (by omega) B t sep
  have countR : (E.card:ℝ) ≤ (T:ℝ)*B.card := by exact_mod_cast count
  have tight : T*E.card ≤ C.card := by
    have h : (T:ℝ)*E.card ≤ C.card := calc
      _ ≤ (T:ℝ)*((T:ℝ)*B.card) := mul_le_mul_of_nonneg_left countR (Nat.cast_nonneg _)
      _ ≤ (T:ℝ)*((T:ℝ)*(2*(1250/377:ℝ)^n)) := by gcongr
      _ = 2*(4:ℝ)^(n/20000)*(1250/377:ℝ)^n := by
        simp only [T,Nat.cast_pow,Nat.cast_ofNat]; rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; ring
      _ ≤ a^n := reserve dv large
      _ ≤ C.card := le_of_not_ge small
    exact_mod_cast h
  exact (restricted C independent balanced (fun x hx => checksum_balanced x (balanced x hx))
    erasures tight).trans (pow_le_pow_left₀ bp.le (le_max_right _ _) _)

end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1
