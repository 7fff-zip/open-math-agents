import OMAStatements.S_mo_442482
import Mathlib


namespace MO442482

open Matrix

section
variable {d : ℕ} (a b : Fin d → ℝ)

/-- moments m_k = sum_i b_i^2 a_i^k -/
noncomputable def mom (k : ℕ) : ℝ := ∑ i, b i * (a i ^ k * b i)

lemma mom_eq (k : ℕ) : b ⬝ᵥ (diagonal a ^ k *ᵥ b) = mom a b k := by
  simp [mom, diagonal_pow, dotProduct, mulVec_diagonal]

lemma mom_nonneg (ha : ∀ i, 0 < a i) (k : ℕ) : 0 ≤ mom a b k := by
  unfold mom
  refine Finset.sum_nonneg fun i _ => ?_
  have := pow_pos (ha i) k
  nlinarith [mul_self_nonneg (b i)]

lemma mom_zero_pos (hb : b ≠ 0) : 0 < mom a b 0 := by
  unfold mom
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  have hpos : 0 < b j * (a j ^ 0 * b j) := by
    simp only [pow_zero, one_mul]; exact mul_self_pos.mpr hj
  calc (0:ℝ) < b j * (a j ^ 0 * b j) := hpos
    _ ≤ ∑ i, b i * (a i ^ 0 * b i) :=
      Finset.single_le_sum (f := fun i => b i * (a i ^ 0 * b i))
        (fun i _ => by simp only [pow_zero, one_mul]; exact mul_self_nonneg _) (Finset.mem_univ j)

lemma mom_mul_le (ha : ∀ i, 0 < a i) (g h : ℕ) :
    mom a b g * mom a b h ≤ mom a b 0 * mom a b (g + h) := by
  have key : ∑ i, ∑ j, (b i * b i) * (b j * b j) * ((a i ^ g - a j ^ g) * (a i ^ h - a j ^ h)) =
      2 * (mom a b 0 * mom a b (g + h)) - 2 * (mom a b g * mom a b h) := by
    have e : ∀ i j, (b i * b i) * (b j * b j) * ((a i ^ g - a j ^ g) * (a i ^ h - a j ^ h)) =
        (b i * (a i ^ 0 * b i)) * (b j * (a j ^ (g + h) * b j))
        + (b i * (a i ^ (g + h) * b i)) * (b j * (a j ^ 0 * b j))
        - (b i * (a i ^ g * b i)) * (b j * (a j ^ h * b j))
        - (b i * (a i ^ h * b i)) * (b j * (a j ^ g * b j)) := by
      intro i j; rw [pow_add, pow_add]; ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    unfold mom; ring
  have hnn : 0 ≤ ∑ i, ∑ j, (b i * b i) * (b j * b j) * ((a i ^ g - a j ^ g) * (a i ^ h - a j ^ h)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    refine mul_nonneg (mul_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) ?_
    rcases le_total (a i) (a j) with hij | hij
    · have h1 : a i ^ g ≤ a j ^ g := pow_le_pow_left₀ (ha i).le hij g
      have h2 : a i ^ h ≤ a j ^ h := pow_le_pow_left₀ (ha i).le hij h
      nlinarith
    · have h1 : a j ^ g ≤ a i ^ g := pow_le_pow_left₀ (ha j).le hij g
      have h2 : a j ^ h ≤ a i ^ h := pow_le_pow_left₀ (ha j).le hij h
      nlinarith
  linarith

lemma mom_jensen (ha : ∀ i, 0 < a i) (n : ℕ) :
    mom a b 1 ^ n * mom a b 0 ≤ mom a b n * mom a b 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mom_mul_le a b ha 1 n
    have m1 := mom_nonneg a b ha 1
    have m0n := pow_nonneg (mom_nonneg a b ha 0) n
    calc mom a b 1 ^ (n + 1) * mom a b 0 = mom a b 1 * (mom a b 1 ^ n * mom a b 0) := by ring
      _ ≤ mom a b 1 * (mom a b n * mom a b 0 ^ n) := mul_le_mul_of_nonneg_left ih m1
      _ = (mom a b 1 * mom a b n) * mom a b 0 ^ n := by ring
      _ ≤ (mom a b 0 * mom a b (1 + n)) * mom a b 0 ^ n := mul_le_mul_of_nonneg_right h1 m0n
      _ = mom a b (n + 1) * mom a b 0 ^ (n + 1) := by rw [add_comm 1 n]; ring

/-- the trace value of a word with gap list -/
noncomputable def F (k : ℕ) : ℕ → List ℕ → ℝ
  | j, [] => mom a b (j + k)
  | j, g :: gs => mom a b j * F k g gs

lemma F_nonneg (ha : ∀ i, 0 < a i) (k : ℕ) : ∀ (gs : List ℕ) (j : ℕ), 0 ≤ F a b k j gs
  | [], j => mom_nonneg a b ha _
  | g :: gs, j => mul_nonneg (mom_nonneg a b ha _) (F_nonneg ha k gs g)

lemma F_upper (ha : ∀ i, 0 < a i) (k : ℕ) : ∀ (gs : List ℕ) (j : ℕ),
    mom a b 0 * F a b k j gs ≤ mom a b 0 ^ (gs.length + 1) * mom a b (j + gs.sum + k)
  | [], j => by simp [F]
  | g :: gs, j => by
    have ih := F_upper ha k gs g
    have h1 := mom_mul_le a b ha j (g + gs.sum + k)
    have mj := mom_nonneg a b ha j
    have m0p := pow_nonneg (mom_nonneg a b ha 0) (gs.length + 1)
    have e : j + (g :: gs).sum + k = j + (g + gs.sum + k) := by simp; ring
    rw [e]
    simp only [F, List.length_cons]
    calc mom a b 0 * (mom a b j * F a b k g gs) = mom a b j * (mom a b 0 * F a b k g gs) := by ring
      _ ≤ mom a b j * (mom a b 0 ^ (gs.length + 1) * mom a b (g + gs.sum + k)) :=
        mul_le_mul_of_nonneg_left ih mj
      _ = mom a b 0 ^ (gs.length + 1) * (mom a b j * mom a b (g + gs.sum + k)) := by ring
      _ ≤ mom a b 0 ^ (gs.length + 1) * (mom a b 0 * mom a b (j + (g + gs.sum + k))) :=
        mul_le_mul_of_nonneg_left h1 m0p
      _ = mom a b 0 ^ (gs.length + 1 + 1) * mom a b (j + (g + gs.sum + k)) := by ring

lemma F_lower (ha : ∀ i, 0 < a i) (k : ℕ) : ∀ (gs : List ℕ) (j : ℕ),
    mom a b 1 ^ (j + gs.sum + k) * mom a b 0 ^ (gs.length + 1) ≤
      F a b k j gs * mom a b 0 ^ (j + gs.sum + k)
  | [], j => by simpa [F] using mom_jensen a b ha (j + k)
  | g :: gs, j => by
    have ih := F_lower ha k gs g
    have hj := mom_jensen a b ha j
    have e : j + (g :: gs).sum + k = j + (g + gs.sum + k) := by simp; ring
    rw [e]
    simp only [F, List.length_cons]
    have A1 : 0 ≤ mom a b 1 ^ j * mom a b 0 :=
      mul_nonneg (pow_nonneg (mom_nonneg a b ha 1) _) (mom_nonneg a b ha 0)
    have A2 : 0 ≤ F a b k g gs * mom a b 0 ^ (g + gs.sum + k) :=
      mul_nonneg (F_nonneg a b ha k gs g) (pow_nonneg (mom_nonneg a b ha 0) _)
    have A3 : 0 ≤ mom a b j * mom a b 0 ^ j :=
      mul_nonneg (mom_nonneg a b ha j) (pow_nonneg (mom_nonneg a b ha 0) _)
    calc mom a b 1 ^ (j + (g + gs.sum + k)) * mom a b 0 ^ (gs.length + 1 + 1)
        = (mom a b 1 ^ j * mom a b 0) *
            (mom a b 1 ^ (g + gs.sum + k) * mom a b 0 ^ (gs.length + 1)) := by ring
      _ ≤ (mom a b j * mom a b 0 ^ j) * (F a b k g gs * mom a b 0 ^ (g + gs.sum + k)) :=
        mul_le_mul hj ih (mul_nonneg (pow_nonneg (mom_nonneg a b ha 1) _)
          (pow_nonneg (mom_nonneg a b ha 0) _)) A3
      _ = mom a b j * F a b k g gs * mom a b 0 ^ (j + (g + gs.sum + k)) := by ring

/-- the matrix of a letter: true is B, false is A -/
noncomputable def toMat (c : Bool) : Matrix (Fin d) (Fin d) ℝ := cond c (vecMulVec b b) (diagonal a)

noncomputable def P (w : List Bool) : Matrix (Fin d) (Fin d) ℝ := (w.map (toMat a b)).prod

def W : List ℕ → List Bool
  | [] => []
  | g :: gs => true :: (List.replicate g false ++ W gs)

lemma P_replicate (k : ℕ) : P a b (List.replicate k false) = diagonal a ^ k := by
  simp [P, toMat, List.map_replicate, List.prod_replicate]

lemma P_append (u v : List Bool) : P a b (u ++ v) = P a b u * P a b v := by
  simp [P, List.prod_append]

lemma P_W_cons (g : ℕ) (gs : List ℕ) :
    P a b (W (g :: gs)) = vecMulVec b b * (diagonal a ^ g * P a b (W gs)) := by
  simp only [W]
  rw [show (true :: (List.replicate g false ++ W gs)) = [true] ++ (List.replicate g false ++ W gs) from rfl,
    P_append, P_append, P_replicate]
  simp [P, toMat]

lemma row_lemma (k : ℕ) : ∀ (gs : List ℕ) (j : ℕ),
    b ⬝ᵥ ((diagonal a ^ j * P a b (W gs) * diagonal a ^ k) *ᵥ b) = F a b k j gs
  | [], j => by
    simp only [W, F]
    rw [show P a b [] = 1 from rfl, mul_one, ← pow_add, mom_eq]
  | g :: gs, j => by
    have ih := row_lemma k gs g
    simp only [F]
    rw [P_W_cons]
    have : diagonal a ^ j * (vecMulVec b b * (diagonal a ^ g * P a b (W gs))) * diagonal a ^ k
        = vecMulVec (diagonal a ^ j *ᵥ b) (b ᵥ* (diagonal a ^ g * P a b (W gs) * diagonal a ^ k)) := by
      rw [← mul_assoc, mul_vecMulVec, mul_assoc, vecMulVec_mul, mul_assoc]
    rw [this, vecMulVec_mulVec, ← dotProduct_mulVec, ih, op_smul_eq_smul,
      dotProduct_smul, mom_eq, smul_eq_mul, mul_comm]

lemma decomp : ∀ w : List Bool, ∃ k gs, w = List.replicate k false ++ W gs ∧
    w.length = k + gs.sum + gs.length ∧ (w.map fun c => if c then 1 else 0).sum = gs.length
  | [] => ⟨0, [], by simp [W]⟩
  | false :: w => by
    obtain ⟨k, gs, h1, h2, h3⟩ := decomp w
    refine ⟨k + 1, gs, ?_, ?_, ?_⟩
    · rw [h1, List.replicate_succ, List.cons_append]
    · simp [h2]; ring
    · simpa using h3
  | true :: w => by
    obtain ⟨k, gs, h1, h2, h3⟩ := decomp w
    refine ⟨0, k :: gs, ?_, ?_, ?_⟩
    · rw [h1]; simp [W]
    · simp [h2]; ring
    · simp [h3]; ring

lemma word_bounds (ha : ∀ i, 0 < a i) (hb : b ≠ 0) (n : ℕ) (w : List Bool)
    (hlen : w.length = 2 * (n + 1)) (hcnt : (w.map fun c => if c then 1 else 0).sum = n + 1) :
    mom a b 1 ^ (n + 1) ≤ (P a b w).trace ∧ (P a b w).trace ≤ mom a b 0 ^ n * mom a b (n + 1) := by
  obtain ⟨k, gs, rfl, h2, h3⟩ := decomp w
  have hgl : gs.length = n + 1 := h3 ▸ hcnt
  have hgs : k + gs.sum = n + 1 := by omega
  obtain ⟨g, gs', rfl⟩ : ∃ g gs', gs = g :: gs' := by
    cases gs with
    | nil => simp at hgl
    | cons g gs' => exact ⟨g, gs', rfl⟩
  have hl : gs'.length = n := by simp at hgl; omega
  have hs : g + gs'.sum + k = n + 1 := by simp at hgs; omega
  have htr : (P a b (List.replicate k false ++ W (g :: gs'))).trace = F a b k g gs' := by
    rw [P_append, P_replicate, P_W_cons, trace_mul_comm, mul_assoc, vecMulVec_mul,
      trace_vecMulVec, dotProduct_comm, ← dotProduct_mulVec, row_lemma a b k gs' g]
  rw [htr]
  have m0 := mom_zero_pos a b hb
  have up := F_upper a b ha k gs' g
  have lo := F_lower a b ha k gs' g
  rw [hs, hl] at up lo
  constructor
  · exact le_of_mul_le_mul_right lo (pow_pos m0 _)
  · have : mom a b 0 * F a b k g gs' ≤ mom a b 0 * (mom a b 0 ^ n * mom a b (n + 1)) := by
      calc _ ≤ _ := up
        _ = _ := by ring
    exact le_of_mul_le_mul_left this m0

lemma vmv_pow (u v : Fin d → ℝ) (n : ℕ) :
    vecMulVec u v ^ (n + 1) = (v ⬝ᵥ u) ^ n • vecMulVec u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, smul_mul_assoc, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul, pow_succ]

lemma trace_AB_pow (n : ℕ) :
    ((diagonal a * vecMulVec b b) ^ (n + 1)).trace = mom a b 1 ^ (n + 1) := by
  rw [mul_vecMulVec, vmv_pow, trace_smul, trace_vecMulVec, dotProduct_comm (diagonal a *ᵥ b) b,
    ← pow_one (diagonal a), mom_eq, smul_eq_mul, pow_succ]

lemma trace_AsBs (n : ℕ) :
    (diagonal a ^ (n + 1) * vecMulVec b b ^ (n + 1)).trace = mom a b 0 ^ n * mom a b (n + 1) := by
  rw [vmv_pow, mul_smul_comm, mul_vecMulVec, trace_smul, trace_vecMulVec,
    dotProduct_comm (diagonal a ^ (n + 1) *ᵥ b) b, mom_eq, smul_eq_mul]
  congr 2
  simp [mom, dotProduct]

lemma shuffled_eq (s : ℕ) (σ : Equiv.Perm (Fin (2 * s))) :
    OMA.S_mo_442482.shuffledTrace s (diagonal a) (vecMulVec b b) σ =
      (P a b (List.ofFn fun i : Fin (2 * s) => decide (s ≤ (σ i : ℕ)))).trace := by
  unfold OMA.S_mo_442482.shuffledTrace P
  congr 2
  rw [List.map_ofFn]
  congr 1
  funext i
  by_cases h : (σ i : ℕ) < s
  · simp [toMat, h, Nat.not_le.mpr h]
  · simp [toMat, h, Nat.le_of_not_lt h]

lemma count_ofFn (s : ℕ) (σ : Equiv.Perm (Fin (2 * s))) :
    ((List.ofFn fun i : Fin (2 * s) => decide (s ≤ (σ i : ℕ))).map fun c => if c then 1 else 0).sum
      = s := by
  rw [List.map_ofFn, List.sum_ofFn]
  have : ∑ i : Fin (2 * s), (fun j : Fin (2 * s) => if s ≤ (j : ℕ) then 1 else 0) (σ i) = s := by
    rw [Equiv.sum_comp σ (fun j : Fin (2 * s) => if s ≤ (j : ℕ) then 1 else 0),
      Fin.sum_univ_eq_sum_range (fun j => if s ≤ j then 1 else 0) (2 * s), Finset.sum_boole]
    have : (Finset.range (2 * s)).filter (fun j => s ≤ j) = Finset.Ico s (2 * s) := by
      ext j; simp; omega
    rw [this]; simp; omega
  simpa using this

end

end MO442482

theorem OMA.solution : type_of% @OMA.S_mo_442482.main := by
  intro d s a b ha hb
  rcases s with _ | n
  · simp [OMA.S_mo_442482.shuffleMean, OMA.S_mo_442482.shuffledTrace]
  · have hb' : ∀ σ : Equiv.Perm (Fin (2 * (n + 1))),
        MO442482.mom a b 1 ^ (n + 1) ≤
          OMA.S_mo_442482.shuffledTrace (n + 1) (Matrix.diagonal a) (Matrix.vecMulVec b b) σ ∧
        OMA.S_mo_442482.shuffledTrace (n + 1) (Matrix.diagonal a) (Matrix.vecMulVec b b) σ ≤
          MO442482.mom a b 0 ^ n * MO442482.mom a b (n + 1) := by
      intro σ
      rw [MO442482.shuffled_eq]
      exact MO442482.word_bounds a b ha hb n _ (by simp; omega) (MO442482.count_ofFn (n + 1) σ)
    have hc : (0 : ℝ) < (Nat.factorial (2 * (n + 1)) : ℝ) := by positivity
    have hcard : (Finset.univ : Finset (Equiv.Perm (Fin (2 * (n + 1))))).card =
        Nat.factorial (2 * (n + 1)) := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [MO442482.trace_AB_pow, MO442482.trace_AsBs]
    unfold OMA.S_mo_442482.shuffleMean
    constructor
    · rw [le_div_iff₀ hc]
      have := Finset.card_nsmul_le_sum Finset.univ _ _ (fun σ _ => (hb' σ).1)
      rw [hcard, nsmul_eq_mul] at this
      linarith
    · rw [div_le_iff₀ hc]
      have := Finset.sum_le_card_nsmul Finset.univ _ _ (fun σ _ => (hb' σ).2)
      rw [hcard, nsmul_eq_mul] at this
      linarith
