import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R2

open Finset
namespace W

variable {p : ℕ} [Fact p.Prime]

def d1 (g : ZMod p → ℝ) (h x : ZMod p) : ℝ := g x * g (x + h)
def d2 (g : ZMod p → ℝ) (a b x : ZMod p) : ℝ := d1 g a x * d1 g a (x + b)
def Cb (f : ZMod p → ℝ) (y a b c : ZMod p) : ℝ :=
  f y * f (y + a) * f (y + b) * f (y + a + b) *
    f (y + c) * f (y + a + c) * f (y + b + c) * f (y + a + b + c)

lemma cw (g S : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    (∑ x, g x * S x) ^ 2 ≤ (p : ℝ) * ∑ x, S x ^ 2 := by
  refine (sum_mul_sq_le_sq_mul_sq _ g S).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  calc ∑ x, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
        sum_le_sum fun x _ => by have := abs_le.mp (hg x); nlinarith
    _ = p := by simp [ZMod.card]

lemma si (g : ZMod p → ℝ) (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, ∑ d, g (x + a * d) * R x d = ∑ x, g x * ∑ d, R (x - a * d) d := by
  rw [sum_comm]
  have hd (d : ZMod p) : ∑ x, g (x + a * d) * R x d = ∑ x, g x * R (x - a * d) d := by
    rw [← Equiv.sum_comp (Equiv.addRight (a * d)) (fun x => g x * R (x - a * d) d)]; simp
  simp_rw [hd]; rw [sum_comm]; simp_rw [← mul_sum]

lemma ex (a : ZMod p) (R : ZMod p → ZMod p → ℝ) :
    ∑ x, (∑ d, R (x - a * d) d) ^ 2 = ∑ h, ∑ x, ∑ d, R x d * R (x - a * h) (d + h) := by
  have qe (F : ZMod p → ℝ) : (∑ d, F d) ^ 2 = ∑ h, ∑ d, F d * F (d + h) := by
    rw [sq, sum_mul_sum, sum_comm (f := fun h d => F d * F (d + h))]
    exact sum_congr rfl fun d _ => (Equiv.sum_comp (Equiv.addLeft d) (fun d' => F d * F d')).symm
  simp_rw [qe]; rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun x d => R x d * R (x - a * h) (d + h))]
  refine sum_congr rfl fun d _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (a * d))]
  exact sum_congr rfl fun x _ => by simp only [Equiv.coe_addRight]; congr 2 <;> ring

lemma st {ι : Type*} [Fintype ι] (g : ι → ZMod p → ℝ) (hg : ∀ i x, |g i x| ≤ 1)
    (a : ZMod p) (R : ι → ZMod p → ZMod p → ℝ) :
    (∑ i, ∑ x, ∑ d, g i (x + a * d) * R i x d) ^ 2 ≤
      (Fintype.card ι : ℝ) * p * ∑ i, ∑ h, ∑ x, ∑ d, R i x d * R i (x - a * h) (d + h) := by
  refine (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => ∑ x, ∑ d, g i (x + a * d) * R i x d)).trans ?_
  rw [card_univ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [si, ← ex]; exact cw _ _ (hg i)

lemma sh (x a h b d : ZMod p) : x - a * h + b * (d + h) = x + b * d + (b - a) * h := by ring

lemma am {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) : |u * v| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ hu (abs_nonneg _) hv

lemma ch {L S1 S2 T q : ℝ} (_ : 0 ≤ q) (e1 : L ^ 2 ≤ q * S1)
    (e2 : S1 ^ 2 ≤ q * q * S2) (e3 : S2 ^ 2 ≤ q * q * q * (q * T)) :
    L ^ 8 ≤ q ^ 12 * T := by
  have a1 : L ^ 4 ≤ q ^ 4 * S2 := calc L ^ 4 = (L ^ 2) ^ 2 := by ring
    _ ≤ (q * S1) ^ 2 := pow_le_pow_left₀ (sq_nonneg L) e1 2
    _ ≤ q ^ 2 * (q * q * S2) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
    _ = q ^ 4 * S2 := by ring
  calc L ^ 8 = (L ^ 4) ^ 2 := by ring
    _ ≤ (q ^ 4 * S2) ^ 2 := pow_le_pow_left₀ (by positivity) a1 2
    _ ≤ q ^ 8 * (q * q * q * (q * T)) := by
        rw [mul_pow, ← pow_mul]; exact mul_le_mul_of_nonneg_left e3 (by positivity)
    _ = q ^ 12 * T := by ring

theorem gvn (c₀ c₁ c₂ c₃ : ZMod p) (hu0 : c₃ - c₀ ≠ 0) (hu1 : c₃ - c₁ ≠ 0) (hu2 : c₃ - c₂ ≠ 0)
    (f₀ f₁ f₂ f₃ : ZMod p → ℝ) (hf₀ : ∀ x, |f₀ x| ≤ 1) (hf₁ : ∀ x, |f₁ x| ≤ 1)
    (hf₂ : ∀ x, |f₂ x| ≤ 1) :
    (∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 8 ≤
      (p : ℝ) ^ 12 * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := by
  have e1 : (∑ x, ∑ d, f₀ (x + c₀ * d) * f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d)) ^ 2 ≤
      p * ∑ h, ∑ x, ∑ d, d1 f₁ ((c₁ - c₀) * h) (x + c₁ * d) *
        (d1 f₂ ((c₂ - c₀) * h) (x + c₂ * d) * d1 f₃ ((c₃ - c₀) * h) (x + c₃ * d)) := by
    have e := st (ι := Unit) (fun _ => f₀) (fun _ => hf₀) c₀
      (fun _ x d => f₁ (x + c₁ * d) * f₂ (x + c₂ * d) * f₃ (x + c₃ * d))
    simp only [Fintype.sum_unique, Fintype.card_unit, Nat.cast_one, one_mul, sh] at e
    refine Eq.trans_le (congrArg (· ^ 2) (sum_congr rfl fun x _ => sum_congr rfl fun d _ => by ring))
      (e.trans_eq (congrArg _ (sum_congr rfl fun h _ => sum_congr rfl fun x _ => sum_congr rfl fun d _ => by
        dsimp only [d1]; ring)))
  have e2 : (∑ h, ∑ x, ∑ d, d1 f₁ ((c₁ - c₀) * h) (x + c₁ * d) *
        (d1 f₂ ((c₂ - c₀) * h) (x + c₂ * d) * d1 f₃ ((c₃ - c₀) * h) (x + c₃ * d))) ^ 2 ≤
      p * p * ∑ hh : ZMod p × ZMod p, ∑ x, ∑ d,
        d2 f₂ ((c₂ - c₀) * hh.1) ((c₂ - c₁) * hh.2) (x + c₂ * d) *
        d2 f₃ ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) (x + c₃ * d) := by
    have e := st (fun h y => d1 f₁ ((c₁ - c₀) * h) y) (fun h y => am (hf₁ _) (hf₁ _)) c₁
      (fun h x d => d1 f₂ ((c₂ - c₀) * h) (x + c₂ * d) * d1 f₃ ((c₃ - c₀) * h) (x + c₃ * d))
    simp only [ZMod.card, sh] at e
    refine e.trans_eq ?_
    simp only [Fintype.sum_prod_type]
    exact congrArg _ (sum_congr rfl fun h _ => sum_congr rfl fun h' _ => sum_congr rfl fun x _ =>
      sum_congr rfl fun d _ => by dsimp only [d2, d1]; ring)
  have e3 : (∑ hh : ZMod p × ZMod p, ∑ x, ∑ d,
        d2 f₂ ((c₂ - c₀) * hh.1) ((c₂ - c₁) * hh.2) (x + c₂ * d) *
        d2 f₃ ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) (x + c₃ * d)) ^ 2 ≤
      p * p * p * ∑ hh : ZMod p × ZMod p, ∑ h₃, ∑ x, ∑ d,
        Cb f₃ (x + c₃ * d) ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) ((c₃ - c₂) * h₃) := by
    have e := st (fun (hh : ZMod p × ZMod p) y => d2 f₂ ((c₂ - c₀) * hh.1) ((c₂ - c₁) * hh.2) y)
      (fun _ _ => am (am (hf₂ _) (hf₂ _)) (am (hf₂ _) (hf₂ _))) c₂
      (fun hh x d => d2 f₃ ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) (x + c₃ * d))
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, sh] at e
    refine e.trans_eq (congrArg _ (sum_congr rfl fun hh _ => sum_congr rfl fun h _ =>
      sum_congr rfl fun x _ => sum_congr rfl fun d _ => ?_))
    set y := x + c₃ * d; set a := (c₃ - c₀) * hh.1; set b := (c₃ - c₁) * hh.2; set c := (c₃ - c₂) * h
    unfold Cb d2 d1
    rw [show y + b + a = y + a + b by ring, show y + c + a = y + a + c by ring,
      show y + c + b = y + b + c by ring, show y + b + c + a = y + a + b + c by ring]
    ring
  have sl (a b c : ZMod p) : ∑ x, ∑ d, Cb f₃ (x + c₃ * d) a b c = p * ∑ x, Cb f₃ x a b c := by
    rw [sum_comm]
    have hd (d : ZMod p) : ∑ x, Cb f₃ (x + c₃ * d) a b c = ∑ x, Cb f₃ x a b c :=
      Equiv.sum_comp (Equiv.addRight (c₃ * d)) (fun x => Cb f₃ x a b c)
    simp_rw [hd, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have rs {u : ZMod p} (hu : u ≠ 0) (F : ZMod p → ℝ) : ∑ h, F (u * h) = ∑ h, F h :=
    Equiv.sum_comp (Equiv.mulLeft₀ u hu) F
  have q4 : ∑ hh : ZMod p × ZMod p, ∑ h₃, ∑ x, ∑ d,
        Cb f₃ (x + c₃ * d) ((c₃ - c₀) * hh.1) ((c₃ - c₁) * hh.2) ((c₃ - c₂) * h₃) =
      p * ∑ x, ∑ h₁, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := by
    simp_rw [Fintype.sum_prod_type, sl, ← mul_sum]
    congr 1
    rw [rs hu0 (fun a => ∑ h₂, ∑ h₃, ∑ x, Cb f₃ x a ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃))]
    have e : ∑ h₁, ∑ h₂, ∑ h₃, ∑ x, Cb f₃ x h₁ ((c₃ - c₁) * h₂) ((c₃ - c₂) * h₃) =
        ∑ h₁, ∑ h₂, ∑ h₃, ∑ x, Cb f₃ x h₁ h₂ h₃ :=
      sum_congr rfl fun h₁ _ => (rs hu1 (fun b => ∑ h₃, ∑ x, Cb f₃ x h₁ b ((c₃ - c₂) * h₃))).trans
        (sum_congr rfl fun h₂ _ => rs hu2 (fun c => ∑ x, Cb f₃ x h₁ h₂ c))
    rw [e]
    calc ∑ h₁, ∑ h₂, ∑ h₃, ∑ x, Cb f₃ x h₁ h₂ h₃
        = ∑ h₁, ∑ h₂, ∑ x, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm
      _ = ∑ h₁, ∑ x, ∑ h₂, ∑ h₃, Cb f₃ x h₁ h₂ h₃ := sum_congr rfl fun _ _ => sum_comm
      _ = _ := sum_comm
  rw [q4] at e3
  exact ch (Nat.cast_nonneg p) e1 e2 e3

lemma pk {T₁ T₂ T₃ T₄ Q B : ℝ} (b₁ : T₁ ^ 8 ≤ B) (b₂ : T₂ ^ 8 ≤ B) (b₃ : T₃ ^ 8 ≤ B) (b₄ : T₄ ^ 8 ≤ B)
    (hQ : 0 ≤ Q) (hs : T₁ + T₂ + T₃ + T₄ ≤ -(Q / 2)) :
    (Q / 8) ^ 8 ≤ B := by
  have key (T : ℝ) (hT : T ≤ -(Q / 8)) (hb : T ^ 8 ≤ B) : (Q / 8) ^ 8 ≤ B :=
    (pow_le_pow_left₀ (by positivity) (by linarith) 8).trans ((by ring : (-T) ^ 8 = T ^ 8).trans_le hb)
  by_cases c₁ : T₁ ≤ -(Q / 8); · exact key T₁ c₁ b₁
  by_cases c₂ : T₂ ≤ -(Q / 8); · exact key T₂ c₂ b₂
  by_cases c₃ : T₃ ≤ -(Q / 8); · exact key T₃ c₃ b₃
  by_cases c₄ : T₄ ≤ -(Q / 8); · exact key T₄ c₄ b₄
  linarith

lemma cn {q : ℕ} (a b : ℕ) (ha : a < q) (hb : b < q) (hab : a ≠ b) : (a : ZMod q) ≠ (b : ZMod q) := by
  intro h; rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; exact hab h

end W

open Finset W in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R2_H1_R3_H2_R2.H1 := by
  intro q _ E hE α f h2
  have hαd : α = (E.card : ℝ) / (q : ℝ) := rfl
  have hf : f = fun x => (if x ∈ E then (1 : ℝ) else 0) - α := rfl
  have hqp : q.Prime := Fact.out
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hcard : E.card ≤ q := by simpa [ZMod.card] using card_le_univ E
  have hcardlt : E.card < q := hcard.lt_of_ne fun h => hE ⟨0, 1, one_ne_zero, fun i _ => by
    rw [eq_univ_of_card E (by rw [ZMod.card]; exact h)]; exact mem_univ _⟩
  have hα0 : 0 ≤ α := by rw [hαd]; positivity
  have hα1 : α ≤ 1 := by rw [hαd, div_le_one hqpos]; exact_mod_cast hcard
  have hq5 : 5 ≤ q := by
    by_contra! hlt
    have hq4 : q ≠ 4 := by rintro rfl; exact absurd hqp (by norm_num)
    have hc : (E.card : ℝ) ≤ q - 1 := by
      have : ((E.card + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hcardlt
      push_cast at this; linarith
    have hαle : α ≤ (q - 1) / q := hαd ▸ div_le_div_of_nonneg_right hc hqpos.le
    rcases (by have := hqp.two_le; omega : q = 2 ∨ q = 3) with rfl | rfl
    · norm_num at hαle h2; linarith [pow_le_pow_left₀ hα0 hαle 3]
    · norm_num at hαle h2; linarith [pow_le_pow_left₀ hα0 hαle 3]
  have n01 : (0 : ZMod q) ≠ 1 := by simpa using cn (q := q) 0 1 (by omega) (by omega) (by decide)
  have n02 : (0 : ZMod q) ≠ 2 := by exact_mod_cast cn (q := q) 0 2 (by omega) (by omega) (by decide)
  have n03 : (0 : ZMod q) ≠ 3 := by exact_mod_cast cn (q := q) 0 3 (by omega) (by omega) (by decide)
  have n12 : (1 : ZMod q) ≠ 2 := by exact_mod_cast cn (q := q) 1 2 (by omega) (by omega) (by decide)
  have n13 : (1 : ZMod q) ≠ 3 := by exact_mod_cast cn (q := q) 1 3 (by omega) (by omega) (by decide)
  have n23 : (2 : ZMod q) ≠ 3 := by exact_mod_cast cn (q := q) 2 3 (by omega) (by omega) (by decide)
  let I : ZMod q → ℝ := fun x => if x ∈ E then 1 else 0
  let A : ZMod q → ℝ := fun _ => α
  have hI1 (x : ZMod q) : |I x| ≤ 1 := by dsimp [I]; split_ifs <;> norm_num
  have hA1 (x : ZMod q) : |A x| ≤ 1 := abs_le.mpr ⟨by linarith, hα1⟩
  have b₁ := gvn (1 : ZMod q) 2 3 0 (sub_ne_zero.2 n01) (sub_ne_zero.2 n02) (sub_ne_zero.2 n03) I I I f hI1 hI1 hI1
  have b₂ := gvn (0 : ZMod q) 2 3 1 (sub_ne_zero.2 n01.symm) (sub_ne_zero.2 n12) (sub_ne_zero.2 n13) A I I f hA1 hI1 hI1
  have b₃ := gvn (0 : ZMod q) 1 3 2 (sub_ne_zero.2 n02.symm) (sub_ne_zero.2 n12.symm) (sub_ne_zero.2 n23) A A I f hA1 hA1 hI1
  have b₄ := gvn (0 : ZMod q) 1 2 3 (sub_ne_zero.2 n03.symm) (sub_ne_zero.2 n13.symm) (sub_ne_zero.2 n23.symm) A A A f hA1 hA1 hA1
  have hc : ∑ x : ZMod q, ∑ d : ZMod q,
      I (x + 0 * d) * I (x + 1 * d) * I (x + 2 * d) * I (x + 3 * d) = E.card := by
    rw [sum_comm, sum_eq_single (0 : ZMod q)]
    · simp [I]
    · intro d _ hd; refine sum_eq_zero fun x _ => ?_; dsimp [I]
      by_cases h0 : x + 0 * d ∈ E
      · by_cases h1 : x + 1 * d ∈ E
        · by_cases h2 : x + 2 * d ∈ E
          · by_cases h3 : x + 3 * d ∈ E
            · exact (hE ⟨x, d, hd, fun i hi => by interval_cases i <;> simp_all⟩).elim
            · rw [if_neg h3]; ring
          · rw [if_neg h2]; ring
        · rw [if_neg h1]; ring
      · rw [if_neg h0]; ring
    · exact fun h => absurd (mem_univ _) h
  have tele : (E.card : ℝ) =
      (∑ x, ∑ d, I (x + 1 * d) * I (x + 2 * d) * I (x + 3 * d) * f (x + 0 * d)) +
      (∑ x, ∑ d, A (x + 0 * d) * I (x + 2 * d) * I (x + 3 * d) * f (x + 1 * d)) +
      (∑ x, ∑ d, A (x + 0 * d) * A (x + 1 * d) * I (x + 3 * d) * f (x + 2 * d)) +
      (∑ x, ∑ d, A (x + 0 * d) * A (x + 1 * d) * A (x + 2 * d) * f (x + 3 * d)) +
      α ^ 4 * (q : ℝ) ^ 2 := by
    have e : ∑ x : ZMod q, ∑ d : ZMod q, I (x + 0 * d) * I (x + 1 * d) * I (x + 2 * d) * I (x + 3 * d) =
        ∑ x, ∑ d, (I (x + 1 * d) * I (x + 2 * d) * I (x + 3 * d) * f (x + 0 * d) +
          A (x + 0 * d) * I (x + 2 * d) * I (x + 3 * d) * f (x + 1 * d) +
          A (x + 0 * d) * A (x + 1 * d) * I (x + 3 * d) * f (x + 2 * d) +
          A (x + 0 * d) * A (x + 1 * d) * A (x + 2 * d) * f (x + 3 * d) + α ^ 4) :=
      sum_congr rfl fun x _ => sum_congr rfl fun d _ => by dsimp only [I, A]; rw [hf]; ring
    rw [← hc, e]
    simp only [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    ring
  have hcq : (E.card : ℝ) = α * q := by rw [hαd, div_mul_cancel₀ _ hqpos.ne']
  have hhalf : α * q ≤ α ^ 4 * (q : ℝ) ^ 2 / 2 := by
    have hmul : α * q * 2 ≤ α * q * (α ^ 3 * q) :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hα0 hqpos.le)
    have heq : α * q * (α ^ 3 * (q : ℝ)) = α ^ 4 * (q : ℝ) ^ 2 := by ring
    linarith only [hmul, heq]
  have fin := pk b₁ b₂ b₃ b₄ (mul_nonneg (pow_nonneg hα0 4) (sq_nonneg (q : ℝ)))
    (by linarith only [tele, hcq, hhalf])
  exact le_of_mul_le_mul_left
    (by rwa [show (q : ℝ) ^ 12 * ((q : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8) = (α ^ 4 * (q : ℝ) ^ 2 / 8) ^ 8 by ring])
    (pow_pos hqpos 12)
