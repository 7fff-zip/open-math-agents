import OMAStatements.S_mo_242061
import Mathlib

namespace OMA.P242061

open OMA.S_mo_242061
open Filter
open scoped Topology


private theorem quad (a b : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ => (x-a)^2+b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ u v hu hv h
  simp only [smul_eq_mul]
  have ev : v = 1-u := by linarith
  subst v
  nlinarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (x-y))]

theorem main : (∃ f g : ℕ → ℝ → ℝ, Regular f ∧ Regular g ∧
    (∀ x, Tendsto (fun n => f n x / g n x) atTop (𝓝 0)) ∧
    ∀ n, UniqueMin (f n) 0 ∧ UniqueMin (fun x => f n x / g n x) 1) ∧
    (∃ f g : ℕ → ℝ → ℝ, Regular f ∧ Regular g ∧
    (∀ x, Tendsto (fun n => g n x / f n x) atTop (𝓝 0)) ∧
    ∀ n, UniqueMin (f n) 0 ∧ UniqueMin (fun x => f n x + g n x) 1) := by
  let t (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
  have tp (n) : 0 < t n := by dsimp [t]; positivity
  have tm : Antitone t := by
    intro n m h; dsimp [t]; gcongr
  have t0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t20 : Tendsto (fun n => t n ^ 2) atTop (𝓝 0) := by simpa using t0.pow 2
  have tm2 : Antitone (fun n => t n ^ 2) := fun _ _ h => pow_le_pow_left₀ (tp _).le (tm h) _
  constructor
  · let f := fun n (x : ℝ) => t n ^ 2 * (x^2+2)
    let g := fun n (x : ℝ) => t n * (((x+1)^2+2)/2)
    have den (x : ℝ) : 0 < ((x+1)^2+2)/2 := by positivity
    refine ⟨f,g,⟨fun n x => by dsimp [f]; positivity [tp n], ?_, ?_, ?_⟩,
      ⟨fun n x => mul_pos (tp n) (den x), ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact fun x i j hij => mul_le_mul_of_nonneg_right (tm2 hij) (by positivity)
    · intro n; simpa [f, sub_zero] using (quad 0 2).smul (sq_nonneg (t n))
    · intro x; simpa [f] using t20.mul_const (x^2+2)
    · exact fun x i j hij => mul_le_mul_of_nonneg_right (tm hij) (den x).le
    · intro n
      rw [show g n = (fun x : ℝ => (t n / 2)*((x - (-1))^2+2)) by funext x; dsimp [g]; ring]
      exact (quad (-1) 2).smul (by positivity [tp n])
    · intro x; simpa [g] using t0.mul_const (((x+1)^2+2)/2)
    · intro x
      convert t0.mul_const ((x^2+2)/(((x+1)^2+2)/2)) using 1
      · ext n; dsimp [f,g]; field_simp [(tp n).ne']
      · simp
    · intro n
      constructor
      · intro x hx; dsimp [f]; nlinarith [mul_pos (sq_pos_of_pos (tp n)) (sq_pos_of_ne_zero hx)]
      · intro x hx
        dsimp [f,g]
        apply (div_lt_div_iff₀ (mul_pos (tp n) (den 1)) (mul_pos (tp n) (den x))).mpr
        have hp := mul_pos (pow_pos (tp n) 3) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
        nlinarith
  · let f := fun n (x : ℝ) => t n + t n ^ 2 * x^2
    let g := fun n (x : ℝ) => t n ^ 2 * ((x-2)^2+1)
    refine ⟨f,g,⟨fun n x => by dsimp [f]; positivity [tp n], ?_, ?_, ?_⟩,
      ⟨fun n x => by dsimp [g]; positivity [tp n], ?_, ?_, ?_⟩, ?_, ?_⟩
    · exact fun x i j h => add_le_add (tm h) (mul_le_mul_of_nonneg_right (tm2 h) (sq_nonneg _))
    · intro n
      simpa [f, Pi.add_def, add_comm] using (Even.convexOn_pow (𝕜 := ℝ) (by decide : Even 2)).smul (sq_nonneg (t n)) |>.add_const (t n)
    · intro x; simpa [f] using t0.add (t20.mul_const (x^2))
    · exact fun x i j h => mul_le_mul_of_nonneg_right (tm2 h) (by positivity)
    · intro n; exact (quad 2 1).smul (sq_nonneg (t n))
    · intro x; simpa [g] using t20.mul_const ((x-2)^2+1)
    · intro x
      have h := (t0.mul_const ((x-2)^2+1)).div (tendsto_const_nhds.add (t0.mul_const (x^2))) (by norm_num : (1:ℝ)+0*x^2 ≠ 0)
      convert h using 1
      · ext n; dsimp [f,g]; field_simp [(tp n).ne']
      · simp
    · intro n
      constructor
      · intro x hx; dsimp [f]; nlinarith [mul_pos (sq_pos_of_pos (tp n)) (sq_pos_of_ne_zero hx)]
      · intro x hx; dsimp [f,g]; nlinarith [mul_pos (sq_pos_of_pos (tp n)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))]

end OMA.P242061

theorem OMA.solution : type_of% @OMA.S_mo_242061.main := OMA.P242061.main
