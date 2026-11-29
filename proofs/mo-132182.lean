import OMAStatements.S_mo_132182

open OMA.S_mo_132182

private theorem fccPoint {u v w : ℤ} (h : (u + v + w) % 2 = 0) :
    ∃ i j k : ℤ, -i + j = u ∧ -i - j + k = v ∧ -k = w := by
  refine ⟨-(u+v+w)/2, u + (-(u+v+w)/2), -w, ?_⟩
  omega

private theorem error_bound {a s : ℝ} (ha : |a| ≤ 1/2)
    (hp : 2*a < s) (hm : -(2*a) < s) : 4*a^2 < s := by
  rcases le_total 0 a with h | h
  · rw [abs_of_nonneg h] at ha
    nlinarith [mul_nonneg h (sub_nonneg.mpr ha)]
  · rw [abs_of_nonpos h] at ha
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr ha)]

theorem OMA.solution : type_of% @OMA.S_mo_132182.main := by
  constructor
  · refine ⟨by norm_num, ?_⟩
    intro x y z
    let u := round x
    let v := round y
    let w := round z
    let a : ℝ := x - u
    let b : ℝ := y - v
    let c : ℝ := z - w
    have ha : |a| ≤ 1/2 := abs_sub_round x
    have hb : |b| ≤ 1/2 := abs_sub_round y
    have hc : |c| ≤ 1/2 := abs_sub_round z
    by_contra! h
    have far (p q r : ℤ) (hp : (p+q+r)%2 = 0) :
        1 < (x - p)^2 + (y - q)^2 + (z - r)^2 := by
      obtain ⟨i,j,k,hi,hj,hk⟩ := fccPoint hp
      simpa [sqDist, hi, hj, hk] using h i j k
    by_cases he : (u+v+w)%2 = 0
    · have hh : 1 < a^2+b^2+c^2 := far u v w he
      have small (d : ℝ) (hd : |d| ≤ 1/2) : d^2 ≤ 1/4 := by
        rw [abs_le] at hd
        nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (sub_nonneg.mpr hd.1)]
      linarith [small a ha, small b hb, small c hc]
    · have shifted (p q r : ℤ) (hp : (u+p+(v+q)+(w+r))%2=0) :
          1 < (a-p)^2 + (b-q)^2 + (c-r)^2 := by
        convert far (u+p) (v+q) (w+r) hp using 1 <;>
          push_cast <;> dsimp [a,b,c] <;> ring
      have stepA := shifted 1 0 0 (by omega)
      have backA := shifted (-1) 0 0 (by omega)
      have stepB := shifted 0 1 0 (by omega)
      have backB := shifted 0 (-1) 0 (by omega)
      have stepC := shifted 0 0 1 (by omega)
      have backC := shifted 0 0 (-1) (by omega)
      norm_num at stepA backA stepB backB stepC backC
      let s := a^2+b^2+c^2
      have ea : 4*a^2 < s := error_bound ha (by dsimp [s]; nlinarith only [stepA]) (by dsimp [s]; nlinarith only [backA])
      have eb : 4*b^2 < s := error_bound hb (by dsimp [s]; nlinarith only [stepB]) (by dsimp [s]; nlinarith only [backB])
      have ec : 4*c^2 < s := error_bound hc (by dsimp [s]; nlinarith only [stepC]) (by dsimp [s]; nlinarith only [backC])
      dsimp [s] at ea eb ec
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
  · rintro r ⟨hr, h⟩
    obtain ⟨i,j,k,hijk⟩ := h 1 0 0
    let d : ℤ := (1-(-i+j))^2 + (0-(-i-j+k))^2 + (0-(-k))^2
    have pos : 0 < d := by
      dsimp [d]
      have any : 1-(-i+j) ≠ 0 ∨ 0-(-i-j+k) ≠ 0 ∨ 0-(-k) ≠ 0 := by omega
      rcases any with h | h | h <;>
        first | nlinarith [sq_pos_of_ne_zero h, sq_nonneg (1-(-i+j)), sq_nonneg (0-(-i-j+k)), sq_nonneg (0-(-k))]
    have hd : (1:ℤ) ≤ d := by omega
    have hd' : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    dsimp [d] at hd'
    push_cast at hd'
    unfold sqDist at hijk
    push_cast at hijk
    nlinarith
