import OMAStatements.S_oeis_a306686

-- 10 divides 9 - (-1), so 10^(n+1) divides 9^(10^n) - 1 (dvd_sub_pow_of_dvd_sub); then write
-- 9^k mod 10^(n+1) as k + 10^n t and use 9^(10^n t) = 1 modulo 10^(n+1).
theorem OMA.solution : type_of% @OMA.S_oeis_a306686.main := by
  rintro n k hn ⟨-, hk⟩
  have h := dvd_sub_pow_of_dvd_sub (p := 10) (a := (9 : ℤ)) (b := -1) (by norm_num) n
  rw [Even.neg_pow (Nat.even_pow.2 ⟨by decide, by omega⟩), one_pow] at h
  have hL : 9 ^ 10 ^ n ≡ 1 [MOD 10 ^ (n + 1)] := (Nat.modEq_iff_dvd.2 (by exact_mod_cast h)).symm
  refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
  nth_rw 1 [← Nat.mod_add_div (9 ^ k % 10 ^ (n + 1)) (10 ^ n)]
  rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ n.le_succ), hk, pow_add 9 k, pow_mul]
  simpa [Nat.ModEq] using (hL.pow _).mul_left _
