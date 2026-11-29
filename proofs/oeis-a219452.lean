import OMAStatements.S_oeis_a219452

open scoped BigOperators

namespace OMA.S_oeis_a219452

/-- Repeated squaring with a fuel bound on the exponent bit length. -/
private def modPow {p : ℕ} (base : ZMod p) : ℕ → ℕ → ZMod p
  | 0, _ => 1
  | fuel + 1, exponent =>
    let half := modPow (base * base) fuel (exponent / 2)
    if exponent % 2 = 0 then half else half * base

private theorem modPow_eq_pow {p : ℕ} (fuel exponent : ℕ) (base : ZMod p)
    (h : exponent < 2 ^ fuel) : modPow base fuel exponent = base ^ exponent := by
  induction fuel generalizing base exponent with
  | zero =>
    have : exponent = 0 := by simpa using h
    simp [this, modPow]
  | succ fuel ih =>
    rw [pow_succ] at h
    have hhalf : exponent / 2 < 2 ^ fuel := by omega
    simp only [modPow, ih _ _ hhalf, ← pow_two, ← pow_mul]
    split
    · rename_i heven
      congr 1
      omega
    · rename_i hodd
      rw [← pow_succ]
      congr 1
      omega

/-- Lucas primality with a certified complete factorization of p - 1. -/
private theorem checkLucas (p : ℕ) (a : ZMod p) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (hbound : p - 1 < 2 ^ 40)
    (ha : modPow a 40 (p - 1) = 1)
    (hf : ∀ q ∈ factors, Nat.Prime q ∧ modPow a 40 ((p - 1) / q) ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p a ((modPow_eq_pow _ _ _ hbound).symm.trans ha)
  intro q hq hdiv
  rw [← hprod] at hdiv
  obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hdiv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hf r hr).1).mp hqr
  have hquot : (p - 1) / q < 2 ^ 40 := (Nat.div_le_self _ _).trans_lt hbound
  simpa only [modPow_eq_pow _ _ _ hquot] using (hf q hr).2

/-- Recover the exponent product from a certified factorization with distinct prime bases. -/
private theorem expProduct_of_certificate (n : ℕ) (hn : n ≠ 0)
    (ps : Finset ℕ) (e : ℕ → ℕ) (hprime : ∀ p ∈ ps, Nat.Prime p)
    (hpow : (∏ p ∈ ps, p ^ e p) = n) (hne : ∀ p ∈ ps, e p ≠ 0) :
    expProduct n = ∏ p ∈ ps, e p := by
  let f := Finsupp.onFinset ps (fun p => if p ∈ ps then e p else 0)
    (fun p hp => by by_contra h; simp [h] at hp)
  have hs : f.support ⊆ ps := Finsupp.support_onFinset_subset
  have he (p : ℕ) (hp : p ∈ ps) : f p = e p := by
    simp [f, hp]
  have hf : f = n.factorization := (Nat.eq_factorization_iff hn (fun p hp => hprime p (hs hp))).2 <| by
    rw [Finsupp.prod_of_support_subset f hs (fun p v => p ^ v) (fun p _ => pow_zero p)]
    exact (Finset.prod_congr rfl (fun p hp => congrArg (p ^ ·) (he p hp))).trans hpow
  have hsupport : f.support = ps := by
    ext p
    by_cases hp : p ∈ ps
    · simp [Finsupp.mem_support_iff, he p hp, hne p hp, hp]
    · exact ⟨fun h => False.elim (hp (hs h)), fun h => False.elim (hp h)⟩
  unfold expProduct
  rw [← hf, Finsupp.prod, hsupport]
  exact Finset.prod_congr rfl he


private theorem p77249 : Nat.Prime 77249 := by
  apply checkLucas _ 3 [2, 2, 2, 2, 2, 2, 17, 71] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p82793 : Nat.Prime 82793 := by
  apply checkLucas _ 3 [2, 2, 2, 79, 131] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p118913 : Nat.Prime 118913 := by
  apply checkLucas _ 3 [2, 2, 2, 2, 2, 2, 2, 929] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p131797 : Nat.Prime 131797 := by
  apply checkLucas _ 5 [2, 2, 3, 3, 7, 523] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p492781 : Nat.Prime 492781 := by
  apply checkLucas _ 6 [2, 2, 3, 5, 43, 191] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p914813 : Nat.Prime 914813 := by
  apply checkLucas _ 2 [2, 2, 19, 12037] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p17073031 : Nat.Prime 17073031 := by
  apply checkLucas _ 3 [2, 3, 5, 13, 43777] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p28896421 : Nat.Prime 28896421 := by
  apply checkLucas _ 6 [2, 2, 3, 5, 7, 107, 643] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p65546263 : Nat.Prime 65546263 := by
  apply checkLucas _ 3 [2, 3, 3, 73, 83, 601] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p211639 : Nat.Prime 211639 := by
  apply checkLucas _ 3 [2, 3, 7, 5039] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p3809503 : Nat.Prime 3809503 := by
  apply checkLucas _ 5 [2, 3, 3, 211639] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p211639 | norm_num
    · decide

private theorem p1912370507 : Nat.Prime 1912370507 := by
  apply checkLucas _ 2 [2, 251, 3809503] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p3809503 | norm_num
    · decide

private theorem p3186522923 : Nat.Prime 3186522923 := by
  apply checkLucas _ 2 [2, 11, 31, 53, 199, 443] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p12536039 : Nat.Prime 12536039 := by
  apply checkLucas _ 23 [2, 17, 307, 1201] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p5415568849 : Nat.Prime 5415568849 := by
  apply checkLucas _ 7 [2, 2, 2, 2, 3, 3, 3, 12536039] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p12536039 | norm_num
    · decide

private theorem p792691 : Nat.Prime 792691 := by
  apply checkLucas _ 7 [2, 3, 5, 26423] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p7170682787 : Nat.Prime 7170682787 := by
  apply checkLucas _ 2 [2, 4523, 792691] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p792691 | norm_num
    · decide

private theorem p19753319 : Nat.Prime 19753319 := by
  apply checkLucas _ 11 [2, 13, 59, 79, 163] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p9244553293 : Nat.Prime 9244553293 := by
  apply checkLucas _ 6 [2, 2, 3, 3, 13, 19753319] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p19753319 | norm_num
    · decide

private theorem p11746727 : Nat.Prime 11746727 := by
  apply checkLucas _ 5 [2, 379, 15497] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p13602709867 : Nat.Prime 13602709867 := by
  apply checkLucas _ 3 [2, 3, 193, 11746727] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p11746727 | norm_num
    · decide

private theorem p1062781 : Nat.Prime 1062781 := by
  apply checkLucas _ 2 [2, 2, 3, 5, 17713] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p10627811 : Nat.Prime 10627811 := by
  apply checkLucas _ 2 [2, 5, 1062781] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p1062781 | norm_num
    · decide

private theorem p9628796767 : Nat.Prime 9628796767 := by
  apply checkLucas _ 3 [2, 3, 151, 10627811] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p10627811 | norm_num
    · decide

private theorem p38515187069 : Nat.Prime 38515187069 := by
  apply checkLucas _ 2 [2, 2, 9628796767] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p9628796767 | norm_num
    · decide

private theorem p453029 : Nat.Prime 453029 := by
  apply checkLucas _ 2 [2, 2, 37, 3061] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p60597159041 : Nat.Prime 60597159041 := by
  apply checkLucas _ 7 [2, 2, 2, 2, 2, 2, 2, 5, 11, 19, 453029] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p453029 | norm_num
    · decide

private theorem p92219 : Nat.Prime 92219 := by
  apply checkLucas _ 2 [2, 7, 7, 941] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p689665509079 : Nat.Prime 689665509079 := by
  apply checkLucas _ 3 [2, 3, 7, 13, 13697, 92219] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p92219 | norm_num
    · decide

private theorem p1226299 : Nat.Prime 1226299 := by
  apply checkLucas _ 3 [2, 3, 19, 31, 347] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · decide

private theorem p834329692837 : Nat.Prime 834329692837 := by
  apply checkLucas _ 6 [2, 2, 3, 3, 18899, 1226299] (by decide) (by decide) (by decide)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · first | exact p1226299 | norm_num
    · decide

private theorem term1 : expProduct 30204294806163802932651248 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651248 (by decide) {2, 859, 3186522923, 689665509079} (fun p => if p = 2 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals first | exact p3186522923 | exact p689665509079 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term2 : expProduct 30204294806163802932651249 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651249 (by decide) {3, 89, 118913, 914813, 38515187069} (fun p => if p = 3 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p118913 | exact p914813 | exact p38515187069 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term3 : expProduct 30204294806163802932651250 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651250 (by decide) {2, 5, 41, 661, 65546263, 13602709867} (fun p => if p = 5 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p65546263 | exact p13602709867 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term4 : expProduct 30204294806163802932651251 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651251 (by decide) {13, 151, 16741, 77249, 5415568849} (fun p => if p = 13 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p77249 | exact p5415568849 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term5 : expProduct 30204294806163802932651252 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651252 (by decide) {2, 3, 11, 131797, 17073031, 9244553293} (fun p => if p = 2 then 2 else if p = 11 then 2 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p131797 | exact p17073031 | exact p9244553293 | norm_num
  · decide
  · intro p hp
    split <;> (first | decide | split <;> decide)

private theorem term6 : expProduct 30204294806163802932651253 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651253 (by decide) {7, 43, 82793, 492781, 7170682787} (fun p => if p = 7 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p82793 | exact p492781 | exact p7170682787 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term7 : expProduct 30204294806163802932651254 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651254 (by decide) {2, 19, 1912370507, 60597159041} (fun p => if p = 19 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals first | exact p1912370507 | exact p60597159041 | norm_num
  · decide
  · intro p hp
    split <;> decide

private theorem term8 : expProduct 30204294806163802932651255 = 4 := by
  rw [expProduct_of_certificate 30204294806163802932651255 (by decide) {3, 5, 17, 28896421, 834329692837} (fun p => if p = 17 then 4 else 1)]
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact p28896421 | exact p834329692837 | norm_num
  · decide
  · intro p hp
    split <;> decide

end OMA.S_oeis_a219452

open OMA.S_oeis_a219452 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a219452.main) := by
  intro h
  have hm : 30204294806163802932651247 ∈ plateauPositions 8 := by
    refine ⟨by decide, ?_⟩
    intro i
    rw [show 30204294806163802932651247 + 1 = 30204294806163802932651248 from rfl, term1]
    fin_cases i
    · exact term1
    · exact term2
    · exact term3
    · exact term4
    · exact term5
    · exact term6
    · exact term7
    · exact term8
  have hle := h.2 hm
  omega
