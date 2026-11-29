import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1

/-! Prime divisors from FactorDB, individually verified by the Lucas checker from #44107. -/
namespace OMA.E1052.SeedExclusion
open Finset

private def squares (m g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, e => if e = 0 then 1 else
    let x := squares m g t (e / 2)
    (x*x * (if e%2 = 0 then 1 else g)) % m

private lemma squares_cast (m g t e : ℕ) (h : e < 2^t) :
    (squares m g t e : ZMod m) = (g : ZMod m)^e := by
  induction t generalizing e with
  | zero =>
    have he : e = 0 := by simpa using h
    simp [he, squares]
  | succ t ih =>
    rw [pow_succ] at h
    by_cases he : e = 0
    · simp [he, squares]
    have hsmall : e / 2 < 2^t := by omega
    simp only [squares, if_neg he, ZMod.natCast_mod, Nat.cast_mul, ih _ hsmall]
    by_cases even : e % 2 = 0
    · rw [if_pos even, Nat.cast_one, mul_one, ← pow_add]
      congr 1
      omega
    · rw [if_neg even, ← pow_add, ← pow_succ]
      congr 1
      omega

private lemma squares_lt {m : ℕ} (hm : 1 < m) (g t e : ℕ) : squares m g t e < m := by
  cases t with
  | zero => exact hm
  | succ t =>
    simp only [squares]
    split
    · exact hm
    · exact Nat.mod_lt _ (by omega)

private def residue (m g e : ℕ) := squares m g (Nat.log 2 e + 1) e

private lemma residue_iff {m : ℕ} (hm : 1 < m) (g e : ℕ) :
    residue m g e = 1 ↔ (g : ZMod m) ^ e = 1 := by
  have hc := squares_cast m g (Nat.log 2 e+1) e (Nat.lt_pow_succ_log_self (by decide) _)
  change (residue m g e : ZMod m) = _ at hc
  rw [← hc]
  constructor
  · intro h
    simp [h]
  · intro h
    have := congrArg ZMod.val h
    have hr : residue m g e < m := squares_lt hm ..
    rwa [ZMod.val_natCast_of_lt hr, ZMod.val_one'' (by omega)] at this

private abbrev Certified := {p : ℕ // Nat.Prime p}

private def lucasCheck (p g : ℕ) (fs : List (Certified × ℕ)) : Bool :=
  decide (1 < p) && ((fs.map (fun f => f.1.val ^ f.2)).prod == p-1) &&
  (residue p g (p-1) == 1) &&
  fs.all (fun f => !(residue p g ((p-1)/f.1.val) == 1))

private def certify (p g : ℕ) (fs : List (Certified × ℕ))
    (h : lucasCheck p g fs = true) : Certified := ⟨p, by
  simp only [lucasCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨hpos,hprod⟩,hpow⟩,hall⟩ := h
  refine lucas_primality p (g : ZMod p) ((residue_iff hpos _ _).mp hpow) ?_
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v,hv,dv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨⟨z,e⟩,hf,rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hq z.prop).mp (hq.dvd_of_dvd_pow dv)
  subst q
  exact fun he => hall _ hf ((residue_iff hpos _ _).mpr he)⟩


private def p2 : Certified := ⟨2, by decide +kernel⟩
private def p3 : Certified := ⟨3, by decide +kernel⟩
private def p5 : Certified := ⟨5, by decide +kernel⟩
private def p7 : Certified := ⟨7, by decide +kernel⟩
private def p11 : Certified := ⟨11, by decide +kernel⟩
private def p13 : Certified := ⟨13, by decide +kernel⟩
private def p17 : Certified := ⟨17, by decide +kernel⟩
private def p23 : Certified := ⟨23, by decide +kernel⟩
private def p29 : Certified := ⟨29, by decide +kernel⟩
private def p31 : Certified := ⟨31, by decide +kernel⟩
private def p41 : Certified := ⟨41, by decide +kernel⟩
private def p47 : Certified := ⟨47, by decide +kernel⟩
private def p83 : Certified := ⟨83, by decide +kernel⟩
private def p97 : Certified := ⟨97, by decide +kernel⟩
private def p149 : Certified := ⟨149, by decide +kernel⟩
private def p157 : Certified := ⟨157, by decide +kernel⟩
private def p167 : Certified := ⟨167, by decide +kernel⟩
private def p173 : Certified := ⟨173, by decide +kernel⟩
private def p181 : Certified := ⟨181, by decide +kernel⟩
private def p191 : Certified := ⟨191, by decide +kernel⟩
private def p241 : Certified := ⟨241, by decide +kernel⟩
private def p283 : Certified := ⟨283, by decide +kernel⟩
private def p373 : Certified := ⟨373, by decide +kernel⟩
private def p389 : Certified := ⟨389, by decide +kernel⟩
private def p443 : Certified := ⟨443, by decide +kernel⟩
private def p449 : Certified := ⟨449, by decide +kernel⟩
private def p593 : Certified := ⟨593, by decide +kernel⟩
private def p769 : Certified := ⟨769, by decide +kernel⟩
private def p787 : Certified := ⟨787, by decide +kernel⟩
private def p941 : Certified := ⟨941, by decide +kernel⟩
private def p1019 : Certified := ⟨1019, by decide +kernel⟩
private def p1087 : Certified := ⟨1087, by decide +kernel⟩
private def p1091 : Certified := ⟨1091, by decide +kernel⟩
private def p1123 : Certified := ⟨1123, by decide +kernel⟩
private def p1201 : Certified := ⟨1201, by decide +kernel⟩
private def p1231 : Certified := ⟨1231, by decide +kernel⟩
private def p1361 : Certified := ⟨1361, by decide +kernel⟩
private def p1399 : Certified := ⟨1399, by decide +kernel⟩
private def p1637 : Certified := ⟨1637, by decide +kernel⟩
private def p1663 : Certified := ⟨1663, by decide +kernel⟩
private def p1753 : Certified := ⟨1753, by decide +kernel⟩
private def p2129 : Certified := ⟨2129, by norm_num⟩
private def p2707 : Certified := ⟨2707, by norm_num⟩
private def p3323 : Certified := ⟨3323, by norm_num⟩
private def p3433 : Certified := ⟨3433, by norm_num⟩
private def p8431 : Certified := ⟨8431, by norm_num⟩
private def p10753 : Certified := ⟨10753, by norm_num⟩
private def p17921 : Certified := ⟨17921, by norm_num⟩
private def p21977 : Certified := ⟨21977, by norm_num⟩
private def p34759 : Certified := ⟨34759, by norm_num⟩
private def p39929 : Certified := ⟨39929, by norm_num⟩
private def p52673 : Certified := ⟨52673, by norm_num⟩
private def p71399 : Certified := ⟨71399, by norm_num⟩
private def p81307 : Certified := ⟨81307, by norm_num⟩
private def p82981 : Certified := ⟨82981, by norm_num⟩
private def p142799 := certify 142799 13 [(p2,1),(p71399,1)] (by decide +kernel)
private def p161281 := certify 161281 23 [(p2,9),(p3,2),(p5,1),(p7,1)] (by decide +kernel)
private def p178807 := certify 178807 5 [(p2,1),(p3,1),(p17,1),(p1753,1)] (by decide +kernel)
private def p192161 := certify 192161 3 [(p2,5),(p5,1),(p1201,1)] (by decide +kernel)
private def p487843 := certify 487843 2 [(p2,1),(p3,1),(p81307,1)] (by decide +kernel)
private def p635267 := certify 635267 2 [(p2,1),(p191,1),(p1663,1)] (by decide +kernel)
private def p647557 := certify 647557 6 [(p2,2),(p3,1),(p7,1),(p13,1),(p593,1)] (by decide +kernel)
private def p1078081 := certify 1078081 19 [(p2,6),(p3,1),(p5,1),(p1123,1)] (by decide +kernel)
private def p1896229 := certify 1896229 2 [(p2,2),(p3,2),(p52673,1)] (by decide +kernel)
private def p1970543 := certify 1970543 10 [(p2,1),(p7,1),(p41,1),(p3433,1)] (by decide +kernel)
private def p2312809 := certify 2312809 13 [(p2,3),(p3,1),(p29,1),(p3323,1)] (by decide +kernel)
private def p2686043 := certify 2686043 2 [(p2,1),(p1091,1),(p1231,1)] (by decide +kernel)
private def p3192151 := certify 3192151 3 [(p2,1),(p3,1),(p5,2),(p13,1),(p1637,1)] (by decide +kernel)
private def p7921021 := certify 7921021 2 [(p2,2),(p3,1),(p5,1),(p97,1),(p1361,1)] (by decide +kernel)
private def p62224837 := certify 62224837 2 [(p2,2),(p3,1),(p29,1),(p178807,1)] (by decide +kernel)
private def p80981939 := certify 80981939 2 [(p2,1),(p83,1),(p487843,1)] (by decide +kernel)
private def p82762807 := certify 82762807 3 [(p2,1),(p3,1),(p7,1),(p1970543,1)] (by decide +kernel)
private def p150418409 := certify 150418409 6 [(p2,3),(p7,1),(p2686043,1)] (by decide +kernel)
private def p316840841 := certify 316840841 6 [(p2,3),(p5,1),(p7921021,1)] (by decide +kernel)
private def p1278859849 := certify 1278859849 13 [(p2,3),(p3,1),(p7,1),(p47,1),(p149,1),(p1087,1)] (by decide +kernel)
private def p2483493479 := certify 2483493479 11 [(p2,1),(p389,1),(p3192151,1)] (by decide +kernel)
private def p6802482877 := certify 6802482877 5 [(p2,2),(p3,1),(p7,1),(p80981939,1)] (by decide +kernel)
private def p7018307311 := certify 7018307311 6 [(p2,1),(p3,1),(p5,1),(p7,1),(p31,1),(p1078081,1)] (by decide +kernel)
private def p18533742247 := certify 18533742247 6 [(p2,1),(p3,3),(p181,1),(p1896229,1)] (by decide +kernel)
private def p34852492511 := certify 34852492511 7 [(p2,1),(p5,1),(p11,1),(p316840841,1)] (by decide +kernel)
private def p2428334329607 := certify 2428334329607 5 [(p2,1),(p173,1),(p7018307311,1)] (by decide +kernel)
private def p3637500363131 := certify 3637500363131 2 [(p2,1),(p5,1),(p941,1),(p2707,1),(p142799,1)] (by decide +kernel)
private def p116503103764643 := certify 116503103764643 2 [(p2,1),(p7,1),(p449,1),(p18533742247,1)] (by decide +kernel)
private def p1035435153039281 := certify 1035435153039281 3 [(p2,4),(p5,1),(p7,1),(p23,1),(p34759,1),(p2312809,1)] (by decide +kernel)
private def p52884718602347521 := certify 52884718602347521 13 [(p2,10),(p3,2),(p5,1),(p7,2),(p283,1),(p82762807,1)] (by decide +kernel)
private def p59649589127497217 := certify 59649589127497217 3 [(p2,9),(p116503103764643,1)] (by decide +kernel)
private def p375317081677981031 := certify 375317081677981031 7 [(p2,1),(p5,1),(p7,2),(p21977,1),(p34852492511,1)] (by decide +kernel)
private def p1452417519994576991 := certify 1452417519994576991 11 [(p2,1),(p5,1),(p39929,1),(p3637500363131,1)] (by decide +kernel)
private def p11619340159956615929 := certify 11619340159956615929 3 [(p2,3),(p1452417519994576991,1)] (by decide +kernel)
private def p39257233394241687553 := certify 39257233394241687553 5 [(p2,12),(p3,3),(p7,1),(p13,1),(p83,1),(p167,1),(p443,1),(p635267,1)] (by decide +kernel)
private def p44314553679775148239 := certify 44314553679775148239 3 [(p2,1),(p3,1),(p7,1),(p1019,1),(p1035435153039281,1)] (by decide +kernel)
private def p8560231469306820683833 := certify 8560231469306820683833 5 [(p2,3),(p3,1),(p41,1),(p1278859849,1),(p6802482877,1)] (by decide +kernel)
private def p8658565074311022385171 := certify 8658565074311022385171 2 [(p2,1),(p3,1),(p5,1),(p769,1),(p375317081677981031,1)] (by decide +kernel)
private def p256315378483819457414377 := certify 256315378483819457414377 5 [(p2,3),(p3,1),(p241,1),(p44314553679775148239,1)] (by decide +kernel)
private def p6507323030553372081125959 := certify 6507323030553372081125959 3 [(p2,1),(p3,1),(p17,1),(p29,1),(p1399,1),(p647557,1),(p2428334329607,1)] (by decide +kernel)
private def p7771646317471635593256655841281 := certify 7771646317471635593256655841281 13 [(p2,11),(p3,2),(p5,1),(p7,1),(p47,1),(p256315378483819457414377,1)] (by decide +kernel)
private def p200124615191081898173937731774136911189 := certify 200124615191081898173937731774136911189 2 [(p2,2),(p157,1),(p787,1),(p62224837,1),(p6507323030553372081125959,1)] (by decide +kernel)
private def p328516339886958171419482857961643272193 := certify 328516339886958171419482857961643272193 3 [(p2,11),(p7,1),(p373,1),(p2129,1),(p2483493479,1),(p11619340159956615929,1)] (by decide +kernel)
private def p12914340854285079433782775726161803964147713 := certify 12914340854285079433782775726161803964147713 3 [(p2,11),(p7,1),(p8431,1),(p82981,1),(p150418409,1),(p8560231469306820683833,1)] (by decide +kernel)
private def p229129451218312636212271855141890456413162628857895305855807471764733953 := certify 229129451218312636212271855141890456413162628857895305855807471764733953 19 [(p2,15),(p3,1),(p7,1),(p192161,1),(p8658565074311022385171,1),(p200124615191081898173937731774136911189,1)] (by decide +kernel)

private def certificate : List (Certified × ℕ) := [(p10753,283),
  (p17921,29),
  (p161281,11),
  (p52884718602347521,11),
  (p59649589127497217,733),
  (p39257233394241687553,37),
  (p7771646317471635593256655841281,131),
  (p328516339886958171419482857961643272193,79),
  (p12914340854285079433782775726161803964147713,107),
  (p229129451218312636212271855141890456413162628857895305855807471764733953,29)]

def allowed : Finset ℕ := {2,3,5,7,19,31,223,607}

private def numbers : Finset ℕ := (certificate.map (fun u => u.1.1)).toFinset

private theorem rows_pass : ∀ u ∈ certificate, 2 < u.1.1 ∧ u.1.1 ∣ 2^4480+1 ∧
    u.2.Prime ∧ u.2 ∉ allowed ∧ u.2 < 2100 ∧ u.2 ∣ 1+u.1.1 := by decide +kernel

private theorem source_dvd {n p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (hr : r∣1+p^n.factorization p) : r∣2*n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
  exact hr.trans (dvd_prod_of_mem _ hp)

private theorem must_repeat {n p r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (small : ∀ q, q.Prime → q ∣ n → q < 2100 → q ∈ allowed)
    (ha : 0<padicValNat 2 n) (pr : p.Prime) (big : 2 < p) (seed : p ∣ 2^padicValNat 2 n+1)
    (rr : r.Prime) (rf : r ∉ allowed) (rb : r < 2100) (rs : r ∣ 1+p) : p ∈ S := by
  have ex : 0<n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact ha
  have h2 : 2∣n := Nat.dvd_of_factorization_pos ex.ne'
  have twoM := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have pd := ((Nat.coprime_primes pr Nat.prime_two).mpr (by omega)).dvd_of_dvd_mul_left
    (source_dvd hn twoM (by simpa [Nat.factorization_def n Nat.prime_two,add_comm] using seed))
  have pm := Nat.mem_primeFactors.mpr ⟨pr,pd,hn.2.ne'⟩
  by_contra out
  have p1 : n.factorization p=1 := by
    have positive := pr.factorization_pos_of_dvd hn.2.ne' pd
    have no : ¬2≤n.factorization p := fun h => out ((rep _).mpr
      ⟨pr,by omega,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have r2 : r ≠ 2 := fun eq => rf (by rw [eq]; decide)
  have rd := ((Nat.coprime_primes rr Nat.prime_two).mpr r2).dvd_of_dvd_mul_left
    (source_dvd hn pm (by simpa [p1] using rs))
  exact rf (small _ rr rd rb)

private theorem ratio_cap {S : Finset ℕ} (mem : 10753 ∈ S) (mem' : 17921 ∈ S)
    (large : ∀ z ∈ S, S.card+3 ≤ z)
    (prodCap : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) : S.card<10 := by
  by_contra! ten
  let f (k p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-2-k)
  have positive (z : ℕ) (h : z∈S) : 0<(z:ℚ)-2-S.card := by
    have t : (S.card:ℚ)+3≤z := by exact_mod_cast large z h
    linarith
  have mono (z : ℕ) (h : z∈S) : f 10 z ≤ f S.card z := by
    have pc := positive z h
    have k : (10:ℚ)≤S.card := by exact_mod_cast ten
    exact div_le_div_of_nonneg_left (by positivity) pc (by push_cast; linarith)
  have sub : ({10753,17921}:Finset ℕ) ⊆ S := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> assumption
  have from_pair : ∏ z ∈ ({10753,17921}:Finset ℕ), f S.card z ≤ ∏ z ∈ S, f S.card z :=
    prod_le_prod_of_subset_of_one_le sub
      (fun z h => div_nonneg (by positivity) (positive z (sub h)).le)
      (fun z h _ => (le_div_iff₀ (positive z h)).mpr (by linarith))
  have start : (2101/2097:ℚ)< f 10 10753*f 10 17921 := by norm_num [f]
  have mid := mul_le_mul (mono _ mem) (mono _ mem') (by norm_num [f])
    (show 0 ≤ f S.card 10753 from div_nonneg (by positivity) (positive _ mem).le)
  simp only [prod_insert (by decide : 10753 ∉ ({17921}:Finset ℕ)),prod_singleton] at from_pair
  exact (not_lt_of_ge prodCap) (start.trans_le (mid.trans from_pair))

theorem exclude (n : ℕ) (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (large : ∀ z ∈ S, S.card+3 ≤ z)
    (prodCap : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (small : ∀ q, q.Prime → q ∣ n → q < 2100 → q ∈ allowed)
    (ha : 0<padicValNat 2 n) (branch : 2^4480+1 ∣ 2^padicValNat 2 n+1) : False := by
  have sub : numbers ⊆ S := by
    intro p h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨big,bin,rr,rf,rb,rs⟩ := rows_pass u hu
    exact must_repeat hn rep small ha u.1.prop big (bin.trans branch) rr rf rb rs
  have a := ratio_cap (sub (by decide +kernel)) (sub (by decide +kernel)) large prodCap
  have b := card_le_card sub
  rw [show numbers.card=10 by decide +kernel] at b
  omega

theorem branch_dvd {a : ℕ} (two : a%256=128) (odd : 35∣a) : 2^4480+1 ∣ 2^a+1 := by
  obtain ⟨u,hu⟩ : 4480∣a := (show Nat.Coprime 128 35 by decide).mul_dvd_of_dvd_of_dvd (by omega) odd
  have ou : Odd u := ⟨u/2, by omega⟩
  rw [hu,pow_mul]
  simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow (2^4480) 1

end OMA.E1052.SeedExclusion

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn _ S rep large cap _ _ _ _ _ _ _ _ small ha _ _ _ _ _ _ _ _ two odd
  apply False.elim
  apply OMA.E1052.SeedExclusion.exclude n S hn rep (fun z hz => (large z hz).2) cap
  · intro q prime dvd lt
    simpa only [OMA.E1052.SeedExclusion.allowed,Finset.mem_insert,Finset.mem_singleton] using small q prime dvd lt
  · exact lt_of_lt_of_le (by decide : 0 < 48) ha
  · exact OMA.E1052.SeedExclusion.branch_dvd two odd
