import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime

/-!
The branch a = 488 mod 976 is impossible for a unitary perfect number
whose only repeated odd prime is 3. Replay the generic q = 61 collision
and just its Lucas certificates from the merged proof
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.
That proof credits usjpin (desk note 246107) for the certificate plan and
justusklocke-cloud (PR 45805) for the generic balance and collision argument.
Here the balance comes from the present branch with exponent 11.
-/

namespace OMAProof.UnitaryMod976Primes
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) :
    (c : ZMod p) ≠ 1 := by
  intro he
  exact h ((ZMod.natCast_eq_natCast_iff' c 1 p).mp (by simpa using he))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem pow_ne_one {p b e c : ℕ} (hc : c % p ≠ 1 % p)
    (he : (b : ZMod p)^e = (c : ZMod p)) : (b : ZMod p)^e ≠ 1 := by
  rw [he]
  exact zmod_ne_one hc
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem lucas_from_factors (n b : ℕ) (fs : List (ℕ × ℕ))
    (hfac : n - 1 = (fs.map (fun pe => pe.1 ^ pe.2)).prod)
    (hp : ∀ pe ∈ fs, Nat.Prime pe.1)
    (hfull : (b : ZMod n)^(n-1) = 1)
    (htests : ∀ pe ∈ fs, (b : ZMod n)^((n-1)/pe.1) ≠ 1) : n.Prime := by
  refine lucas_primality n (b : ZMod n) hfull ?_
  intro q hq hd
  rw [hfac] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hx
  have heq : q = pe.1 :=
    (Nat.prime_dvd_prime_iff_eq hq (hp pe hpe)).mp (hq.dvd_of_dvd_pow hqx)
  subst q
  exact htests pe hpe
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_1742677 : Nat.Prime 1742677 := by
  refine lucas_from_factors 1742677 2 [(2, 2), (3, 1), (13, 1), (11171, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 1742677)^1742676 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 1742677) (b := 2) (e := 871338)
        (c := 1742676) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1742677) (b := 2) (e := 580892)
        (c := 1486158) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1742677) (b := 2) (e := 134052)
        (c := 842860) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1742677) (b := 2) (e := 156)
        (c := 1006659) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_10272247 : Nat.Prime 10272247 := by
  refine lucas_from_factors 10272247 3 [(2, 1), (3, 1), (83, 1), (20627, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 10272247)^10272246 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 10272247) (b := 3) (e := 5136123)
        (c := 10272246) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10272247) (b := 3) (e := 3424082)
        (c := 3129891) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10272247) (b := 3) (e := 123762)
        (c := 1809443) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 10272247) (b := 3) (e := 498)
        (c := 503901) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_11795239 : Nat.Prime 11795239 := by
  refine lucas_from_factors 11795239 6 [(2, 1), (3, 2), (7, 1), (13, 1), (19, 1), (379, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (6 : ZMod 11795239)^11795238 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 5897619)
        (c := 11795238) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 3931746)
        (c := 1712267) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 1685034)
        (c := 8821850) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 907326)
        (c := 6963854) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 620802)
        (c := 2625794) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 11795239) (b := 6) (e := 31122)
        (c := 11443086) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_41088989 : Nat.Prime 41088989 := by
  refine lucas_from_factors 41088989 2 [(2, 2), (10272247, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl
    · norm_num
    · exact prime_10272247
  · change (2 : ZMod 41088989)^41088988 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl
    · exact pow_ne_one (p := 41088989) (b := 2) (e := 20544494)
        (c := 41088988) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 41088989) (b := 2) (e := 4)
        (c := 16) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_23913791599 : Nat.Prime 23913791599 := by
  refine lucas_from_factors 23913791599 3 [(2, 1), (3, 1), (97, 1), (41088989, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_41088989
  · change (3 : ZMod 23913791599)^23913791598 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 23913791599) (b := 3) (e := 11956895799)
        (c := 23913791598) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 23913791599) (b := 3) (e := 7971263866)
        (c := 7534489922) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 23913791599) (b := 3) (e := 246533934)
        (c := 6905936498) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 23913791599) (b := 3) (e := 582)
        (c := 2423875703) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_30003977429 : Nat.Prime 30003977429 := by
  refine lucas_from_factors 30003977429 2 [(2, 2), (107, 1), (1051, 1), (66701, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (2 : ZMod 30003977429)^30003977428 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 30003977429) (b := 2) (e := 15001988714)
        (c := 30003977428) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30003977429) (b := 2) (e := 280411004)
        (c := 25371585421) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30003977429) (b := 2) (e := 28548028)
        (c := 1505153919) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 30003977429) (b := 2) (e := 449828)
        (c := 10441240786) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_132025508897 : Nat.Prime 132025508897 := by
  refine lucas_from_factors 132025508897 3 [(2, 5), (43, 1), (1187, 1), (80833, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · change (3 : ZMod 132025508897)^132025508896 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 132025508897) (b := 3) (e := 66012754448)
        (c := 132025508896) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 132025508897) (b := 3) (e := 3070360672)
        (c := 63945542772) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 132025508897) (b := 3) (e := 111226208)
        (c := 13123573493) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 132025508897) (b := 3) (e := 1633312)
        (c := 117755555055) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_29039512946627 : Nat.Prime 29039512946627 := by
  refine lucas_from_factors 29039512946627 2 [(2, 1), (7, 1), (13, 2), (7043, 1), (1742677, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_1742677
  · change (2 : ZMod 29039512946627)^29039512946626 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 14519756473313)
        (c := 29039512946626) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 4148501849518)
        (c := 9821549084690) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 2233808688202)
        (c := 28481508141706) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 4123173782)
        (c := 17773452077308) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 29039512946627) (b := 2) (e := 16663738)
        (c := 27207431591355) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_39654649898881 : Nat.Prime 39654649898881 := by
  refine lucas_from_factors 39654649898881 11 [(2, 7), (3, 1), (5, 1), (17, 1), (103, 1), (11795239, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_11795239
  · change (11 : ZMod 39654649898881)^39654649898880 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 19827324949440)
        (c := 39654649898880) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 13218216632960)
        (c := 3203987498103) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 7930929979776)
        (c := 17242888774014) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 2332626464640)
        (c := 33122663870131) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 384996600960)
        (c := 10413302103367) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 39654649898881) (b := 11) (e := 3361920)
        (c := 10062692313671) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_34905874893880942231853 : Nat.Prime 34905874893880942231853 := by
  refine lucas_from_factors 34905874893880942231853 2 [(2, 2), (11, 1), (13, 1), (20327, 1), (22739, 1), (132025508897, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_132025508897
  · change (2 : ZMod 34905874893880942231853)^34905874893880942231852 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 17452937446940471115926)
        (c := 34905874893880942231852) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 3173261353989176566532)
        (c := 373234738294953777633) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 2685067299529303248604)
        (c := 31446733516879407488352) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 1717217242774681076)
        (c := 27151190871886312105948) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 1535066401067810468)
        (c := 8990698010033963719522) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 34905874893880942231853) (b := 2) (e := 264387353516)
        (c := 31345408099790062276724) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_406910649418155548474076559 : Nat.Prime 406910649418155548474076559 := by
  refine lucas_from_factors 406910649418155548474076559 3 [(2, 1), (3, 2), (19, 1), (30003977429, 1), (39654649898881, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_30003977429
    · exact prime_39654649898881
  · change (3 : ZMod 406910649418155548474076559)^406910649418155548474076558 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 203455324709077774237038279)
        (c := 406910649418155548474076558) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 135636883139385182824692186)
        (c := 373224210996521114412544510) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 21416349969376607814425082)
        (c := 79923301857745904566979260) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 13561890265417302)
        (c := 153253655268770349690508152) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 406910649418155548474076559) (b := 3) (e := 10261360280718)
        (c := 231594671585532463727952408) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_981624360245576690649742817048370330199387 : Nat.Prime 981624360245576690649742817048370330199387 := by
  refine lucas_from_factors 981624360245576690649742817048370330199387 2 [(2, 1), (3, 1), (103, 1), (1567, 1), (29039512946627, 1), (34905874893880942231853, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_29039512946627
    · exact prime_34905874893880942231853
  · change (2 : ZMod 981624360245576690649742817048370330199387)^981624360245576690649742817048370330199386 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 490812180122788345324871408524185165099693)
        (c := 981624360245576690649742817048370330199386) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 327208120081858896883247605682790110066462)
        (c := 534735071742894434574018786612322003604016) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 9530333594617249423783910845129809031062)
        (c := 669661159638804836479140852330997275642577) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 626435456442614352680116666910255475558)
        (c := 697879158699522726043707773905096312454976) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 33803058682483667742979836318)
        (c := 529078581745026988051256425689419722429903) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 981624360245576690649742817048370330199387) (b := 2) (e := 28122038574591266562)
        (c := 200999575589203485466143358777468394722570) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_151170151477818810360060393825449030850705599 : Nat.Prime 151170151477818810360060393825449030850705599 := by
  refine lucas_from_factors 151170151477818810360060393825449030850705599 11 [(2, 1), (7, 1), (11, 1), (981624360245576690649742817048370330199387, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_981624360245576690649742817048370330199387
  · change (11 : ZMod 151170151477818810360060393825449030850705599)^151170151477818810360060393825449030850705598 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 151170151477818810360060393825449030850705599) (b := 11) (e := 75585075738909405180030196912724515425352799)
        (c := 151170151477818810360060393825449030850705598) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 151170151477818810360060393825449030850705599) (b := 11) (e := 21595735925402687194294341975064147264386514)
        (c := 71919068442981945001304191533577721199981652) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 151170151477818810360060393825449030850705599) (b := 11) (e := 13742741043438073669096399438677184622791418)
        (c := 54900456502842492096255667981047833312017729) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 151170151477818810360060393825449030850705599) (b := 11) (e := 154)
        (c := 25236506869975981863497784963887124780123806) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_172636312987669081431188969748662793231505794059 : Nat.Prime 172636312987669081431188969748662793231505794059 := by
  refine lucas_from_factors 172636312987669081431188969748662793231505794059 2 [(2, 1), (571, 1), (151170151477818810360060393825449030850705599, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_151170151477818810360060393825449030850705599
  · change (2 : ZMod 172636312987669081431188969748662793231505794059)^172636312987669081431188969748662793231505794058 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl
    · exact pow_ne_one (p := 172636312987669081431188969748662793231505794059) (b := 2) (e := 86318156493834540715594484874331396615752897029)
        (c := 172636312987669081431188969748662793231505794058) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 172636312987669081431188969748662793231505794059) (b := 2) (e := 302340302955637620720120787650898061701411198)
        (c := 72324866848345640127849888076157957867248791683) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 172636312987669081431188969748662793231505794059) (b := 2) (e := 1142)
        (c := 112590168711800986191129986599862106206614035115) (by decide) (by reduce_mod_char)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem prime_1035817877926014488587133818491976759389034764353 : Nat.Prime 1035817877926014488587133818491976759389034764353 := by
  refine lucas_from_factors 1035817877926014488587133818491976759389034764353 3 [(2, 6), (23, 1), (29, 1), (61, 1), (40879, 1), (23913791599, 1), (406910649418155548474076559, 1)] (by norm_num) ?_ ?_ ?_
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_23913791599
    · exact prime_406910649418155548474076559
  · change (3 : ZMod 1035817877926014488587133818491976759389034764353)^1035817877926014488587133818491976759389034764352 = 1
    reduce_mod_char
  · intro pe hpe
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hpe
    rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 517908938963007244293566909245988379694517382176)
        (c := 1035817877926014488587133818491976759389034764352) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 45035559909826716895092774717042467799523250624)
        (c := 532418040580480529627140381156817492440592802428) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 35717857859517740985763235120412991703070164288)
        (c := 805467152843935175360603942703039789107978338642) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 16980620949606794894871046204786504252279258432)
        (c := 927120828761776938383474758303029888210101607078) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 25338630541990129127110100992978711793073088)
        (c := 599328393087324891183605870052822243747740391379) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 43314665248204686781469589509739072448)
        (c := 830585006701992133187521285071347477752447876274) (by decide) (by reduce_mod_char)
    · exact pow_ne_one (p := 1035817877926014488587133818491976759389034764353) (b := 3) (e := 2545565910863079867328)
        (c := 658985238008029023440986352329456901594638057862) (by decide) (by reduce_mod_char)
end OMAProof.UnitaryMod976Primes

/- Component: LastCollisionCases.lean -/
/-!
# Literal-balance contradictions for q=53 and q=61

Neither endpoint assumes e%8=4 or a unitary-perfect
predicate; only the literal balance, prime support and displayed residue occur.
The cases were claimed by @usjpin, desk note 246107, with exact certificate paths
independently reconstructed here. The q=53 final parents were prior shared hints.
Generic forcing/collision proofs are retained from @justusklocke-cloud PR45805,
head ade4feb01d9d7f4469ca3549a744d986c2914e2d, blob
330babe0b21be1ece3d90c46bee4a02a35392366, through checked SmallCollisionCases.
Unused ternary-forcing helpers are omitted; namespaces/imports are local.
-/

namespace OMAProof.UnitaryMod976Cases
open Finset OMAProof.UnitaryMod976Primes
open scoped BigOperators
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem prime_mem_rhs {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^(m+1)*3^e*∏ p ∈ P, p) : r ∈ P := by
  rcases (Nat.Prime.dvd_mul hr).mp hd with ht | hp
  · rcases (Nat.Prime.dvd_mul hr).mp ht with ht | ht
    · exact (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow ht))).elim
    · exact (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow ht))).elim
  · obtain ⟨p, hp, hp'⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun p : ℕ => p)).mp hp
    exact ((Nat.prime_dvd_prime_iff_eq hr (hP p hp)).mp hp').symm ▸ hp
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : r ∈ P :=
  prime_mem_rhs hP hr hr2 hr3 (hE ▸ hd)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_two {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hd : r ∣ 2^m+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3 ((hd.mul_right _).mul_right _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_from_child {m e r p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hp : p ∈ P) (hd : r ∣ p+1) : r ∈ P :=
  force_from_left hP hE hr hr2 hr3
    ((hd.trans (Finset.dvd_prod_of_mem (fun x => x+1) hp)).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem square_in_left {m e r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (hleft : r*r ∣ (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1)) : False := by
  have hright : r*r ∣ 2^(m+1)*3^e*∏ p ∈ P, p := hE ▸ hleft
  have hrP := force_from_left hP hE hr hr2 hr3 ((dvd_mul_right r r).trans hleft)
  rw [← Finset.mul_prod_erase P (fun p : ℕ => p) hrP] at hright
  have hcancel : r*r ∣ r * (2^(m+1)*3^e*∏ p ∈ P.erase r, p) := by
    simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hright
  have hErase : r ∈ P.erase r := prime_mem_rhs
    (fun p hp => hP p (Finset.mem_of_mem_erase hp)) hr hr2 hr3
    (Nat.dvd_of_mul_dvd_mul_left hr.pos hcancel)
  exact Finset.notMem_erase r P hErase
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem collision {m e r a b : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r ≠ 3)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hda : r ∣ a+1) (hdb : r ∣ b+1) : False := by
  have hPair : ({a,b} : Finset ℕ) ⊆ P := by simp [Finset.insert_subset_iff, ha, hb]
  have hDiv : (a+1)*(b+1) ∣ ∏ p ∈ P, (p+1) := by
    simpa only [Finset.prod_pair hne] using
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p+1) hPair)
  exact square_in_left hP hE hr hr2 hr3 (((mul_dvd_mul hda hdb).trans hDiv).mul_left _)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem dvd_pow_add_one_of_odd_multiple {b d m r : ℕ}
    (hm : m % (2*d) = d) (hr : r ∣ b^d+1) : r ∣ b^m+1 := by
  have hIndex : m = d * (2*(m/(2*d))+1) := by
    have h := Nat.mod_add_div m (2*d)
    rw [hm] at h
    calc
      m = d + (2*d)*(m/(2*d)) := h.symm
      _ = d * (2*(m/(2*d))+1) := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.add_comm]
  have hOdd : Odd (2*(m/(2*d))+1) := ⟨m/(2*d), rfl⟩
  have hDiv : b^d+1 ∣ b^m+1 := by
    rw [hIndex, pow_mul]
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := b^d) (y := 1)
  exact hr.trans hDiv
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_43 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p) (hm : m % 16 = 8) : 43 ∈ P := by
  have p257 : 257 ∈ P := force_from_two hP hE (by norm_num) (by decide) (by decide)
    (dvd_pow_add_one_of_odd_multiple (d := 8) hm ⟨1, rfl⟩)
  exact force_from_child hP hE (by norm_num) (by decide) (by decide) p257 ⟨6, rfl⟩
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

private theorem force_root {m e D Q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hE : (2^m+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(m+1)*3^e*∏ p ∈ P, p)
    (hm : m % (2*D) = D) (hQ : Q.Prime) (hQ2 : Q ≠ 2) (hQ3 : Q ≠ 3)
    (hmod : (2 : ZMod Q)^D + 1 = 0) : Q ∈ P := by
  have hd : Q ∣ 2^D+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hmod
  exact force_from_two hP hE hQ hQ2 hQ3 (dvd_pow_add_one_of_odd_multiple hm hd)

section Cases
variable {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
  (hE : (2^a+1)*(1+3^e)*∏ p ∈ P, (p+1) = 2^(a+1)*3^e*∏ p ∈ P, p)
include hP hE
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in

theorem exclude_q61 (hD : a % 976 = 488) : False := by
  have pRoot : 1035817877926014488587133818491976759389034764353 ∈ P := force_root (D := 488) hP hE hD
    prime_1035817877926014488587133818491976759389034764353 (by decide) (by decide) (by reduce_mod_char)
  have pChild : 172636312987669081431188969748662793231505794059 ∈ P := force_from_child hP hE
    prime_172636312987669081431188969748662793231505794059 (by decide) (by decide) pRoot ⟨6, rfl⟩
  have hm : a % 16 = 8 := by omega
  exact collision hP hE (r := 11) (by norm_num) (by decide) (by decide)
    (force_43 hP hE hm) pChild (by decide) ⟨4, rfl⟩ ⟨15694210271606280130108088158969344839227799460, rfl⟩

end Cases
end OMAProof.UnitaryMod976Cases

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n hn hiff he _ _ _ _ _ hres _ _ _
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hnot : ¬ 2 ≤ n.factorization r := fun htwo =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr htwo⟩)
    omega
  have h3sq := (hiff 3).mpr rfl
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num)).trans h3sq.2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, hbalance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn h3pf (by norm_num) hs
  rw [he, Nat.factorization_def n Nat.prime_two] at hbalance
  exact (OMAProof.UnitaryMod976Cases.exclude_q61 (fun p hp => (hP p hp).1) hbalance hres).elim
