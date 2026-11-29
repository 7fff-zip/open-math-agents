import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4
import Mathlib

/-!For an arbitrary unitary-perfect number whose only repeated odd prime is 19,
29 binary heights of v₁₉(n) and 52 odd divisors at its first three remaining heights are impossible.
Each obstruction follows from a repeated prime divisor in one or two independently forced ordinary successors. -/

/- Recursive Lucas certificates and modular exponentiation for the repeated-19 prime paths. -/
namespace Supplier19Cert

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)



private structure Certificate where
  p : ℕ
  generator : ℕ
  factors : List ℕ

private def valid (known : List ℕ) (c : Certificate) : Bool :=
  decide (1<c.p ∧ c.factors.prod=c.p-1 ∧ modPower c.generator (c.p-1) c.p=1 ∧
    c.factors.all (fun d => decide (d∈known ∧ modPower c.generator ((c.p-1)/d) c.p≠1))=true)

private def verify : List ℕ → List Certificate → Bool
  | _, [] => true
  | known, c::rest => valid known c && verify (c.p::known) rest

private theorem valid_prime {known : List ℕ} {c : Certificate}
    (pr : ∀ p∈known, Nat.Prime p) (v : valid known c=true) : c.p.Prime := by
  have h := of_decide_eq_true (show decide _ = true from v)
  have each := fun d hd => of_decide_eq_true (List.all_eq_true.mp h.2.2.2 d hd)
  exact prime_from_factors c.p c.generator c.factors h.1 h.2.1
    (fun d hd => pr d (each d hd).1) h.2.2.1 (fun d hd => (each d hd).2)

private theorem verify_sound {known : List ℕ} {l : List Certificate}
    (pr : ∀ p∈known, Nat.Prime p) (ok : verify known l=true) : ∀ c∈l, c.p.Prime := by
  induction l generalizing known with
  | nil => simp
  | cons c rest ih =>
    obtain ⟨v,next⟩ := Bool.and_eq_true_iff.mp (show (valid known c && verify (c.p::known) rest) = true from ok)
    have cp := valid_prime pr v
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hr
    · exact cp
    · apply ih (known:=c.p::known) _ next x hr
      intro y hy
      rcases List.mem_cons.mp hy with rfl|inSeed
      · exact cp
      · exact pr y inSeed

private def seed : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,227,229,241,251,257,263,269,271,281,293,307,331,349,353,367,373,379,383,401,409,419,421,433,439,449,457,463,487,499,557,569,571,577,601,613,617,619,631,643,653,659,661,683,691,727,761,769,773,787,809,823,829,877,919,967,991,1021,1061,1087,1091,1093,1163,1193]
private def certificates : List Certificate := [⟨1237,2,[2,2,3,103]⟩,⟨1279,3,[2,3,3,71]⟩,⟨1291,2,[2,3,5,43]⟩,⟨1319,13,[2,659]⟩,⟨1361,3,[2,2,2,2,5,17]⟩,⟨1381,2,[2,2,3,5,23]⟩,⟨1429,6,[2,2,3,7,17]⟩,⟨1531,2,[2,3,3,5,17]⟩,⟨1583,5,[2,7,113]⟩,⟨1621,2,[2,2,3,3,3,3,5]⟩,⟨1657,11,[2,2,2,3,3,23]⟩,⟨1693,2,[2,2,3,3,47]⟩,⟨1741,2,[2,2,3,5,29]⟩,⟨1789,6,[2,2,3,149]⟩,⟨1889,3,[2,2,2,2,2,59]⟩,⟨1973,2,[2,2,17,29]⟩,⟨1997,2,[2,2,499]⟩,⟨2113,5,[2,2,2,2,2,2,3,11]⟩,⟨2179,7,[2,3,3,11,11]⟩,⟨2351,13,[2,5,5,47]⟩,⟨2473,5,[2,2,2,3,103]⟩,⟨2503,3,[2,3,3,139]⟩,⟨2551,6,[2,3,5,5,17]⟩,⟨2789,2,[2,2,17,41]⟩,⟨2851,2,[2,3,5,5,19]⟩,⟨3037,2,[2,2,3,11,23]⟩,⟨3067,2,[2,3,7,73]⟩,⟨3167,5,[2,1583]⟩,⟨3299,2,[2,17,97]⟩,⟨3517,2,[2,2,3,293]⟩,⟨3697,5,[2,2,2,2,3,7,11]⟩,⟨3769,7,[2,2,2,3,157]⟩,⟨3947,2,[2,1973]⟩,⟨4019,2,[2,7,7,41]⟩,⟨4021,2,[2,2,3,5,67]⟩,⟨4027,3,[2,3,11,61]⟩,⟨4093,2,[2,2,3,11,31]⟩,⟨4153,5,[2,2,2,3,173]⟩,⟨4231,3,[2,3,3,5,47]⟩,⟨4339,10,[2,3,3,241]⟩,⟨4349,2,[2,2,1087]⟩,⟨4357,2,[2,2,3,3,11,11]⟩,⟨4373,2,[2,2,1093]⟩,⟨4703,5,[2,2351]⟩,⟨4721,6,[2,2,2,2,5,59]⟩,⟨4723,2,[2,3,787]⟩,⟨4817,3,[2,2,2,2,7,43]⟩,⟨5261,2,[2,2,5,263]⟩,⟨5501,2,[2,2,5,5,5,11]⟩,⟨5503,3,[2,3,7,131]⟩,⟨5869,2,[2,2,3,3,163]⟩,⟨5903,5,[2,13,227]⟩,⟨6011,2,[2,5,601]⟩,⟨6073,10,[2,2,2,3,11,23]⟩,⟨7477,2,[2,2,3,7,89]⟩,⟨7537,7,[2,2,2,2,3,157]⟩,⟨7681,17,[2,2,2,2,2,2,2,2,2,3,5]⟩,⟨8081,3,[2,2,2,2,5,101]⟩,⟨8353,5,[2,2,2,2,2,3,3,29]⟩,⟨8513,5,[2,2,2,2,2,2,7,19]⟩,⟨8677,2,[2,2,3,3,241]⟩,⟨8699,2,[2,4349]⟩,⟨8999,7,[2,11,409]⟩,⟨9127,3,[2,3,3,3,13,13]⟩,⟨10099,2,[2,3,3,3,11,17]⟩,⟨10193,3,[2,2,2,2,7,7,13]⟩,⟨10337,3,[2,2,2,2,2,17,19]⟩,⟨10711,3,[2,3,3,5,7,17]⟩,⟨10909,2,[2,2,3,3,3,101]⟩,⟨11003,2,[2,5501]⟩,⟨11909,2,[2,2,13,229]⟩,⟨12911,23,[2,5,1291]⟩,⟨13249,7,[2,2,2,2,2,2,3,3,23]⟩,⟨14479,3,[2,3,19,127]⟩,⟨14741,2,[2,2,5,11,67]⟩,⟨15073,5,[2,2,2,2,2,3,157]⟩,⟨16087,5,[2,3,7,383]⟩,⟨16787,2,[2,7,11,109]⟩,⟨16829,2,[2,2,7,601]⟩,⟨16987,3,[2,3,19,149]⟩,⟨17443,2,[2,3,3,3,17,19]⟩,⟨17539,3,[2,3,37,79]⟩,⟨17707,3,[2,3,13,227]⟩,⟨18049,13,[2,2,2,2,2,2,2,3,47]⟩,⟨19069,2,[2,2,3,7,227]⟩,⟨19819,3,[2,3,3,3,367]⟩,⟨20047,3,[2,3,13,257]⟩,⟨20773,2,[2,2,3,3,577]⟩,⟨21517,5,[2,2,3,11,163]⟩,⟨23071,3,[2,3,5,769]⟩,⟨25913,3,[2,2,2,41,79]⟩,⟨28687,6,[2,3,7,683]⟩,⟨29017,5,[2,2,2,3,3,13,31]⟩,⟨32059,2,[2,3,3,13,137]⟩,⟨32771,2,[2,5,29,113]⟩,⟨35419,2,[2,3,5903]⟩,⟨36097,5,[2,2,2,2,2,2,2,2,3,47]⟩,⟨36187,3,[2,3,37,163]⟩,⟨37861,2,[2,2,3,5,631]⟩,⟨37951,3,[2,3,5,5,11,23]⟩,⟨37967,5,[2,41,463]⟩,⟨38833,5,[2,2,2,2,3,809]⟩,⟨42899,2,[2,89,241]⟩,⟨45659,2,[2,37,617]⟩,⟨56489,3,[2,2,2,23,307]⟩,⟨59999,7,[2,131,229]⟩,⟨60089,3,[2,2,2,7,29,37]⟩,⟨61441,17,[2,2,2,2,2,2,2,2,2,2,2,2,3,5]⟩,⟨65537,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]⟩,⟨65543,5,[2,32771]⟩,⟨66037,2,[2,2,3,5503]⟩,⟨73061,2,[2,2,5,13,281]⟩,⟨78427,3,[2,3,3,4357]⟩,⟨83221,7,[2,2,3,5,19,73]⟩,⟨88463,5,[2,11,4021]⟩,⟨93083,2,[2,11,4231]⟩,⟨104659,2,[2,3,17443]⟩,⟨114319,6,[2,3,3,3,29,73]⟩,⟨114749,2,[2,2,28687]⟩,⟨119429,2,[2,2,73,409]⟩,⟨144511,6,[2,3,5,4817]⟩,⟨151681,11,[2,2,2,2,2,2,2,3,5,79]⟩,⟨153353,3,[2,2,2,29,661]⟩,⟨170063,5,[2,23,3697]⟩,⟨174101,2,[2,2,5,5,1741]⟩,⟨175069,2,[2,2,3,3,3,1621]⟩,⟨176927,5,[2,88463]⟩,⟨199261,6,[2,2,3,3,3,3,3,5,41]⟩,⟨209317,5,[2,2,3,17443]⟩,⟨217121,3,[2,2,2,2,2,5,23,59]⟩,⟨254753,3,[2,2,2,2,2,19,419]⟩,⟨359353,10,[2,2,2,3,3,7,23,31]⟩,⟨410489,3,[2,2,2,13,3947]⟩,⟨434243,2,[2,217121]⟩,⟨436463,5,[2,13,16787]⟩,⟨515687,5,[2,401,643]⟩,⟨533737,5,[2,2,2,3,3,3,7,353]⟩,⟨557057,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,17]⟩,⟨563377,15,[2,2,2,2,3,11,11,97]⟩,⟨868487,5,[2,434243]⟩,⟨955061,2,[2,2,5,17,53,53]⟩,⟨1013531,2,[2,5,7,14479]⟩,⟨1020379,3,[2,3,170063]⟩,⟨1254833,3,[2,2,2,2,78427]⟩,⟨1409731,2,[2,3,5,7,7,7,137]⟩,⟨1503583,3,[2,3,17,14741]⟩,⟨1582573,2,[2,2,3,43,3067]⟩,⟨2041159,6,[2,3,7,23,2113]⟩,⟨2266619,2,[2,103,11003]⟩,⟨2442017,3,[2,2,2,2,2,17,67,67]⟩,⟨3057037,2,[2,2,3,254753]⟩,⟨3188177,3,[2,2,2,2,199261]⟩,⟨3473947,2,[2,3,3,7,79,349]⟩,⟨4125497,3,[2,2,2,515687]⟩,⟨4860241,19,[2,2,2,2,3,5,7,11,263]⟩,⟨5114269,2,[2,2,3,3,19,7477]⟩,⟨6582727,5,[2,3,3,31,47,251]⟩,⟨6755717,2,[2,2,11,19,8081]⟩,⟨7388803,5,[2,3,3,410489]⟩,⟨12183673,5,[2,2,2,3,373,1361]⟩,⟨12448673,3,[2,2,2,2,2,43,83,109]⟩,⟨13128701,2,[2,2,5,5,13,10099]⟩,⟨13599713,3,[2,2,2,2,2,7,109,557]⟩,⟨13631489,15,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,13]⟩,⟨14155777,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3]⟩,⟨18779867,2,[2,7,17,19,4153]⟩,⟨23068673,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,11]⟩,⟨23258113,17,[2,2,2,2,2,2,2,2,2,2,3,67,113]⟩,⟨25049627,2,[2,7,379,4721]⟩,⟨26116837,5,[2,2,3,41,109,487]⟩,⟨26988349,6,[2,2,3,43,193,271]⟩,⟨28311553,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3]⟩,⟨35646469,7,[2,2,3,11,13,20773]⟩,⟨35884601,3,[2,2,2,5,5,23,29,269]⟩,⟨36085991,7,[2,5,401,8999]⟩,⟨37981753,7,[2,2,2,3,1582573]⟩,⟨41069227,2,[2,3,11,61,101,101]⟩,⟨42876109,6,[2,2,3,3,3,11,11,17,193]⟩,⟨46042019,2,[2,11,17,307,401]⟩,⟨52166657,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,199]⟩,⟨65827271,11,[2,5,6582727]⟩,⟨70254593,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,67]⟩,⟨74692039,3,[2,3,12448673]⟩,⟨85848563,2,[2,4703,9127]⟩,⟨91575637,2,[2,2,3,127,60089]⟩,⟨102090143,5,[2,7,11,433,1531]⟩,⟨112270619,2,[2,17,103,32059]⟩,⟨136816129,11,[2,2,2,2,2,2,2,2,2,3,3,3,3,3299]⟩,⟨140266897,20,[2,2,2,2,3,7,11,37951]⟩,⟨186646529,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,89]⟩,⟨223571087,5,[2,23,4860241]⟩,⟨230686721,6,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11]⟩,⟨246415361,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,47]⟩,⟨262982861,2,[2,2,5,7,17,47,2351]⟩,⟨366302549,2,[2,2,91575637]⟩,⟨394963627,2,[2,3,65827271]⟩,⟨399507457,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,127]⟩,⟨415236097,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,11]⟩,⟨635437057,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,101]⟩,⟨645922817,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,11]⟩,⟨659344589,2,[2,2,7,7,23,37,59,67]⟩,⟨666894337,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,53]⟩,⟨683671553,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,163]⟩,⟨732605099,2,[2,366302549]⟩,⟨799014913,13,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,127]⟩,⟨897581057,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,107]⟩,⟨950009857,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,151]⟩,⟨1012924417,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,23]⟩,⟨1133510657,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,23,47]⟩,⟨1166159039,11,[2,11,11,1889,2551]⟩,⟨1202373173,2,[2,2,7,7,11,13,42899]⟩,⟨1209139201,31,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,5,41]⟩,⟨1214251009,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,193]⟩,⟨1709178881,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,163]⟩,⟨2130706433,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,127]⟩,⟨2191178753,3,[2,2,2,2,2,2,2,2,2,2,7,29,83,127]⟩,⟨2369781761,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,113]⟩,⟨2403336193,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,191]⟩,⟨2629828609,13,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,11,19]⟩,⟨2898232289,3,[2,2,2,2,2,7,139,93083]⟩,⟨3448032461,2,[2,2,5,1193,144511]⟩,⟨4106223617,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,11,89]⟩,⟨4395630593,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,131]⟩,⟨4882169857,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,97]⟩,⟨4977590273,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,47,101]⟩,⟨5791223479,3,[2,3,16087,59999]⟩,⟨6593445889,17,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,131]⟩,⟨8378122241,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,17,47]⟩,⟨9383751563,2,[2,17,307,773,1163]⟩,⟨11135877121,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,59]⟩,⟨12636389377,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,13,103]⟩,⟨13514047489,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,179]⟩,⟨14361296897,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,107]⟩,⟨14615052289,13,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,23,101]⟩,⟨20243808257,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,7,197]⟩,⟨24817696769,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,61,97]⟩,⟨29230104577,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,23,101]⟩,⟨29616504833,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,56489]⟩,⟨34480324609,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,97,113]⟩,⟨38201016277,2,[2,2,3,3,19,53,421,2503]⟩,⟨42135453697,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,43,89]⟩,⟨42618852347,2,[2,7,71,42876109]⟩,⟨44908412929,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,43,83]⟩,⟨58334380033,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,19,61]⟩,⟨69737644033,11,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,3167]⟩,⟨78722891777,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,137,137]⟩,⟨84270907393,10,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,43,89]⟩,⟨123601944577,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,11,19,47]⟩,⟨135782203393,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,11,109]⟩,⟨141086076539,6,[2,11,29,41,919,5869]⟩,⟨191283331073,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,197,463]⟩,⟨198084395009,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,83,569]⟩,⟨206158430209,22,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3]⟩,⟨544830652417,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,31,37,151]⟩,⟨656862609409,13,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,17,71,173]⟩,⟨897484062721,19,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,7,17,137]⟩,⟨1169340497921,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,7,89,179]⟩,⟨1396216692737,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,83221]⟩,⟨1612680527873,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,31,79,157]⟩,⟨1671522942977,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3188177]⟩,⟨1731777789953,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,73,101]⟩,⟨1794968125441,29,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,7,17,137]⟩,⟨1820407627777,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,199,727]⟩,⟨2121784098817,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,47,113,127]⟩,⟨2345467379713,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,53,3517]⟩,⟨3141385388033,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,127,571,661]⟩,⟨3268304437249,7,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,43,4027]⟩,⟨3901455554561,3,[2,2,2,2,2,2,2,2,2,2,2,5,17707,21517]⟩,⟨4190030797741,10,[2,2,3,5,10337,6755717]⟩,⟨5773052608513,10,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,65543]⟩,⟨5842672795649,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,13,29,41,23071]⟩,⟨6989491784909,2,[2,2,41,42618852347]⟩,⟨9391661820587,2,[2,8353,8513,66037]⟩,⟨24325362023177,3,[2,2,2,35419,85848563]⟩,⟨29109174403073,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,19,45659]⟩,⟨33614758674433,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,13,43,59]⟩,⟨37566647282347,2,[2,3,7,13,59,1166159039]⟩,⟨50508815400961,17,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,7]⟩,⟨56153088196609,14,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,13,157,4373]⟩,⟨69894917849089,13,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,109,16987]⟩,⟨151812746813957,2,[2,2,37,3067,17539,19069]⟩,⟨225399883694081,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,41]⟩,⟨310062279032833,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,47]⟩,⟨3774134952401921,3,[2,2,2,2,2,2,2,2,2,2,5,71,139,74692039]⟩,⟨9509784532697089,31,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,191,631,19819]⟩,⟨9970709751942853,2,[2,2,3,11,11,1789,4019,955061]⟩,⟨22771912022093551,11,[2,3,5,5,151812746813957]⟩,⟨40136847338242049,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,151,967]⟩,⟨210401067622465537,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,2041159]⟩,⟨259238453550514177,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,307]⟩,⟨362574954375413761,13,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,229]⟩,⟨420802135244931073,5,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,2041159]⟩,⟨455438240441871019,2,[2,3,613,1997,4723,13128701]⟩,⟨2732629442651226113,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,38833]⟩]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 6500000 in
private theorem verified : verify seed certificates=true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem number_prime (p : ℕ) (mem : p ∈ seed ++ certificates.map Certificate.p) : p.Prime := by
  have sp : seed.all (fun q => decide q.Prime)=true := by decide +kernel
  have primes : ∀ q ∈ seed, q.Prime := fun q h => of_decide_eq_true (List.all_eq_true.mp sp q h)
  rcases List.mem_append.mp mem with h|h
  · exact primes p h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact verify_sound primes verified c hc

private def known : List ℕ := seed ++ certificates.map Certificate.p

theorem known_prime {q : ℕ} (mem : q∈known) : q.Prime := number_prime q mem

private def oddDivisorOK (k d q : ℕ) : Bool := decide ((modPower 19 (2^k*d) q + 1) % q = 0)

theorem divides_odd_power (k d q : ℕ) (check : oddDivisorOK k d q=true) : q ∣ 19^(2^k*d)+1 := by
  have residue := of_decide_eq_true (show decide ((modPower 19 (2^k*d) q + 1) % q = 0)=true from check)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
  have h : ((modPower 19 (2^k*d) q + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.dvd_of_mod_eq_zero residue)
  simpa only [Nat.cast_add,Nat.cast_one,cast_modPower,Nat.cast_ofNat] using h

end Supplier19Cert

namespace Supplier19
open Finset Supplier19Cert
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private def ordinarySupport (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).erase 19

private structure Suppliers (e : ℕ) (P : Finset ℕ) : Prop where
  seed : ∀ q : ℕ, q.Prime → q≠2 → q≠19 → q ∣ 1+19^e → q∈P
  next : ∀ {p : ℕ}, p∈P → ∀ q : ℕ, q.Prime → q≠2 → q≠19 → q∣p+1 → q∈P
  square : ∀ {p : ℕ},p∈P → ∀ q : ℕ,q.Prime → q≠2 → q≠19 → q^2∣p+1 → False
  collide : ∀ {p r : ℕ},p∈P → r∈P → p≠r → ∀ q : ℕ,
    q.Prime → q≠2 → q≠19 → q∣p+1 → q∣r+1 → False

private theorem suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) :
    Suppliers (n.factorization 19) (ordinarySupport n) := by
  classical
  obtain ⟨dv19,simple⟩ := simple_of_unique_repeated hn.2.ne' unique
  have m19 : 19∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,dv19,hn.2.ne'⟩
  let F := fun p : ℕ => 1+p^(n.factorization p)
  have eqn : (∏ p ∈ n.primeFactors,F p)=2*n := prod_eq_two_mul hn
  have source {p q : ℕ} (pIn : p∈n.primeFactors) (qp : q.Prime) (q2 : q≠2)
      (q19 : q≠19) (div : q∣F p) : q∈ordinarySupport n := by
    have hd := div.trans (Finset.dvd_prod_of_mem F pIn)
    rw [eqn] at hd
    have nd : ¬q∣2 := fun d => q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d)
    have mq := Nat.mem_primeFactors.mpr ⟨qp,(qp.dvd_mul.mp hd).resolve_left nd,hn.2.ne'⟩
    exact Finset.mem_erase.mpr ⟨q19,Finset.mem_erase.mpr ⟨q2,mq⟩⟩
  have ordinary {p : ℕ} (hp : p∈ordinarySupport n) : p ∈ n.primeFactors ∧ F p=p+1 := by
    obtain ⟨p19,mem⟩ := Finset.mem_erase.mp hp
    obtain ⟨p2,pIn⟩ := Finset.mem_erase.mp mem
    exact ⟨pIn,by simp only [F,simple p pIn p2 p19,pow_one,Nat.add_comm 1]⟩
  have impossible {q : ℕ} (qp : q.Prime) (q2 : q≠2) (q19 : q≠19)
      (s : q^2 ∣ 2*n) : False := by
    have cop : Nat.Coprime q 2 := (Nat.coprime_primes qp Nat.prime_two).mpr q2
    exact q19 ((unique q).mp ⟨qp,q2,(cop.pow_left 2).dvd_of_dvd_mul_left s⟩)
  refine ⟨fun q qp q2 q19 h => source m19 qp q2 q19 h,?_,?_,?_⟩
  · intro p pm q qp q2 q19 h
    exact source (ordinary pm).1 qp q2 q19 (by rwa [(ordinary pm).2])
  · intro p pm q qp q2 q19 h
    have d := Finset.dvd_prod_of_mem F (ordinary pm).1
    rw [(ordinary pm).2,eqn] at d
    exact impossible qp q2 q19 (h.trans d)
  · intro p r pm rm pr q qp q2 q19 hp hr
    have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h|h
      · exact h ▸ (ordinary pm).1
      · exact (Finset.mem_singleton.mp h) ▸ (ordinary rm).1
    have d := Finset.prod_dvd_prod_of_subset ({p,r} : Finset ℕ) n.primeFactors F sub
    rw [Finset.prod_pair pr,(ordinary pm).2,(ordinary rm).2,eqn] at d
    have sq : q^2 ∣ (p+1)*(r+1) := by simpa only [pow_two] using mul_dvd_mul hp hr
    exact impossible qp q2 q19 (sq.trans d)

private def ordinary (q : ℕ) : Bool := decide (q∈known ∧ q≠2 ∧ q≠19)

private def lastPrime (q : ℕ) : List ℕ → ℕ
  | [] => q
  | r::xs => lastPrime r xs

private def validEdges (q : ℕ) : List ℕ → Bool
  | [] => true
  | r::xs => ordinary r && decide (r∣q+1) && validEdges r xs

private theorem edges_sound {e : ℕ} {P : Finset ℕ} (g : Suppliers e P) (q : ℕ) (xs : List ℕ)
    (ok : validEdges q xs=true) (hq : q∈P) : lastPrime q xs ∈ P := by
  induction xs generalizing q with
  | nil => exact hq
  | cons r rs ih =>
    simp only [validEdges,ordinary,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ih r ok.2 (g.next hq r (known_prime ok.1.1.1) ok.1.1.2.1 ok.1.1.2.2 ok.1.2)

private structure Path where
  root : ℕ
  rest : List ℕ

private def validPath (h d : ℕ) (v : Path) : Bool :=
  ordinary v.root && oddDivisorOK h d v.root && validEdges v.root v.rest

private theorem path_sound {e h d : ℕ} {P : Finset ℕ} (g : Suppliers e P)
    (he : e%(2*(2^h*d))=2^h*d) (p : Path) (ok : validPath h d p=true) :
    lastPrime p.root p.rest ∈ P := by
  simp only [validPath,ordinary,Bool.and_eq_true,decide_eq_true_eq] at ok
  have dv : p.root∣1+19^(2^h*d) := by
    simpa only [Nat.add_comm 1] using divides_odd_power h d p.root ok.1.2
  exact edges_sound g p.root p.rest ok.2 (g.seed _ (known_prime ok.1.1.1)
    ok.1.1.2.1 ok.1.1.2.2 (dv.trans (one_add_pow_dvd_of_odd_mul he)))

private structure Row where
  height : ℕ
  divisor : ℕ
  squaredPrime : ℕ
  first : Path
  second : Path

private def validRow (r : Row) : Bool :=
  validPath r.height r.divisor r.first && validPath r.height r.divisor r.second &&
    ordinary r.squaredPrime && decide (Odd r.divisor) &&
      (let p := lastPrime r.first.root r.first.rest
       let s := lastPrime r.second.root r.second.rest
       decide (if p=s then r.squaredPrime^2∣p+1 else r.squaredPrime∣p+1 ∧ r.squaredPrime∣s+1))

private def rows : List Row := [
  ⟨1,1,7,⟨181,[]⟩,⟨181,[13]⟩⟩,
  ⟨2,1,3,⟨17,[]⟩,⟨17,[]⟩⟩,
  ⟨3,1,5,⟨563377,[2789]⟩,⟨15073,[7537,3769]⟩⟩,
  ⟨4,1,7,⟨97,[]⟩,⟨97,[]⟩⟩,
  ⟨5,1,5,⟨151681,[149]⟩,⟨151681,[149]⟩⟩,
  ⟨6,1,5,⟨36097,[18049]⟩,⟨36097,[18049]⟩⟩,
  ⟨7,1,11,⟨136816129,[]⟩,⟨257,[43]⟩⟩,
  ⟨8,1,11,⟨23258113,[]⟩,⟨3774134952401921,[257,43]⟩⟩,
  ⟨9,1,3,⟨2191178753,[]⟩,⟨2191178753,[]⟩⟩,
  ⟨10,1,53,⟨3901455554561,[]⟩,⟨5842672795649,[421,211]⟩⟩,
  ⟨11,1,31,⟨61441,[]⟩,⟨61441,[991]⟩⟩,
  ⟨12,1,7,⟨3141385388033,[20047]⟩,⟨3141385388033,[26116837,163,41]⟩⟩,
  ⟨13,1,11,⟨9509784532697089,[174101,29017]⟩,⟨9509784532697089,[174101,29017,1319]⟩⟩,
  ⟨14,1,7,⟨65537,[331,83]⟩,⟨557057,[409,41]⟩⟩,
  ⟨15,1,3,⟨1209139201,[47]⟩,⟨1209139201,[761]⟩⟩,
  ⟨16,1,7,⟨29616504833,[]⟩,⟨29616504833,[]⟩⟩,
  ⟨17,1,3,⟨52166657,[]⟩,⟨52166657,[37967]⟩⟩,
  ⟨18,1,7,⟨1671522942977,[]⟩,⟨1671522942977,[]⟩⟩,
  ⟨19,3,13,⟨28311553,[14155777]⟩,⟨28311553,[14155777]⟩⟩,
  ⟨19,5,3,⟨246415361,[]⟩,⟨246415361,[41069227,89]⟩⟩,
  ⟨19,7,29,⟨69737644033,[]⟩,⟨69737644033,[1202373173,1381,691,173]⟩⟩,
  ⟨19,13,17,⟨13631489,[16829]⟩,⟨12636389377,[114749]⟩⟩,
  ⟨19,43,7,⟨84270907393,[42135453697,13]⟩,⟨84270907393,[42135453697,419]⟩⟩,
  ⟨19,47,5,⟨1133510657,[26988349]⟩,⟨1133510657,[26988349]⟩⟩,
  ⟨19,61,7,⟨58334380033,[]⟩,⟨58334380033,[3057037,7681,167]⟩⟩,
  ⟨19,67,3,⟨70254593,[]⟩,⟨70254593,[]⟩⟩,
  ⟨19,97,5,⟨34480324609,[]⟩,⟨34480324609,[3448032461,1013531,89]⟩⟩,
  ⟨19,101,3,⟨4977590273,[]⟩,⟨4977590273,[]⟩⟩,
  ⟨19,107,37,⟨897581057,[13599713,2266619]⟩,⟨897581057,[13599713,2266619,1021,73]⟩⟩,
  ⟨19,113,31,⟨2369781761,[394963627,6073,3037]⟩,⟨2121784098817,[36085991,1503583,2473,1237,619]⟩⟩,
  ⟨19,127,41,⟨799014913,[399507457,163]⟩,⟨799014913,[399507457,175069]⟩⟩,
  ⟨19,137,13,⟨1794968125441,[897484062721]⟩,⟨1794968125441,[897484062721,10909,1091]⟩⟩,
  ⟨19,151,3,⟨544830652417,[41]⟩,⟨544830652417,[436463]⟩⟩,
  ⟨19,157,11,⟨56153088196609,[37861]⟩,⟨56153088196609,[5114269,73061]⟩⟩,
  ⟨19,163,3,⟨1709178881,[]⟩,⟨1709178881,[71]⟩⟩,
  ⟨19,173,7,⟨656862609409,[]⟩,⟨656862609409,[9383751563,163,41]⟩⟩,
  ⟨19,193,7,⟨1214251009,[]⟩,⟨1214251009,[1020379,163,41]⟩⟩,
  ⟨19,197,5,⟨20243808257,[8699]⟩,⟨20243808257,[8699]⟩⟩,
  ⟨20,5,7,⟨230686721,[]⟩,⟨230686721,[8677,4339]⟩⟩,
  ⟨20,7,5,⟨5773052608513,[12911,269]⟩,⟨5773052608513,[223571087,119429]⟩⟩,
  ⟨20,11,3,⟨23068673,[]⟩,⟨23068673,[]⟩⟩,
  ⟨20,19,5,⟨2629828609,[]⟩,⟨2629828609,[262982861,179]⟩⟩,
  ⟨20,23,7,⟨1012924417,[46042019,97]⟩,⟨1012924417,[46042019,97]⟩⟩,
  ⟨20,43,5,⟨3268304437249,[]⟩,⟨3268304437249,[]⟩⟩,
  ⟨20,47,5,⟨8378122241,[209317,104659]⟩,⟨123601944577,[631,79]⟩⟩,
  ⟨20,53,3,⟨2345467379713,[10193]⟩,⟨2345467379713,[11909]⟩⟩,
  ⟨20,59,5,⟨11135877121,[457,229]⟩,⟨11135877121,[12183673,653,109]⟩⟩,
  ⟨20,73,17,⟨1731777789953,[]⟩,⟨1731777789953,[373]⟩⟩,
  ⟨20,83,5,⟨44908412929,[]⟩,⟨44908412929,[13249]⟩⟩,
  ⟨20,89,7,⟨186646529,[]⟩,⟨4106223617,[]⟩⟩,
  ⟨20,101,3,⟨635437057,[43,11]⟩,⟨635437057,[7388803,1061]⟩⟩,
  ⟨20,151,5,⟨950009857,[59]⟩,⟨950009857,[4093,89]⟩⟩,
  ⟨20,163,5,⟨683671553,[37981753,157,79]⟩,⟨683671553,[37981753,1657,829]⟩⟩,
  ⟨20,179,7,⟨1169340497921,[83]⟩,⟨1169340497921,[102090143,13]⟩⟩,
  ⟨20,191,31,⟨2403336193,[]⟩,⟨2403336193,[61]⟩⟩,
  ⟨20,197,11,⟨191283331073,[]⟩,⟨191283331073,[2898232289,5261,877,439]⟩⟩,
  ⟨21,11,5,⟨415236097,[449]⟩,⟨415236097,[449]⟩⟩,
  ⟨21,19,7,⟨29109174403073,[38201016277,176927,97]⟩,⟨29109174403073,[38201016277,176927,97]⟩⟩,
  ⟨21,53,3,⟨666894337,[11]⟩,⟨666894337,[23]⟩⟩,
  ⟨21,59,7,⟨33614758674433,[]⟩,⟨33614758674433,[25913]⟩⟩,
  ⟨21,83,5,⟨198084395009,[]⟩,⟨198084395009,[139]⟩⟩,
  ⟨21,97,353,⟨24817696769,[]⟩,⟨4882169857,[359353]⟩⟩,
  ⟨21,101,5,⟨29230104577,[14615052289]⟩,⟨29230104577,[14615052289,35646469]⟩⟩,
  ⟨21,109,23,⟨135782203393,[229]⟩,⟨69894917849089,[6989491784909]⟩⟩,
  ⟨21,127,7,⟨2130706433,[1254833]⟩,⟨2130706433,[1254833,433]⟩⟩,
  ⟨21,131,2442017,⟨4395630593,[732605099]⟩,⟨6593445889,[659344589]⟩⟩,
  ⟨21,137,3,⟨78722891777,[]⟩,⟨78722891777,[257]⟩⟩,
  ⟨21,157,11,⟨1612680527873,[2179,109]⟩,⟨1612680527873,[114319,1429]⟩⟩,
  ⟨21,179,17,⟨13514047489,[]⟩,⟨13514047489,[]⟩⟩,
  ⟨21,199,23,⟨1820407627777,[2851]⟩,⟨1820407627777,[18779867]⟩⟩,
  ⟨22,1,7,⟨645922817,[35884601,13]⟩,⟨645922817,[35884601,153353,419]⟩⟩,
  ⟨23,1,7,⟨1396216692737,[]⟩,⟨1396216692737,[140266897,4125497,13]⟩⟩,
  ⟨26,1,7,⟨14361296897,[13]⟩,⟨14361296897,[3473947,868487,36187,83]⟩⟩,
  ⟨30,1,7,⟨40136847338242049,[24325362023177,97]⟩,⟨40136847338242049,[24325362023177,97]⟩⟩,
  ⟨32,1,7,⟨206158430209,[25049627,1693]⟩,⟨206158430209,[823,103,13]⟩⟩,
  ⟨34,1,13,⟨420802135244931073,[210401067622465537]⟩,⟨420802135244931073,[210401067622465537,5791223479,10711]⟩⟩,
  ⟨35,1,5,⟨50508815400961,[179]⟩,⟨50508815400961,[141086076539]⟩⟩,
  ⟨39,1,5,⟨225399883694081,[37566647282347,9391661820587,112270619]⟩,⟨225399883694081,[37566647282347,9391661820587,112270619,1279]⟩⟩,
  ⟨40,1,7,⟨310062279032833,[4190030797741,6011,167]⟩,⟨310062279032833,[4190030797741,533737,41]⟩⟩,
  ⟨43,1,7,⟨259238453550514177,[13]⟩,⟨259238453550514177,[9970709751942853,83]⟩⟩,
  ⟨44,1,179,⟨362574954375413761,[1409731,1789]⟩,⟨2732629442651226113,[455438240441871019,22771912022093551]⟩⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem verified : rows.all validRow=true := by decide +kernel

private theorem row_excludes {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) (r : Row) (mem : r∈rows) :
    n.factorization 19 % (2*(2^r.height*r.divisor))≠2^r.height*r.divisor := by
  intro he
  have g := suppliers hn unique
  have data := List.all_eq_true.mp verified r mem
  simp only [validRow,ordinary,Bool.and_eq_true,decide_eq_true_eq] at data
  obtain ⟨⟨⟨⟨left,right⟩,qp,q2,q19⟩,_⟩,collision⟩ := data
  let p := lastPrime r.first.root r.first.rest
  let s := lastPrime r.second.root r.second.rest
  have hp : p ∈ ordinarySupport n := path_sound g he r.first left
  have hs : s ∈ ordinarySupport n := path_sound g he r.second right
  change (if p=s then r.squaredPrime^2∣p+1 else r.squaredPrime∣p+1 ∧ r.squaredPrime∣s+1) at collision
  by_cases eq : p=s
  · rw [if_pos eq] at collision
    exact g.square hp r.squaredPrime (known_prime qp) q2 q19 collision
  · rw [if_neg eq] at collision
    exact g.collide hp hs eq r.squaredPrime (known_prime qp) q2 q19 collision.1 collision.2

private def heightRows : List Row := rows.filter (fun r => r.divisor=1)
private def oddRows (h : ℕ) : List Row := rows.filter (fun r => r.height=h ∧ r.divisor≠1)
private def oddFactors (h : ℕ) : List ℕ := (oddRows h).map Row.divisor

/-- The exclusion holds for every binary exponent of the unitary-perfect number. -/
theorem exclude {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    {k : ℕ} (hk : k ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,26,30,32,34,35,39,40,43,44] : List ℕ)) : n.factorization 19 % (2*2^k) ≠ 2^k := by
  change k∈heightRows.map Row.height at hk
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hk
  obtain ⟨inRows,one⟩ := List.mem_filter.mp mem
  have v : r.divisor=1 := of_decide_eq_true one
  simpa only [v,mul_one] using row_excludes hn unique r inRows

private theorem twice_dvd {a d : ℕ} (hd : 0<d) (ha : d∣a) (no : a%(2*d)≠d) : 2*d∣a := by
  obtain ⟨t,rfl⟩ := ha
  rcases Nat.even_or_odd t with ⟨b,bb⟩|⟨b,bb⟩
  · exact ⟨b,by rw [bb]; ring⟩
  · have eq : d*t=(2*d)*b+d := by rw [bb]; ring
    have less : d<2*d := by omega
    exact (no (by rw [eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt less])).elim

/-- The seed 19^e+1 supplies 5 when e is odd. Its successor supplies 3,
leaving no possible prime in the class 2 modulo 3 to divide 2^a+1. -/
theorem two_dvd_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) : 2∣n.factorization 19 := by
  classical
  by_contra hEven
  let e := n.factorization 19
  let m := n.factorization 2
  have he : e%2=1 := by change ¬2∣e at hEven; omega
  obtain ⟨d19,simple⟩ := simple_of_unique_repeated hn.2.ne' unique
  have d2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have m19 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),d19,hn.2.ne'⟩
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,hn.2.ne'⟩
  have mpos : 0 < m := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' d2
  let F := fun p : ℕ => 1+p^(n.factorization p)
  have eqn : (∏ p ∈ n.primeFactors,F p)=2*n := prod_eq_two_mul hn
  have impossible {q p r : ℕ} (qp : q.Prime) (q2 : q≠2) (q19 : q≠19)
      (pm : p∈n.primeFactors) (rm : r∈n.primeFactors) (nr : p≠r)
      (pd : q∣F p) (rd : q∣F r) : False := by
    have sub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h|h
      · exact h ▸ pm
      · exact (Finset.mem_singleton.mp h) ▸ rm
    have d := Finset.prod_dvd_prod_of_subset ({p,r} : Finset ℕ) n.primeFactors F sub
    rw [Finset.prod_pair nr,eqn] at d
    have sq : q^2∣F p*F r := by simpa only [pow_two] using mul_dvd_mul pd rd
    have cop : Nat.Coprime q 2 := (Nat.coprime_primes qp Nat.prime_two).mpr q2
    exact q19 ((unique q).mp ⟨qp,q2,(cop.pow_left 2).dvd_of_dvd_mul_left (sq.trans d)⟩)
  have seed5 : 5∣F 19 :=
    (by decide : 5∣1+19^1).trans (one_add_pow_dvd_of_odd_mul (z:=19) (e0:=1) he)
  have h5 := (suppliers hn unique).seed 5 (by decide) (by decide) (by decide) seed5
  have m5 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h5)
  have gives3 : 3∣F 5 := by
    change 3∣1+5^(n.factorization 5)
    rw [simple 5 m5 (by decide) (by decide)]
    decide
  have first : m%2≠1 := by
    intro hm
    have d3 : 3∣F 2 :=
      (by decide : 3∣1+2^1).trans (one_add_pow_dvd_of_odd_mul (z:=2) (e0:=1) hm)
    exact impossible Nat.prime_three (by decide) (by decide) m2 m5 (by decide) d3 gives3
  have evenRep : ∃ t : ℕ,m=2*t := ⟨m/2,by omega⟩
  have residue : (2^m+1)%3=2 := by
    obtain ⟨t,ht⟩ := evenRep
    rw [ht,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨r,rp,div,mod3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ residue
  have r2 : r≠2 := by
    rintro rfl
    have one : 2∣1 := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : m≠0))).mp div
    omega
  have r19 : r≠19 := by rintro rfl; norm_num at mod3
  have dF : r∣F 2 := by simpa only [F,m,Nat.add_comm 1] using div
  have r5 : r≠5 := by
    rintro rfl
    exact impossible (by decide : Nat.Prime 5) (by decide) (by decide) m2 m19 (by decide) dF seed5
  have dr := dF.trans (Finset.dvd_prod_of_mem F m2)
  rw [eqn] at dr
  have dn : r∣n := (rp.dvd_mul.mp dr).resolve_left
    (fun dv => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv))
  have mr := Nat.mem_primeFactors.mpr ⟨rp,dn,hn.2.ne'⟩
  have second : 3∣F r := by
    change 3∣1+r^(n.factorization r)
    rw [simple r mr r2 r19,pow_one]
    omega
  exact impossible Nat.prime_three (by decide) (by decide) mr m5 r5 second gives3

/-- Unconditionally, the exponent of the unique repeated odd prime 19 is
divisible by 524288, and its binary height avoids eleven further values. -/
theorem necessary {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) :
    524288∣n.factorization 19 ∧
    ∀ k ∈ ([22,23,26,30,32,34,35,39,40,43,44] : List ℕ), n.factorization 19 % (2*2^k) ≠ 2^k := by
  have no := fun (k : ℕ) (h : k∈([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,26,30,32,34,35,39,40,43,44] : List ℕ)) => exclude hn unique h
  have lift : ∀ t : ℕ, t≤18 → 2^(1+t)∣n.factorization 19 := by
    intro t
    induction t with
    | zero => intro _; exact two_dvd_exponent hn unique
    | succ t ih =>
      intro bound
      have low : 1≤1+t := by omega
      have high : 1+t≤18 := by omega
      have each : ∀ k : ℕ, 1≤k → k≤18 → k∈([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,26,30,32,34,35,39,40,43,44] : List ℕ) := by
        intro k h1 h2
        interval_cases k <;> decide
      have next := twice_dvd (show 0<2^(1+t) by positivity)
        (ih (by omega)) (no (1+t) (each _ low high))
      simpa only [Nat.add_succ,pow_succ,mul_comm (2 : ℕ)] using next
  refine ⟨lift 18 (by decide),?_⟩
  have sub : ∀ k ∈ ([22,23,26,30,32,34,35,39,40,43,44] : List ℕ), k∈([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,22,23,26,30,32,34,35,39,40,43,44] : List ℕ) := by decide
  exact fun k hk => no k (sub k hk)



private theorem combined_residue {e k d : ℕ} (high : e % (2*2^k)=2^k)
    (odd : Odd d) (div : d∣e) : e % (2*(2^k*d))=2^k*d := by
  let t := 2^k
  have tpos : 0<t := by dsimp [t]; positivity
  have dpos : 0<d := by obtain ⟨u,hu⟩ := odd; omega
  obtain ⟨v,hv⟩ : ∃ v,e=t*(2*v+1) := ⟨e/(2*t),by
    have hh := Nat.div_add_mod e (2*t)
    change e%(2*t)=t at high
    rw [high] at hh
    linarith [hh]⟩
  obtain ⟨w,hw⟩ := ((Nat.coprime_two_right.mpr odd).pow_right k).dvd_of_dvd_mul_left (hv ▸ div)
  rcases Nat.even_or_odd w with ⟨u,hu⟩ | ⟨u,hu⟩
  · have heven : 2*v+1=2*(d*u) := by rw [hw,hu]; ring
    omega
  · have eq : e=(2*(t*d))*u+t*d := by rw [hv,hw,hu]; ring
    have more : t*d<2*(t*d) := by have := Nat.mul_pos tpos dpos; omega
    change e % (2*(t*d))=t*d
    rw [eq,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt more]


theorem exclude_odd_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    {k d : ℕ} (hk : n.factorization 19 % (2*2^k)=2^k) (dm : d∈oddFactors k) :
    ¬ d∣n.factorization 19 := by
  intro div
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp dm
  obtain ⟨inRows,where_⟩ := List.mem_filter.mp mem
  have rh : r.height=k := (of_decide_eq_true where_).1
  subst k
  have data := List.all_eq_true.mp verified r inRows
  simp only [validRow,Bool.and_eq_true,decide_eq_true_eq] at data
  exact row_excludes hn unique r inRows (combined_residue hk data.1.2 div)

/-- The low residual heights and the high residual range are separated by two excluded heights. -/
theorem bands {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    :
    (∃ k ∈ ([19,20,21] : List ℕ), n.factorization 19 % (2*2^k)=2^k) ∨
    (16777216∣n.factorization 19 ∧ ∀ k ∈ ([26,30,32,34,35,39,40,43,44] : List ℕ), n.factorization 19 % (2*2^k)≠2^k) := by
  let e := n.factorization 19
  obtain ⟨dvd19,no⟩ := necessary hn unique
  by_cases h19 : e%(2*2^19)=2^19
  · exact Or.inl ⟨19,by decide,h19⟩
  by_cases h20 : e%(2*2^20)=2^20
  · exact Or.inl ⟨20,by decide,h20⟩
  by_cases h21 : e%(2*2^21)=2^21
  · exact Or.inl ⟨21,by decide,h21⟩
  have d20 : 2^20∣e := twice_dvd (by decide : 0<(2^19 : ℕ)) dvd19 h19
  have d21 : 2^21∣e := twice_dvd (by decide : 0<(2^20 : ℕ)) d20 h20
  have d22 : 2^22∣e := twice_dvd (by decide : 0<(2^21 : ℕ)) d21 h21
  have d23 : 2^23∣e := twice_dvd (by decide : 0<(2^22 : ℕ)) d22 (no 22 (by decide))
  have d24 : 2^24∣e := twice_dvd (by decide : 0<(2^23 : ℕ)) d23 (no 23 (by decide))
  refine Or.inr ⟨d24,?_⟩
  have incl : ∀ k ∈ ([26,30,32,34,35,39,40,43,44] : List ℕ),k ∈ ([22,23,26,30,32,34,35,39,40,43,44] : List ℕ) := by decide
  exact fun k hk => no k (incl k hk)


/-- The three lists give the forbidden odd prime divisors at heights 19, 20 and 21. -/
theorem low {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19)
    (mem : k∈([19,20,21] : List ℕ)) (hk : n.factorization 19 % (2*2^k)=2^k) :
    ∀ d ∈ (if k=19 then ([3,5,7,13,43,47,61,67,97,101,107,113,127,137,151,157,163,173,193,197] : List ℕ) else if k=20 then ([5,7,11,19,23,43,47,53,59,73,83,89,101,151,163,179,191,197] : List ℕ) else ([11,19,53,59,83,97,101,109,127,131,137,157,179,199] : List ℕ)), ¬d∣n.factorization 19 := by
  intro d hd
  apply exclude_odd_factor hn unique hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> exact hd


end Supplier19

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4_H1_R1

/-- The low branch retains only three possible binary heights of the exponent of 19.
For each of them the odd part must avoid its explicit prime divisors. -/
def H1 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))
     3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5)) →
    ∀ k ∈ ([19,20,21] : List ℕ), n.factorization 19 % (2*2^k)=2^k →
    (∀ d ∈ (if k=19 then ([3,5,7,13,43,47,61,67,97,101,107,113,127,137,151,157,163,173,193,197] : List ℕ) else if k=20 then ([5,7,11,19,23,43,47,53,59,73,83,89,101,151,163,179,191,197] : List ℕ) else ([11,19,53,59,83,97,101,109,127,131,137,157,179,199] : List ℕ)), ¬d∣n.factorization 19) →
    padicValNat 2 n ≤ A

/-- All higher survivors have exponent divisible by 2^24 and avoid nine additional binary heights. -/
def H2 : Prop :=
∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 19) →
    n.factorization 19 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({19} : Finset ℕ))
     3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5)) →
    16777216 ∣ n.factorization 19 →
    (∀ k ∈ ([26,30,32,34,35,39,40,43,44] : List ℕ), n.factorization 19 % (2*2^k) ≠ 2^k) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4.H1 := by
  rintro ⟨A,a⟩ ⟨B,b⟩
  refine ⟨max A B,?_⟩
  intro n hn unique base h20 h28 h4 P
  rcases Supplier19.bands hn unique with ⟨k,mem,hk⟩ | ⟨large,exclusions⟩
  · exact (a n hn unique base h20 h28 h4 P k mem hk
      (Supplier19.low hn unique mem hk)).trans (le_max_left A B)
  · exact (b n hn unique base h20 h28 h4 P large exclusions).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H3_R4_H1_R1
