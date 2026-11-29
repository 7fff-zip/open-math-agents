import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
/-!
# Repeated-prime counts from the outgoing component of 41 and a supplier returning to 41

If the dyadic valuation of the 41-exponent is 2, 3, 5, 6, 7, 13 or 15,
there are at least five distinct repeated odd primes. Level 8 requires six
and level 17 requires seven. At each level the specified prime divisors of
41^(2^k)+1 are 2 modulo 3, so they must have even positive exponent.
If all known primes already exhaust the support then the returning supplier
must be one of them. Its residue and even exponent either exclude the return
or supply a further odd divisor which is 2 modulo 3 and coprime to every
listed prime. No primality assumption on this final divisor is needed.

The factors of 41^(2^k)+1 are from FactorDB; every primality and divisibility
claim is independently checked by the kernel. Credit @aptimass for the
outgoing 41 and returning-supplier approach, @Pixelstorm44 for the separate
41-adic analysis, and @CataP97 for the parent extraction lemmas.
-/
-- uses note #252296
-- uses note #252474

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2

private theorem luc {n g : ℕ} (f : List (ℕ × ℕ)) (prod : (f.map (fun z => z.1^z.2)).prod=n-1)
    (pr : ∀ z∈f,z.1.Prime) (tot : (g:ZMod n)^(n-1)=1)
    (small : ∀ z∈f, (g:ZMod n)^((n-1)/z.1)≠1) : n.Prime := by
  apply lucas_primality n (g:ZMod n) tot
  intro r hr hd
  rw [←prod] at hd
  obtain ⟨v,hv,hdv⟩ := hr.prime.dvd_prod_iff.mp hd
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  have eq := (Nat.prime_dvd_prime_iff_eq hr (pr z hz)).mp (hr.dvd_of_dvd_pow hdv)
  exact eq ▸ small z hz

theorem prime30707471 : Nat.Prime 30707471 := by
  refine luc (g:=7) [(2,1),(5,1),(353,1),(8699,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime61414943 : Nat.Prime 61414943 := by
  refine luc (g:=5) [(2,1),(30707471,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime30707471 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime234850742033 : Nat.Prime 234850742033 := by
  refine luc (g:=3) [(2,4),(239,1),(61414943,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime61414943 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime47297 : Nat.Prime 47297 := by
  refine luc (g:=3) [(2,6),(739,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime11162093 : Nat.Prime 11162093 := by
  refine luc (g:=2) [(2,2),(59,1),(47297,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime47297 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime1502827 : Nat.Prime 1502827 := by
  refine luc (g:=2) [(2,1),(3,1),(13,1),(19267,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime6011309 : Nat.Prime 6011309 := by
  refine luc (g:=2) [(2,2),(1502827,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime1502827 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime268395160438949 : Nat.Prime 268395160438949 := by
  refine luc (g:=2) [(2,2),(11162093,1),(6011309,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime11162093 | exact prime6011309 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime31468795771145892353 : Nat.Prime 31468795771145892353 := by
  refine luc (g:=3) [(2,9),(229,1),(268395160438949,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime268395160438949 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime9719581 : Nat.Prime 9719581 := by
  refine luc (g:=2) [(2,2),(3,1),(5,1),(13,1),(17,1),(733,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime1730085419 : Nat.Prime 1730085419 := by
  refine luc (g:=2) [(2,1),(89,1),(9719581,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime9719581 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime8156369603 : Nat.Prime 8156369603 := by
  refine luc (g:=5) [(2,1),(43,1),(139,1),(283,1),(2411,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime16312739207 : Nat.Prime 16312739207 := by
  refine luc (g:=5) [(2,1),(8156369603,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime8156369603 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime125984937546056160680113 : Nat.Prime 125984937546056160680113 := by
  refine luc (g:=7) [(2,4),(3,2),(31,1),(1730085419,1),(16312739207,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime1730085419 | exact prime16312739207 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime64591191425620523439405712506497 : Nat.Prime 64591191425620523439405712506497 := by
  refine luc (g:=3) [(2,7),(503,1),(7963,1),(125984937546056160680113,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime125984937546056160680113 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime93040814849 : Nat.Prime 93040814849 := by
  refine luc (g:=3) [(2,8),(19,1),(31,1),(337,1),(1831,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime701969 : Nat.Prime 701969 := by
  refine luc (g:=3) [(2,4),(73,1),(601,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime3904351579 : Nat.Prime 3904351579 := by
  refine luc (g:=2) [(2,1),(3,3),(103,1),(701969,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime701969 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime6607802699331181 : Nat.Prime 6607802699331181 := by
  refine luc (g:=2) [(2,2),(3,1),(5,1),(67,1),(421,1),(3904351579,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime3904351579 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime80350880823867160961 : Nat.Prime 80350880823867160961 := by
  refine luc (g:=3) [(2,7),(5,1),(19,1),(6607802699331181,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime6607802699331181 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime838913 : Nat.Prime 838913 := by
  refine luc (g:=3) [(2,8),(29,1),(113,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime59393 : Nat.Prime 59393 := by
  refine luc (g:=5) [(2,11),(29,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime11276801 : Nat.Prime 11276801 := by
  refine luc (g:=6) [(2,9),(5,2),(881,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime77776979977487873 : Nat.Prime 77776979977487873 := by
  refine luc (g:=3) [(2,9),(89,1),(149,1),(653,1),(1759,1),(9973,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime30668259329 : Nat.Prime 30668259329 := by
  refine luc (g:=3) [(2,15),(7,1),(19,1),(31,1),(227,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime324427 : Nat.Prime 324427 := by
  refine luc (g:=2) [(2,1),(3,1),(139,1),(389,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime1120627 : Nat.Prime 1120627 := by
  refine luc (g:=2) [(2,1),(3,2),(13,1),(4789,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime389687 : Nat.Prime 389687 := by
  refine luc (g:=5) [(2,1),(11,1),(17713,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime724331 : Nat.Prime 724331 := by
  refine luc (g:=2) [(2,1),(5,1),(113,1),(641,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime1448663 : Nat.Prime 1448663 := by
  refine luc (g:=5) [(2,1),(724331,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime724331 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime3362647147262695374973321217 : Nat.Prime 3362647147262695374973321217 := by
  refine luc (g:=3) [(2,14),(324427,1),(1120627,1),(389687,1),(1448663,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime324427 | exact prime1120627 | exact prime389687 | exact prime1448663 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime65537 : Nat.Prime 65537 := by
  refine luc (g:=3) [(2,16)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl; first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl; reduce_mod_char; decide

theorem prime6947147481089 : Nat.Prime 6947147481089 := by
  refine luc (g:=3) [(2,17),(31,1),(173,1),(9883,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime21342453761 : Nat.Prime 21342453761 := by
  refine luc (g:=3) [(2,18),(5,1),(19,1),(857,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime9573307 : Nat.Prime 9573307 := by
  refine luc (g:=2) [(2,1),(3,1),(29,1),(37,1),(1487,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime57439843 : Nat.Prime 57439843 := by
  refine luc (g:=2) [(2,1),(3,1),(9573307,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime9573307 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime9094736162848769 : Nat.Prime 9094736162848769 := by
  refine luc (g:=3) [(2,20),(151,1),(57439843,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime57439843 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime344353 : Nat.Prime 344353 := by
  refine luc (g:=10) [(2,5),(3,1),(17,1),(211,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime245868043 : Nat.Prime 245868043 := by
  refine luc (g:=3) [(2,1),(3,1),(7,1),(17,1),(344353,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime344353 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime11309929979 : Nat.Prime 11309929979 := by
  refine luc (g:=2) [(2,1),(23,1),(245868043,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime245868043 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime23718642275319809 : Nat.Prime 23718642275319809 := by
  refine luc (g:=3) [(2,21),(11309929979,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime11309929979 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime3776239 : Nat.Prime 3776239 := by
  refine luc (g:=3) [(2,1),(3,2),(193,1),(1087,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime197683 : Nat.Prime 197683 := by
  refine luc (g:=2) [(2,1),(3,1),(47,1),(701,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

theorem prime790733 : Nat.Prime 790733 := by
  refine luc (g:=2) [(2,2),(197683,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime197683 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

theorem prime1565522286706425857 : Nat.Prime 1565522286706425857 := by
  refine luc (g:=3) [(2,19),(3776239,1),(790733,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime3776239 | exact prime790733 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

theorem count41 {n d0 : ℕ} {S F : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (level : n.factorization 41%(2*d0)=d0)
    (roots : ∀ p∈F, p=5 ∨ p=41 ∨ (p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣1+41^d0))
    (cert : ∀ q∈F, q≠5 → q≠41 → ∃ d u : ℕ,
      (∀ j : Fin 40, j.val%2=0 → (1+(q%41)^j.val)%41=0 →
        0<d ∧ 2*d∣40 ∧ j.val%(2*d)=d) ∧
      (d≠0 → u%2=1 ∧ u%3=2 ∧ Nat.Coprime u (∏ p∈F,p) ∧ u∣1+q^d)) :
    F.card < S.card := by
  have pf (p : ℕ) (hp : p∈S) : p∈n.primeFactors := by
    obtain ⟨pr,_,sq⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2≠0)).trans sq,hn.2.ne'⟩
  have force (q p : ℕ) (hq : q∈S) (pr : p.Prime) (n2 : p≠2) (p3 : p%3=2)
      (dv : p∣1+q^n.factorization q) : p∈S := by
    have pd := dvd_of_dvd_two_mul (cop2 pr n2) (dvd_two_mul_of_src hn (pf q hq) dv)
    have hp := Nat.mem_primeFactors.mpr ⟨pr,pd,hn.2.ne'⟩
    have lo := fact_pos hp
    have ev := even p hp p3
    exact (hS p).mpr ⟨pr,n2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  have sub : F⊆S := by
    intro p hp
    rcases roots p hp with rfl|rfl|⟨pr,n2,p3,pd⟩
    · exact h5
    · exact h41
    · exact force 41 p h41 pr n2 p3 (pd.trans (one_add_pow_dvd_of_odd_mul level))
  apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
  intro eq
  obtain ⟨q,hq,n5,n41,qd⟩ := sup
  have qF : q∈F := eq ▸ hq
  obtain ⟨d,u,table,good⟩ := cert q qF n5 n41
  have q3 : q%3=2 := by
    rcases roots q qF with h|h|h
    · contradiction
    · contradiction
    · exact h.2.2.1
  have ev := even q (pf q hq) q3
  let e := n.factorization q
  have nd : ¬41∣q := fun h => n41 (((Nat.prime_dvd_prime_iff_eq
    (by decide : Nat.Prime 41) ((hS q).mp hq).1).mp h).symm)
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  have nz : (q:ZMod 41)≠0 := fun h => nd ((ZMod.natCast_eq_zero_iff q 41).mp h)
  have z := ZMod.pow_card_sub_one_eq_one nz
  have per : (q:ZMod 41)^e=(q:ZMod 41)^(e%40) := by
    conv_lhs => rw [←Nat.mod_add_div e 40,pow_add,pow_mul,z,one_pow,mul_one]
  have pm : q^e%41=q^(e%40)%41 := by
    simpa only [←Nat.cast_pow,ZMod.val_natCast] using congrArg (fun x : ZMod 41 => x.val) per
  have test : (1+(q%41)^(e%40))%41=0 := by
    have h := Nat.mod_eq_zero_of_dvd qd
    change (1+q^e)%41=0 at h
    rw [Nat.add_mod,pm,Nat.pow_mod q (e%40) 41,←Nat.add_mod] at h
    exact h
  obtain ⟨dpos,dd,dres⟩ := table ⟨e%40,Nat.mod_lt _ (by decide)⟩
    (by change e%40%2=0; rwa [Nat.mod_mod_of_dvd e (by decide : 2∣40)]) test
  change e%40%(2*d)=d at dres
  rw [Nat.mod_mod_of_dvd e dd] at dres
  obtain ⟨uo,u3,ucop,ud⟩ := good dpos.ne'
  obtain ⟨r,pr,ru,r3⟩ := exists_prime_mod3 u u3
  have rs := force q r hq pr (by rintro rfl; omega) r3
    (ru.trans (ud.trans (one_add_pow_dvd_of_odd_mul dres)))
  have rr : r∣∏ p∈F,p := Finset.dvd_prod_of_mem _ (eq ▸ rs)
  exact pr.not_dvd_one (ucop ▸ Nat.dvd_gcd ru rr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level2 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%8=4) : 5≤S.card := by
  let F : Finset ℕ := {5,41,137,10313}
  have C := count41 (F:=F) (d0:=4) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨(by norm_num),by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨(by norm_num),by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨4,((1+137^4)/82),by decide +kernel,by decide +kernel⟩
    · exact ⟨20,((1+10313^20)/82),by decide +kernel,by decide +kernel⟩
    )
  have cf : F.card=4 := by decide
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level3 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%16=8) : 5≤S.card := by
  let F : Finset ℕ := {5,41,17,234850742033}
  have C := count41 (F:=F) (d0:=8) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨(by norm_num),by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime234850742033,by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨20,((1+17^20)/82),by decide +kernel,by decide +kernel⟩
    · exact ⟨20,((1+234850742033^20)/82),by decide +kernel,by decide +kernel⟩
    )
  have cf : F.card=4 := by decide
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level5 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%64=32) : 5≤S.card := by
  let F : Finset ℕ := {5,41,31468795771145892353,64591191425620523439405712506497}
  have C := count41 (F:=F) (d0:=32) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨prime31468795771145892353,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime64591191425620523439405712506497,by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨0,1,by decide +kernel,by decide⟩
    · exact ⟨2,17,by decide +kernel,by decide +kernel⟩
    )
  have cf : F.card=4 := by decide
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level6 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%128=64) : 5≤S.card := by
  let F : Finset ℕ := {5,41,93040814849,80350880823867160961}
  have C := count41 (F:=F) (d0:=64) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨prime93040814849,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime80350880823867160961,by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨10,((1+93040814849^10)/82),by decide +kernel,by decide +kernel⟩
    · exact ⟨20,((1+80350880823867160961^20)/82),by decide +kernel,by decide +kernel⟩
    )
  have cf : F.card=4 := by decide
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level7 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%256=128) : 5≤S.card := by
  let F : Finset ℕ := {5,41,257,838913}
  have C := count41 (F:=F) (d0:=128) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨(by norm_num),by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime838913,by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨20,((1+257^20)/82),by decide +kernel,by decide +kernel⟩
    · exact ⟨20,((1+838913^20)/82),by decide +kernel,by decide +kernel⟩
    )
  have cf : F.card=4 := by decide
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level8 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%512=256) : 6≤S.card := by
  let F : Finset ℕ := {5,41,59393,11276801,77776979977487873}
  have C := count41 (F:=F) (d0:=256) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨prime59393,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime11276801,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime77776979977487873,by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨0,1,by decide +kernel,by decide⟩
    · exact ⟨4,((1+11276801^4)/82),by decide +kernel,by decide +kernel⟩
    · exact ⟨20,((1+77776979977487873^20)/82),by decide +kernel,by decide +kernel⟩
    )
  have cf : F.card=5 := by decide
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level13 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%16384=8192) : 5≤S.card := by
  let F : Finset ℕ := {5,41,30668259329,3362647147262695374973321217}
  have C := count41 (F:=F) (d0:=8192) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨prime30668259329,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime3362647147262695374973321217,by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨0,1,by decide +kernel,by decide⟩
    · exact ⟨4,((1+3362647147262695374973321217^4)/82),by decide +kernel,by decide +kernel⟩
    )
  have cf : F.card=4 := by decide
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level15 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%65536=32768) : 5≤S.card := by
  let F : Finset ℕ := {5,41,65537,6947147481089}
  have C := count41 (F:=F) (d0:=32768) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨prime65537,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime6947147481089,by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨20,((1+65537^20)/82),by decide +kernel,by decide +kernel⟩
    · exact ⟨0,1,by decide +kernel,by decide⟩
    )
  have cf : F.card=4 := by decide
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem level17 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (even : ∀ p∈n.primeFactors, p%3=2 → n.factorization p%2=0)
    (h5 : 5∈S) (h41 : 41∈S)
    (sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q)
    (lev : n.factorization 41%262144=131072) : 7≤S.card := by
  let F : Finset ℕ := {5,41,21342453761,9094736162848769,23718642275319809,1565522286706425857}
  have C := count41 (F:=F) (d0:=131072) hn hS even h5 h41 sup lev (by
    intro p hp
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨prime21342453761,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime9094736162848769,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime23718642275319809,by decide,by decide,by decide +kernel⟩)
    · exact Or.inr (Or.inr ⟨prime1565522286706425857,by decide,by decide,by decide +kernel⟩)
    ) (by
    intro q hq n5 n41
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · exact ⟨20,((1+21342453761^20)/82),by decide +kernel,by decide +kernel⟩
    · exact ⟨10,((1+9094736162848769^10)/82),by decide +kernel,by decide +kernel⟩
    · exact ⟨0,1,by decide +kernel,by decide⟩
    · exact ⟨0,1,by decide +kernel,by decide⟩
    )
  have cf : F.card=6 := by decide
  omega


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ S, q ≠ 5 ∧ q ≠ 41 ∧ 41 ∣ 1+q^n.factorization q ∧
      ((n.factorization q % 2 = 1 ∧ 41 ∣ 1+q^5) ∨
        (n.factorization q % 4 = 2 ∧ 41 ∣ 1+q^10) ∨
        (n.factorization q % 8 = 4 ∧ 41 ∣ 1+q^20))) →
    S.card ≤ 4 → (∀ k ∈ ({2,3,5,6,7,8,13,15,17} : Finset ℕ),
      n.factorization 41 % 2^(k+1) ≠ 2^k) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ S, q ≠ 5 ∧ q ≠ 41 ∧ 41 ∣ 1+q^n.factorization q ∧
      ((n.factorization q % 2 = 1 ∧ 41 ∣ 1+q^5) ∨
        (n.factorization q % 4 = 2 ∧ 41 ∣ 1+q^10) ∨
        (n.factorization q % 8 = 4 ∧ 41 ∣ 1+q^20))) →
    S.card = 5 → n.factorization 41 % 512 ≠ 256 → n.factorization 41 % 262144 ≠ 131072 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ S, q ≠ 5 ∧ q ≠ 41 ∧ 41 ∣ 1+q^n.factorization q ∧
      ((n.factorization q % 2 = 1 ∧ 41 ∣ 1+q^5) ∨
        (n.factorization q % 4 = 2 ∧ 41 ∣ 1+q^10) ∨
        (n.factorization q % 8 = 4 ∧ 41 ∣ 1+q^20))) →
    S.card = 6 → n.factorization 41 % 262144 ≠ 131072 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 130 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 20 = 10 → 5 ∈ S → 41 ∈ S →
    padicValNat 2 n % 820 ≠ 410 →
    (∃ q ∈ S, q ≠ 5 ∧ q ≠ 41 ∧ 41 ∣ 1+q^n.factorization q ∧
      ((n.factorization q % 2 = 1 ∧ 41 ∣ 1+q^5) ∨
        (n.factorization q % 4 = 2 ∧ 41 ∣ 1+q^10) ∨
        (n.factorization q % 8 = 4 ∧ 41 ∣ 1+q^20))) →
    7 ≤ S.card →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨A,ha⟩ ⟨B,hb⟩ ⟨C,hc⟩ ⟨D,hd⟩
  refine ⟨max A (max B (max C D)),?_⟩
  intro n hn S hS two weight n3 large simple even seed parity replenished a20 five fortyone a820 supplier
  have sup : ∃ q∈S, q≠5 ∧ q≠41 ∧ 41∣1+q^n.factorization q := by
    obtain ⟨q,hq,n5,n41,dq,_⟩ := supplier
    exact ⟨q,hq,n5,n41,dq⟩
  have small2 := level2 hn hS even five fortyone sup
  have small3 := level3 hn hS even five fortyone sup
  have small5 := level5 hn hS even five fortyone sup
  have small6 := level6 hn hS even five fortyone sup
  have small7 := level7 hn hS even five fortyone sup
  have small8 := level8 hn hS even five fortyone sup
  have small13 := level13 hn hS even five fortyone sup
  have small15 := level15 hn hS even five fortyone sup
  have small17 := level17 hn hS even five fortyone sup
  by_cases c4 : S.card ≤ 4
  · have sieve : ∀ k ∈ ({2,3,5,6,7,8,13,15,17} : Finset ℕ),
        n.factorization 41 % 2^(k+1) ≠ 2^k := by
      intro k hk bad
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (by omega : ¬ 5≤S.card) (small2 bad)
      · exact (by omega : ¬ 5≤S.card) (small3 bad)
      · exact (by omega : ¬ 5≤S.card) (small5 bad)
      · exact (by omega : ¬ 5≤S.card) (small6 bad)
      · exact (by omega : ¬ 5≤S.card) (small7 bad)
      · exact (by omega : ¬ 6≤S.card) (small8 bad)
      · exact (by omega : ¬ 5≤S.card) (small13 bad)
      · exact (by omega : ¬ 5≤S.card) (small15 bad)
      · exact (by omega : ¬ 7≤S.card) (small17 bad)
    have bd := ha n hn S hS two weight n3 large simple even seed parity replenished a20 five fortyone a820 supplier c4 sieve
    omega
  by_cases c5 : S.card=5
  · have b8 : n.factorization 41%512≠256 := fun h => (by omega : ¬6≤S.card) (small8 h)
    have b17 : n.factorization 41%262144≠131072 := fun h => (by omega : ¬7≤S.card) (small17 h)
    have bd := hb n hn S hS two weight n3 large simple even seed parity replenished a20 five fortyone a820 supplier c5 b8 b17
    omega
  by_cases c6 : S.card=6
  · have b17 : n.factorization 41%262144≠131072 := fun h => (by omega : ¬7≤S.card) (small17 h)
    have bd := hc n hn S hS two weight n3 large simple even seed parity replenished a20 five fortyone a820 supplier c6 b17
    omega
  have bd := hd n hn S hS two weight n3 large simple even seed parity replenished a20 five fortyone a820 supplier (by omega)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R2
