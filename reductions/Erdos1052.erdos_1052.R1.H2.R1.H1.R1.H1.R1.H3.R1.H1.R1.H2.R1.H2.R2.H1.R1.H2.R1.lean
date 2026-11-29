import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H1_R1
/-!
# Successor obstructions through 4096 and two new prime factors at every higher layer

For every eligible prime between 401 and 4096 the proof gives a prime of the seed
and a chain of prime divisors of successive p+1 ending at a forbidden source.
The initial layer suffices except for q=2657, 2659, 3761, where the certificates
use the second layer. FactorDB and trial division supplied candidates; Lucas
tests, divisibilities and the finite interval cover are checked here.

For the remaining q, write M=q^(j+1), x=2^((M-1)/2). The two factors
2*x*(x-1)+1 and 2*x*(x+1)+1 are both larger than the preceding seed.
Squarefreeness forces a different new prime in each, of order M for -4 and
congruent to 1 modulo 4*M. One successor-closed set contains the entire
surviving tower. The children distinguish q=1 and 3 modulo 8.

Credit @Pixelstorm44 for the parent search through 401, @ChristFollower873461
for the order restriction on a tower prime, and @RubberDuckDebug316
for the preceding Aurifeuillian factor argument for the complementary residue
classes. The elementary factorization is discussed in R. P. Brent,
Computing Aurifeuillian factors, https://maths-people.anu.edu.au/~brent/pub/pub127.html.
-/
-- uses note #253756
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1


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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime53633 : Nat.Prime 53633 := by
  refine luc (g:=3) [(2,7),(419,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime773339215189 : Nat.Prime 773339215189 := by
  refine luc (g:=6) [(2,2),(3,1),(443,1),(9283,1),(15671,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime71293 : Nat.Prime 71293 := by
  refine luc (g:=5) [(2,2),(3,1),(13,1),(457,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime252181 : Nat.Prime 252181 := by
  refine luc (g:=6) [(2,2),(3,3),(5,1),(467,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime67887077 : Nat.Prime 67887077 := by
  refine luc (g:=3) [(2,2),(19,1),(23,1),(71,1),(547,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime51797 : Nat.Prime 51797 := by
  refine luc (g:=3) [(2,2),(23,1),(563,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime47797 : Nat.Prime 47797 := by
  refine luc (g:=5) [(2,2),(3,1),(7,1),(569,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime23899 : Nat.Prime 23899 := by
  refine luc (g:=2) [(2,1),(3,1),(7,1),(569,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2384497 : Nat.Prime 2384497 := by
  refine luc (g:=5) [(2,4),(3,2),(29,1),(571,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime25367 : Nat.Prime 25367 := by
  refine luc (g:=5) [(2,1),(11,1),(1153,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime35221 : Nat.Prime 35221 := by
  refine luc (g:=6) [(2,2),(3,1),(5,1),(587,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime33474137 : Nat.Prime 33474137 := by
  refine luc (g:=3) [(2,3),(2003,1),(2089,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime62484613 : Nat.Prime 62484613 := by
  refine luc (g:=2) [(2,2),(3,1),(883,1),(5897,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime249938453 : Nat.Prime 249938453 := by
  refine luc (g:=2) [(2,2),(62484613,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime62484613 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime499876907 : Nat.Prime 499876907 := by
  refine luc (g:=2) [(2,1),(249938453,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime249938453 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime290106562238893 : Nat.Prime 290106562238893 := by
  refine luc (g:=5) [(2,2),(3,2),(7,3),(47,1),(499876907,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime499876907 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime88767273475365809494287801750133 : Nat.Prime 88767273475365809494287801750133 := by
  refine luc (g:=6) [(2,2),(3,1),(11,1),(31,1),(593,1),(3767,1),(33474137,1),(290106562238893,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime33474137 | exact prime290106562238893 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime86381 : Nat.Prime 86381 := by
  refine luc (g:=3) [(2,2),(5,1),(7,1),(617,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime62248793 : Nat.Prime 62248793 := by
  refine luc (g:=3) [(2,3),(61,1),(199,1),(641,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime7981661881 : Nat.Prime 7981661881 := by
  refine luc (g:=11) [(2,3),(3,2),(5,1),(29,2),(41,1),(643,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1031489 : Nat.Prime 1031489 := by
  refine luc (g:=3) [(2,6),(71,1),(227,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1951402384429 : Nat.Prime 1951402384429 := by
  refine luc (g:=14) [(2,2),(3,1),(7,1),(41,1),(317,1),(683,1),(2617,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime98057 : Nat.Prime 98057 := by
  refine luc (g:=3) [(2,3),(7,1),(17,1),(103,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1508116661 : Nat.Prime 1508116661 := by
  refine luc (g:=3) [(2,2),(5,1),(769,1),(98057,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime98057 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime47221 : Nat.Prime 47221 := by
  refine luc (g:=6) [(2,2),(3,1),(5,1),(787,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime5336381 : Nat.Prime 5336381 := by
  refine luc (g:=3) [(2,2),(5,1),(7,1),(47,1),(811,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime36389 : Nat.Prime 36389 := by
  refine luc (g:=3) [(2,2),(11,1),(827,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime689713 : Nat.Prime 689713 := by
  refine luc (g:=5) [(2,4),(3,1),(14369,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4702664630197 : Nat.Prime 4702664630197 := by
  refine luc (g:=5) [(2,2),(3,2),(13,1),(17,1),(857,1),(689713,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime689713 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime41233 : Nat.Prime 41233 := by
  refine luc (g:=5) [(2,4),(3,1),(859,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime292493 : Nat.Prime 292493 := by
  refine luc (g:=3) [(2,2),(83,1),(881,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1885151 : Nat.Prime 1885151 := by
  refine luc (g:=7) [(2,1),(5,2),(37,1),(1019,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime298937 : Nat.Prime 298937 := by
  refine luc (g:=3) [(2,3),(11,1),(43,1),(79,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime36684968468392674349 : Nat.Prime 36684968468392674349 := by
  refine luc (g:=6) [(2,2),(3,1),(907,1),(5981,1),(1885151,1),(298937,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime1885151 | exact prime298937 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime802073 : Nat.Prime 802073 := by
  refine luc (g:=3) [(2,3),(107,1),(937,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime189401 : Nat.Prime 189401 := by
  refine luc (g:=15) [(2,3),(5,2),(947,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime31567 : Nat.Prime 31567 := by
  refine luc (g:=6) [(2,1),(3,1),(5261,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime23173 : Nat.Prime 23173 := by
  refine luc (g:=5) [(2,2),(3,1),(1931,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime20405494957 : Nat.Prime 20405494957 := by
  refine luc (g:=14) [(2,2),(3,1),(7,1),(11,1),(953,1),(23173,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime23173 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1565867 : Nat.Prime 1565867 := by
  refine luc (g:=2) [(2,1),(19,1),(89,1),(463,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime36716449417 : Nat.Prime 36716449417 := by
  refine luc (g:=11) [(2,3),(3,1),(977,1),(1565867,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime1565867 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime61141 : Nat.Prime 61141 := by
  refine luc (g:=6) [(2,2),(3,1),(5,1),(1019,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4640777 : Nat.Prime 4640777 := by
  refine luc (g:=3) [(2,3),(7,1),(79,1),(1049,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime92489 : Nat.Prime 92489 := by
  refine luc (g:=3) [(2,3),(11,1),(1051,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime114089 : Nat.Prime 114089 := by
  refine luc (g:=3) [(2,3),(13,1),(1097,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime152197 : Nat.Prime 152197 := by
  refine luc (g:=5) [(2,2),(3,1),(11,1),(1153,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime76099 : Nat.Prime 76099 := by
  refine luc (g:=7) [(2,1),(3,1),(11,1),(1153,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime37453253 : Nat.Prime 37453253 := by
  refine luc (g:=3) [(2,2),(83,1),(97,1),(1163,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime13152673 : Nat.Prime 13152673 := by
  refine luc (g:=5) [(2,5),(3,3),(13,1),(1171,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime383215829 : Nat.Prime 383215829 := by
  refine luc (g:=3) [(2,2),(43,1),(1187,1),(1877,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime23099 : Nat.Prime 23099 := by
  refine luc (g:=2) [(2,1),(11549,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime55665356141 : Nat.Prime 55665356141 := by
  refine luc (g:=3) [(2,2),(5,1),(101,1),(1193,1),(23099,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime23099 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2786321 : Nat.Prime 2786321 := by
  refine luc (g:=3) [(2,4),(5,1),(29,1),(1201,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime321289 : Nat.Prime 321289 := by
  refine luc (g:=7) [(2,3),(3,1),(11,1),(1217,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime529577 : Nat.Prime 529577 := by
  refine luc (g:=3) [(2,3),(53,1),(1249,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime28277141 : Nat.Prime 28277141 := by
  refine luc (g:=10) [(2,2),(5,1),(1123,1),(1259,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime35564761 : Nat.Prime 35564761 := by
  refine luc (g:=19) [(2,3),(3,2),(5,1),(7,1),(11,1),(1283,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime773147 : Nat.Prime 773147 := by
  refine luc (g:=2) [(2,1),(11,1),(113,1),(311,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2206769 : Nat.Prime 2206769 := by
  refine luc (g:=3) [(2,4),(107,1),(1289,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime61687 : Nat.Prime 61687 := by
  refine luc (g:=6) [(2,1),(3,2),(23,1),(149,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime661721 : Nat.Prime 661721 := by
  refine luc (g:=3) [(2,3),(5,1),(71,1),(233,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime639043 : Nat.Prime 639043 := by
  refine luc (g:=2) [(2,1),(3,1),(73,1),(1459,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime5937987557 : Nat.Prime 5937987557 := by
  refine luc (g:=2) [(2,2),(23,1),(101,1),(639043,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime639043 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1246977386971 : Nat.Prime 1246977386971 := by
  refine luc (g:=2) [(2,1),(3,1),(5,1),(7,1),(5937987557,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime5937987557 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime199505629454028359771143201093 : Nat.Prime 199505629454028359771143201093 := by
  refine luc (g:=7) [(2,2),(3,1),(11,1),(23,1),(1291,1),(61687,1),(661721,1),(1246977386971,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime61687 | exact prime661721 | exact prime1246977386971 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime109789 : Nat.Prime 109789 := by
  refine luc (g:=10) [(2,2),(3,1),(7,1),(1307,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime592880653 : Nat.Prime 592880653 := by
  refine luc (g:=6) [(2,2),(3,2),(7,1),(13,1),(137,1),(1321,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime6307241 : Nat.Prime 6307241 := by
  refine luc (g:=3) [(2,3),(5,1),(19,1),(43,1),(193,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime157877 : Nat.Prime 157877 := by
  refine luc (g:=3) [(2,2),(29,1),(1361,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime713501 : Nat.Prime 713501 := by
  refine luc (g:=3) [(2,2),(5,3),(1427,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime247613 : Nat.Prime 247613 := by
  refine luc (g:=2) [(2,2),(103,1),(601,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime13371103 : Nat.Prime 13371103 := by
  refine luc (g:=3) [(2,1),(3,3),(247613,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime247613 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime53484413 : Nat.Prime 53484413 := by
  refine luc (g:=2) [(2,2),(13371103,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime13371103 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1283625913 : Nat.Prime 1283625913 := by
  refine luc (g:=5) [(2,3),(3,1),(53484413,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime53484413 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime110366155999741 : Nat.Prime 110366155999741 := by
  refine luc (g:=10) [(2,2),(3,1),(5,1),(1433,1),(1283625913,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime1283625913 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime133493 : Nat.Prime 133493 := by
  refine luc (g:=3) [(2,2),(23,1),(1451,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime267671 : Nat.Prime 267671 := by
  refine luc (g:=17) [(2,1),(5,1),(13,1),(29,1),(71,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime30277164043193 : Nat.Prime 30277164043193 := by
  refine luc (g:=3) [(2,3),(11,1),(881,1),(1459,1),(267671,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime267671 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime126719 : Nat.Prime 126719 := by
  refine luc (g:=13) [(2,1),(17,1),(3727,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime3424073 : Nat.Prime 3424073 := by
  refine luc (g:=3) [(2,3),(17,2),(1481,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime26071141 : Nat.Prime 26071141 := by
  refine luc (g:=7) [(2,2),(3,1),(5,1),(293,1),(1483,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime13035571 : Nat.Prime 13035571 := by
  refine luc (g:=3) [(2,1),(3,1),(5,1),(293,1),(1483,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime90281 : Nat.Prime 90281 := by
  refine luc (g:=3) [(2,3),(5,1),(37,1),(61,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime42822438543769 : Nat.Prime 42822438543769 := by
  refine luc (g:=7) [(2,3),(3,1),(13,1),(1021,1),(1489,1),(90281,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime90281 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4395497 : Nat.Prime 4395497 := by
  refine luc (g:=3) [(2,3),(7,2),(11213,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2164868701 : Nat.Prime 2164868701 := by
  refine luc (g:=2) [(2,2),(3,1),(5,2),(1847,1),(3907,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime177519233483 : Nat.Prime 177519233483 := by
  refine luc (g:=2) [(2,1),(41,1),(2164868701,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime2164868701 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime36123396542237915182866917 : Nat.Prime 36123396542237915182866917 := by
  refine luc (g:=3) [(2,2),(7,1),(1103,1),(1499,1),(4395497,1),(177519233483,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4395497 | exact prime177519233483 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime35677 : Nat.Prime 35677 := by
  refine luc (g:=2) [(2,2),(3,2),(991,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime108020109149 : Nat.Prime 108020109149 := by
  refine luc (g:=10) [(2,2),(7,1),(71,1),(1523,1),(35677,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime35677 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime55117 : Nat.Prime 55117 := by
  refine luc (g:=5) [(2,2),(3,2),(1531,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime16733127737 : Nat.Prime 16733127737 := by
  refine luc (g:=3) [(2,3),(13,1),(313,1),(331,1),(1553,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime13806211 : Nat.Prime 13806211 := by
  refine luc (g:=12) [(2,1),(3,1),(5,1),(11,1),(17,1),(23,1),(107,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2788854623 : Nat.Prime 2788854623 := by
  refine luc (g:=5) [(2,1),(101,1),(13806211,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime13806211 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime691241 : Nat.Prime 691241 := by
  refine luc (g:=3) [(2,3),(5,1),(11,1),(1571,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime16230953 : Nat.Prime 16230953 := by
  refine luc (g:=3) [(2,3),(29,1),(43,1),(1627,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime26513 : Nat.Prime 26513 := by
  refine luc (g:=3) [(2,4),(1657,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime38180969 : Nat.Prime 38180969 := by
  refine luc (g:=3) [(2,3),(7,1),(409,1),(1667,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime20389 : Nat.Prime 20389 := by
  refine luc (g:=6) [(2,2),(3,1),(1699,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime96377 : Nat.Prime 96377 := by
  refine luc (g:=3) [(2,3),(7,1),(1721,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime136992911173 : Nat.Prime 136992911173 := by
  refine luc (g:=6) [(2,2),(3,1),(13,1),(67,1),(1723,1),(7607,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime27953 : Nat.Prime 27953 := by
  refine luc (g:=3) [(2,4),(1747,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1329529 : Nat.Prime 1329529 := by
  refine luc (g:=13) [(2,3),(3,1),(31,1),(1787,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime23233706849 : Nat.Prime 23233706849 := by
  refine luc (g:=7) [(2,5),(11,1),(67,1),(547,1),(1801,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime44809 : Nat.Prime 44809 := by
  refine luc (g:=11) [(2,3),(3,1),(1867,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime44953 : Nat.Prime 44953 := by
  refine luc (g:=5) [(2,3),(3,1),(1873,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime45337 : Nat.Prime 45337 := by
  refine luc (g:=5) [(2,3),(3,1),(1889,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime22669 : Nat.Prime 22669 := by
  refine luc (g:=2) [(2,2),(3,1),(1889,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1807837 : Nat.Prime 1807837 := by
  refine luc (g:=7) [(2,2),(3,1),(79,1),(1907,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime903919 : Nat.Prime 903919 := by
  refine luc (g:=6) [(2,1),(3,1),(79,1),(1907,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1094417 : Nat.Prime 1094417 := by
  refine luc (g:=3) [(2,4),(73,1),(937,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1591150987961 : Nat.Prime 1591150987961 := by
  refine luc (g:=3) [(2,3),(5,1),(19,1),(1913,1),(1094417,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime1094417 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime28136152951 : Nat.Prime 28136152951 := by
  refine luc (g:=3) [(2,1),(3,1),(5,2),(89,1),(409,1),(5153,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime6415042872829 : Nat.Prime 6415042872829 := by
  refine luc (g:=2) [(2,2),(3,1),(19,1),(28136152951,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime28136152951 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime252587078442657646537 : Nat.Prime 252587078442657646537 := by
  refine luc (g:=7) [(2,3),(3,1),(829,1),(1979,1),(6415042872829,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime6415042872829 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1299437 : Nat.Prime 1299437 := by
  refine luc (g:=3) [(2,2),(163,1),(1993,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime115057 : Nat.Prime 115057 := by
  refine luc (g:=5) [(2,4),(3,2),(17,1),(47,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime250739578049 : Nat.Prime 250739578049 := by
  refine luc (g:=3) [(2,6),(17,1),(2003,1),(115057,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime115057 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2169031 : Nat.Prime 2169031 := by
  refine luc (g:=3) [(2,1),(3,1),(5,1),(17,1),(4253,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1230855683509 : Nat.Prime 1230855683509 := by
  refine luc (g:=2) [(2,2),(3,2),(11,1),(1433,1),(2169031,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime2169031 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime920793289987614829 : Nat.Prime 920793289987614829 := by
  refine luc (g:=10) [(2,2),(3,1),(31,1),(2011,1),(1230855683509,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime1230855683509 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime12332269 : Nat.Prime 12332269 := by
  refine luc (g:=6) [(2,2),(3,2),(13,2),(2027,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime41621 : Nat.Prime 41621 := by
  refine luc (g:=3) [(2,2),(5,1),(2081,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1674733 : Nat.Prime 1674733 := by
  refine luc (g:=13) [(2,2),(3,1),(67,1),(2083,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime837367 : Nat.Prime 837367 := by
  refine luc (g:=3) [(2,1),(3,1),(67,1),(2083,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime83561 : Nat.Prime 83561 := by
  refine luc (g:=3) [(2,3),(5,1),(2089,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime92357 : Nat.Prime 92357 := by
  refine luc (g:=3) [(2,2),(11,1),(2099,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime189662881 : Nat.Prime 189662881 := by
  refine luc (g:=29) [(2,5),(3,1),(5,1),(11,1),(17,1),(2113,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime94831441 : Nat.Prime 94831441 := by
  refine luc (g:=7) [(2,4),(3,1),(5,1),(11,1),(17,1),(2113,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1696861 : Nat.Prime 1696861 := by
  refine luc (g:=6) [(2,2),(3,2),(5,1),(11,1),(857,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime104043371587201 : Nat.Prime 104043371587201 := by
  refine luc (g:=11) [(2,7),(3,2),(5,2),(2129,1),(1696861,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime1696861 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime52021685793601 : Nat.Prime 52021685793601 := by
  refine luc (g:=7) [(2,6),(3,2),(5,2),(2129,1),(1696861,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime1696861 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime33584561 : Nat.Prime 33584561 := by
  refine luc (g:=3) [(2,4),(5,1),(197,1),(2131,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime641101 : Nat.Prime 641101 := by
  refine luc (g:=6) [(2,2),(3,1),(5,2),(2137,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime51673 : Nat.Prime 51673 := by
  refine luc (g:=7) [(2,3),(3,1),(2153,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime56531 : Nat.Prime 56531 := by
  refine luc (g:=2) [(2,1),(5,1),(5653,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime14170964957 : Nat.Prime 14170964957 := by
  refine luc (g:=3) [(2,2),(29,1),(2161,1),(56531,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime56531 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime46948081 : Nat.Prime 46948081 := by
  refine luc (g:=14) [(2,4),(3,1),(5,1),(199,1),(983,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime409199473997 : Nat.Prime 409199473997 := by
  refine luc (g:=3) [(2,2),(2179,1),(46948081,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime46948081 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime26437 : Nat.Prime 26437 := by
  refine luc (g:=5) [(2,2),(3,1),(2203,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime71777 : Nat.Prime 71777 := by
  refine luc (g:=3) [(2,5),(2243,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime837373 : Nat.Prime 837373 := by
  refine luc (g:=5) [(2,2),(3,1),(31,1),(2251,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime503351 : Nat.Prime 503351 := by
  refine luc (g:=7) [(2,1),(5,2),(10067,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime28579 : Nat.Prime 28579 := by
  refine luc (g:=2) [(2,1),(3,1),(11,1),(433,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1121268487 : Nat.Prime 1121268487 := by
  refine luc (g:=3) [(2,1),(3,1),(13,1),(503,1),(28579,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime28579 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime434417855820434767471513 : Nat.Prime 434417855820434767471513 := by
  refine luc (g:=5) [(2,3),(3,1),(7,1),(43,1),(47,1),(2267,1),(503351,1),(1121268487,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime503351 | exact prime1121268487 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime272761 : Nat.Prime 272761 := by
  refine luc (g:=21) [(2,3),(3,1),(5,1),(2273,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime164233 : Nat.Prime 164233 := by
  refine luc (g:=5) [(2,3),(3,2),(2281,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime268327373 : Nat.Prime 268327373 := by
  refine luc (g:=2) [(2,2),(29,1),(1427,1),(1621,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime536654747 : Nat.Prime 536654747 := by
  refine luc (g:=2) [(2,1),(268327373,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | exact prime268327373 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime193195708921 : Nat.Prime 193195708921 := by
  refine luc (g:=21) [(2,3),(3,2),(5,1),(536654747,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime536654747 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2087496636113790049 : Nat.Prime 2087496636113790049 := by
  refine luc (g:=19) [(2,5),(3,1),(7,2),(2297,1),(193195708921,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime193195708921 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime28069 : Nat.Prime 28069 := by
  refine luc (g:=7) [(2,2),(3,1),(2339,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime628997 : Nat.Prime 628997 := by
  refine luc (g:=3) [(2,2),(67,1),(2347,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime493169 : Nat.Prime 493169 := by
  refine luc (g:=3) [(2,4),(13,1),(2371,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime237701 : Nat.Prime 237701 := by
  refine luc (g:=3) [(2,2),(5,2),(2377,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime20464937 : Nat.Prime 20464937 := by
  refine luc (g:=3) [(2,3),(1069,1),(2393,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime111217 : Nat.Prime 111217 := by
  refine luc (g:=15) [(2,4),(3,1),(7,1),(331,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime18233804717 : Nat.Prime 18233804717 := by
  refine luc (g:=5) [(2,2),(17,1),(2411,1),(111217,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime111217 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1012989151 : Nat.Prime 1012989151 := by
  refine luc (g:=6) [(2,1),(3,2),(5,2),(421,1),(5347,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime48341 : Nat.Prime 48341 := by
  refine luc (g:=3) [(2,2),(5,1),(2417,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime380797 : Nat.Prime 380797 := by
  refine luc (g:=5) [(2,2),(3,1),(13,1),(2441,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime147541 : Nat.Prime 147541 := by
  refine luc (g:=10) [(2,2),(3,1),(5,1),(2459,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime73771 : Nat.Prime 73771 := by
  refine luc (g:=2) [(2,1),(3,1),(5,1),(2459,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1090384397 : Nat.Prime 1090384397 := by
  refine luc (g:=3) [(2,2),(47,1),(2351,1),(2467,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4540429 : Nat.Prime 4540429 := by
  refine luc (g:=6) [(2,2),(3,3),(17,1),(2473,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime32581404001 : Nat.Prime 32581404001 := by
  refine luc (g:=23) [(2,5),(3,2),(5,3),(359,1),(2521,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime20249 : Nat.Prime 20249 := by
  refine luc (g:=3) [(2,3),(2531,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime284369 : Nat.Prime 284369 := by
  refine luc (g:=3) [(2,4),(7,1),(2539,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime30949 : Nat.Prime 30949 := by
  refine luc (g:=10) [(2,2),(3,1),(2579,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime19115597 : Nat.Prime 19115597 := by
  refine luc (g:=3) [(2,2),(19,1),(97,1),(2593,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime52181 : Nat.Prime 52181 := by
  refine luc (g:=3) [(2,2),(5,1),(2609,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime73277 : Nat.Prime 73277 := by
  refine luc (g:=3) [(2,2),(7,1),(2617,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4202269 : Nat.Prime 4202269 := by
  refine luc (g:=6) [(2,2),(3,1),(7,1),(19,1),(2633,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime28238597 : Nat.Prime 28238597 := by
  refine luc (g:=2) [(2,2),(2657,2)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1640305193 : Nat.Prime 1640305193 := by
  refine luc (g:=3) [(2,3),(29,1),(2659,2)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime548557 : Nat.Prime 548557 := by
  refine luc (g:=5) [(2,2),(3,1),(17,1),(2689,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime25669713977 : Nat.Prime 25669713977 := by
  refine luc (g:=3) [(2,3),(241,1),(2699,1),(4933,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime584713 : Nat.Prime 584713 := by
  refine luc (g:=5) [(2,3),(3,3),(2707,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime586009 : Nat.Prime 586009 := by
  refine luc (g:=33) [(2,3),(3,3),(2713,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime65497 : Nat.Prime 65497 := by
  refine luc (g:=7) [(2,3),(3,1),(2729,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime32749 : Nat.Prime 32749 := by
  refine luc (g:=2) [(2,2),(3,1),(2729,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime305873 : Nat.Prime 305873 := by
  refine luc (g:=3) [(2,4),(7,1),(2731,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime99109 : Nat.Prime 99109 := by
  refine luc (g:=6) [(2,2),(3,2),(2753,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2288249 : Nat.Prime 2288249 := by
  refine luc (g:=3) [(2,3),(103,1),(2777,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime22409 : Nat.Prime 22409 := by
  refine luc (g:=3) [(2,3),(2801,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4067738069 : Nat.Prime 4067738069 := by
  refine luc (g:=3) [(2,2),(97,1),(2819,1),(3719,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime45329 : Nat.Prime 45329 := by
  refine luc (g:=3) [(2,4),(2833,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime45021749 : Nat.Prime 45021749 := by
  refine luc (g:=3) [(2,2),(37,1),(107,1),(2843,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime250889 : Nat.Prime 250889 := by
  refine luc (g:=3) [(2,3),(11,1),(2851,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1279937 : Nat.Prime 1279937 := by
  refine luc (g:=11) [(2,6),(7,1),(2857,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4654387 : Nat.Prime 4654387 := by
  refine luc (g:=2) [(2,1),(3,2),(11,2),(2137,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1814386872997138213 : Nat.Prime 1814386872997138213 := by
  refine luc (g:=13) [(2,2),(3,2),(457,1),(2897,1),(8179,1),(4654387,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime4654387 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime199853 : Nat.Prime 199853 := by
  refine luc (g:=3) [(2,2),(17,1),(2939,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime106669 : Nat.Prime 106669 := by
  refine luc (g:=19) [(2,2),(3,2),(2963,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime95009 : Nat.Prime 95009 := by
  refine luc (g:=3) [(2,5),(2969,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime7227797 : Nat.Prime 7227797 := by
  refine luc (g:=2) [(2,2),(23,1),(251,1),(313,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime144555941 : Nat.Prime 144555941 := by
  refine luc (g:=3) [(2,2),(5,1),(7227797,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime7227797 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime867335647 : Nat.Prime 867335647 := by
  refine luc (g:=3) [(2,1),(3,1),(144555941,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime144555941 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime309222504868441 : Nat.Prime 309222504868441 := by
  refine luc (g:=7) [(2,3),(3,1),(5,1),(2971,1),(867335647,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime867335647 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime48017 : Nat.Prime 48017 := by
  refine luc (g:=3) [(2,4),(3001,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime700127 : Nat.Prime 700127 := by
  refine luc (g:=5) [(2,1),(7,1),(43,1),(1163,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime152627687 : Nat.Prime 152627687 := by
  refine luc (g:=5) [(2,1),(109,1),(700127,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime700127 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1838247862229 : Nat.Prime 1838247862229 := by
  refine luc (g:=3) [(2,2),(3011,1),(152627687,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime152627687 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime52963 : Nat.Prime 52963 := by
  refine luc (g:=3) [(2,1),(3,1),(7,1),(13,1),(97,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime3034173155873 : Nat.Prime 3034173155873 := by
  refine luc (g:=3) [(2,5),(593,1),(3019,1),(52963,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime52963 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime121441 : Nat.Prime 121441 := by
  refine luc (g:=7) [(2,5),(3,1),(5,1),(11,1),(23,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime235838423 : Nat.Prime 235838423 := by
  refine luc (g:=5) [(2,1),(971,1),(121441,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime121441 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime27355152184604175317 : Nat.Prime 27355152184604175317 := by
  refine luc (g:=3) [(2,2),(7,1),(11,1),(37,1),(3041,1),(3347,1),(235838423,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime235838423 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime35141 : Nat.Prime 35141 := by
  refine luc (g:=2) [(2,2),(5,1),(7,1),(251,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2108461 : Nat.Prime 2108461 := by
  refine luc (g:=2) [(2,2),(3,1),(5,1),(35141,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime35141 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime21084611 : Nat.Prime 21084611 := by
  refine luc (g:=6) [(2,1),(5,1),(2108461,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime2108461 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4680277611337 : Nat.Prime 4680277611337 := by
  refine luc (g:=5) [(2,3),(3,2),(3083,1),(21084611,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime21084611 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime17273689 : Nat.Prime 17273689 := by
  refine luc (g:=17) [(2,3),(3,1),(233,1),(3089,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime162293 : Nat.Prime 162293 := by
  refine luc (g:=3) [(2,2),(13,1),(3121,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime25097 : Nat.Prime 25097 := by
  refine luc (g:=3) [(2,3),(3137,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime126761 : Nat.Prime 126761 := by
  refine luc (g:=3) [(2,3),(5,1),(3169,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime50993 : Nat.Prime 50993 := by
  refine luc (g:=3) [(2,4),(3187,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime9557753 : Nat.Prime 9557753 := by
  refine luc (g:=3) [(2,3),(373,1),(3203,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime77017 : Nat.Prime 77017 := by
  refine luc (g:=7) [(2,3),(3,1),(3209,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime3125257 : Nat.Prime 3125257 := by
  refine luc (g:=13) [(2,3),(3,1),(107,1),(1217,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime93757711 : Nat.Prime 93757711 := by
  refine luc (g:=19) [(2,1),(3,1),(5,1),(3125257,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime3125257 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4163542550985749 : Nat.Prime 4163542550985749 := by
  refine luc (g:=10) [(2,2),(7,1),(17,1),(29,1),(3217,1),(93757711,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime93757711 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime20431 : Nat.Prime 20431 := by
  refine luc (g:=3) [(2,1),(3,2),(5,1),(227,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime245173 : Nat.Prime 245173 := by
  refine luc (g:=2) [(2,2),(3,1),(20431,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime20431 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1640531 : Nat.Prime 1640531 := by
  refine luc (g:=2) [(2,1),(5,1),(29,1),(5657,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4283689119129244189 : Nat.Prime 4283689119129244189 := by
  refine luc (g:=6) [(2,2),(3,2),(7,1),(13,1),(3251,1),(245173,1),(1640531,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact prime245173 | exact prime1640531 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime66071 : Nat.Prime 66071 := by
  refine luc (g:=22) [(2,1),(5,1),(6607,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime860772989 : Nat.Prime 860772989 := by
  refine luc (g:=3) [(2,2),(3257,1),(66071,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime66071 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime26393 : Nat.Prime 26393 := by
  refine luc (g:=3) [(2,3),(3299,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime7672909 : Nat.Prime 7672909 := by
  refine luc (g:=10) [(2,2),(3,1),(193,1),(3313,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime454651783349 : Nat.Prime 454651783349 := by
  refine luc (g:=3) [(2,2),(7,1),(1039,1),(3323,1),(4703,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime199741 : Nat.Prime 199741 := by
  refine luc (g:=10) [(2,2),(3,1),(5,1),(3329,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime99871 : Nat.Prime 99871 := by
  refine luc (g:=3) [(2,1),(3,1),(5,1),(3329,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1252457 : Nat.Prime 1252457 := by
  refine luc (g:=3) [(2,3),(47,1),(3331,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime321313 : Nat.Prime 321313 := by
  refine luc (g:=7) [(2,5),(3,1),(3347,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime148784749 : Nat.Prime 148784749 := by
  refine luc (g:=10) [(2,2),(3,1),(7,1),(17,1),(31,1),(3361,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2534993 : Nat.Prime 2534993 := by
  refine luc (g:=3) [(2,4),(47,1),(3371,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime2282897 : Nat.Prime 2282897 := by
  refine luc (g:=3) [(2,4),(7,1),(11,1),(17,1),(109,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime94046224813 : Nat.Prime 94046224813 := by
  refine luc (g:=6) [(2,2),(3,1),(3433,1),(2282897,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime2282897 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime41389 : Nat.Prime 41389 := by
  refine luc (g:=6) [(2,2),(3,1),(3449,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime69341 : Nat.Prime 69341 := by
  refine luc (g:=3) [(2,2),(5,1),(3467,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1029356261 : Nat.Prime 1029356261 := by
  refine luc (g:=3) [(2,2),(5,1),(23,1),(641,1),(3491,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime192547 : Nat.Prime 192547 := by
  refine luc (g:=2) [(2,1),(3,2),(19,1),(563,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime84697 : Nat.Prime 84697 := by
  refine luc (g:=11) [(2,3),(3,1),(3529,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime42349 : Nat.Prime 42349 := by
  refine luc (g:=2) [(2,2),(3,1),(3529,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime5209409 : Nat.Prime 5209409 := by
  refine luc (g:=3) [(2,6),(23,1),(3539,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime18955169 : Nat.Prime 18955169 := by
  refine luc (g:=3) [(2,5),(167,1),(3547,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime38767 : Nat.Prime 38767 := by
  refine luc (g:=5) [(2,1),(3,1),(7,1),(13,1),(71,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime553747829 : Nat.Prime 553747829 := by
  refine luc (g:=3) [(2,2),(3571,1),(38767,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | exact prime38767 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime71861 : Nat.Prime 71861 := by
  refine luc (g:=7) [(2,2),(5,1),(3593,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime68415036481349 : Nat.Prime 68415036481349 := by
  refine luc (g:=3) [(2,2),(29,1),(3617,1),(4481,1),(36389,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime36389 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime43717 : Nat.Prime 43717 := by
  refine luc (g:=5) [(2,2),(3,1),(3643,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime21859 : Nat.Prime 21859 := by
  refine luc (g:=2) [(2,1),(3,1),(3643,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime468353 : Nat.Prime 468353 := by
  refine luc (g:=3) [(2,7),(3659,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime78059 : Nat.Prime 78059 := by
  refine luc (g:=2) [(2,1),(31,1),(1259,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime187469921 : Nat.Prime 187469921 := by
  refine luc (g:=13) [(2,5),(5,1),(11,1),(29,1),(3673,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime103349 : Nat.Prime 103349 := by
  refine luc (g:=3) [(2,2),(7,1),(3691,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime621097 : Nat.Prime 621097 := by
  refine luc (g:=5) [(2,3),(3,1),(7,1),(3697,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime8604363943333 : Nat.Prime 8604363943333 := by
  refine luc (g:=6) [(2,2),(3,2),(61,1),(277,1),(3761,2)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime38977 : Nat.Prime 38977 := by
  refine luc (g:=5) [(2,6),(3,1),(7,1),(29,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime171654709 : Nat.Prime 171654709 := by
  refine luc (g:=2) [(2,2),(3,1),(367,1),(38977,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime38977 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime90697 : Nat.Prime 90697 := by
  refine luc (g:=5) [(2,3),(3,1),(3779,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime22621453 : Nat.Prime 22621453 := by
  refine luc (g:=6) [(2,2),(3,1),(7,1),(71,1),(3793,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime41737 : Nat.Prime 41737 := by
  refine luc (g:=5) [(2,3),(3,1),(37,1),(47,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime365089 : Nat.Prime 365089 := by
  refine luc (g:=23) [(2,5),(3,1),(3803,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime20360897 : Nat.Prime 20360897 := by
  refine luc (g:=3) [(2,6),(83,1),(3833,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime30809 : Nat.Prime 30809 := by
  refine luc (g:=3) [(2,3),(3851,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime124193 : Nat.Prime 124193 := by
  refine luc (g:=3) [(2,5),(3881,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime108893 : Nat.Prime 108893 := by
  refine luc (g:=3) [(2,2),(7,1),(3889,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4315301 : Nat.Prime 4315301 := by
  refine luc (g:=3) [(2,2),(5,2),(11,1),(3923,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime181079753 : Nat.Prime 181079753 := by
  refine luc (g:=3) [(2,3),(7,1),(823,1),(3929,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime36187 : Nat.Prime 36187 := by
  refine luc (g:=3) [(2,1),(3,1),(37,1),(163,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime30179959 : Nat.Prime 30179959 := by
  refine luc (g:=3) [(2,1),(3,1),(139,1),(36187,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact prime36187 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime298757 : Nat.Prime 298757 := by
  refine luc (g:=3) [(2,2),(19,1),(3931,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime170368309 : Nat.Prime 170368309 := by
  refine luc (g:=10) [(2,2),(3,2),(11,1),(109,1),(3947,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime4113029 : Nat.Prime 4113029 := by
  refine luc (g:=3) [(2,2),(257,1),(4001,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime624469 : Nat.Prime 624469 := by
  refine luc (g:=11) [(2,2),(3,1),(13,1),(4003,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime311533 : Nat.Prime 311533 := by
  refine luc (g:=23) [(2,2),(3,1),(13,1),(1997,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime1006649106109 : Nat.Prime 1006649106109 := by
  refine luc (g:=6) [(2,2),(3,1),(67,1),(4019,1),(311533,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> first | exact prime311533 | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime64433 : Nat.Prime 64433 := by
  refine luc (g:=3) [(2,4),(4027,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime48589 : Nat.Prime 48589 := by
  refine luc (g:=10) [(2,2),(3,1),(4049,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime11634473 : Nat.Prime 11634473 := by
  refine luc (g:=3) [(2,3),(359,1),(4051,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime41257 : Nat.Prime 41257 := by
  refine luc (g:=5) [(2,3),(3,3),(191,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime391009 : Nat.Prime 391009 := by
  refine luc (g:=7) [(2,5),(3,1),(4073,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> reduce_mod_char <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem prime32842549 : Nat.Prime 32842549 := by
  refine luc (g:=6) [(2,2),(3,2),(223,1),(4091,1)] (by decide) ?_ (by reduce_mod_char) ?_
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | norm_num
  · intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide



private theorem newFactor {a b : ℕ} (sa : Squarefree a) (hb : 0<b) (lt : b<a) :
    ∃ r, r.Prime ∧ r∣a ∧ ¬r∣b := by
  by_contra! no
  have sub : a.primeFactors ⊆ b.primeFactors := by
    intro r hr
    obtain ⟨pr,da,_⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.mem_primeFactors.mpr ⟨pr,no r pr da,hb.ne'⟩
  have ab : a∣b := by
    rw [←Nat.prod_primeFactors_of_squarefree sa]
    exact (Nat.prod_primeFactors_dvd_iff hb.ne').mpr sub
  exact lt.not_ge (Nat.le_of_dvd hb ab)

private theorem primitiveOrder {q j r : ℕ} (qp : q.Prime) (q5 : 5≤q) (rp : r.Prime)
    (hit : r∣2^(2*q^(j+1))+1) (fresh : ¬r∣2^(2*q^j)+1) :
    3<r ∧ orderOf (-(4:ZMod r))=q^(j+1) ∧ 4*q^(j+1)∣r-1 := by
  let : Fact r.Prime := ⟨rp⟩
  have qo := qp.odd_of_ne_two (by omega)
  have oM := qo.pow (n:=j+1)
  have om := qo.pow (n:=j)
  have ne2 : r≠2 := by
    rintro rfl
    have dvd := dvd_pow_self 2 (by positivity : 2*q^(j+1)≠0)
    omega
  have two : (2:ZMod r)≠0 := fun h => ne2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)))
  have posM := pow_pos qp.pos (j+1)
  have hm := (ZMod.natCast_eq_zero_iff _ r).mpr hit
  push_cast at hm
  have fourN : (4:ZMod r)^q^(j+1) = -1 := by
    rw [show (4:ZMod r)=2^2 by norm_num,←pow_mul]
    exact eq_neg_of_add_eq_zero_left hm
  have powN : (-(4:ZMod r))^q^(j+1)=1 := by rw [oM.neg_pow,fourN,neg_neg]
  obtain ⟨i,ile,ord⟩ := (Nat.dvd_prime_pow qp).mp (orderOf_dvd_of_pow_eq_one powN)
  have ie : i=j+1 := by
    by_contra bad
    have il : i≤j := by omega
    have div : orderOf (-(4:ZMod r)) ∣ q^j := ord ▸ pow_dvd_pow q il
    have unit := orderOf_dvd_iff_pow_eq_one.mp div
    rw [om.neg_pow] at unit
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    rw [pow_mul,show (2:ZMod r)^2 = 4 by norm_num]
    linear_combination -unit
  have N := ord.trans (congrArg (q^·) ie)
  have fd : q^(j+1)∣r-1 := by
    rw [←N]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one
      (by intro h; rw [h,zero_pow posM.ne'] at powN; exact zero_ne_one powN))
  have neg : (-1:ZMod r)≠1 := by intro h; apply two; linear_combination -h
  have x2 : ((2:ZMod r)^q^(j+1))^2 = -1 := by
    rw [←pow_mul,mul_comm]; exact eq_neg_of_add_eq_zero_left hm
  have O : orderOf ((2:ZMod r)^q^(j+1))=4 :=
    orderOf_eq_prime_pow (p:=2) (n:=1) (by simpa [x2] using neg)
      (by rw [show 2^(1+1)=2*2 by decide,pow_mul,x2]; norm_num)
  have f4 : 4∣r-1 := O ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ two))
  have c : Nat.Coprime 4 (q^(j+1)) := by
    exact (show Nat.Coprime (2^2) (q^(j+1)) from (Nat.prime_two.coprime_iff_not_dvd.mpr
      (by obtain ⟨v,hv⟩ := qo; omega)).pow _ _)
  exact ⟨by have := rp.two_le; omega,N,c.mul_dvd_of_dvd_of_dvd f4 fd⟩

theorem paired {q j : ℕ} (qp : q.Prime) (q5 : 5≤q) (sf : Squarefree (2^(2*q^(j+1))+1 : ℕ)) :
    let M := q^(j+1)
    let x := 2^((M-1)/2)
    ∃ r s : ℕ, r≠s ∧ r.Prime ∧ s.Prime ∧ 3<r ∧ 3<s ∧
      r∣2*x*(x-1)+1 ∧ s∣2*x*(x+1)+1 ∧
      r∣2^(2*M)+1 ∧ s∣2^(2*M)+1 ∧
      ¬r∣2^(2*q^j)+1 ∧ ¬s∣2^(2*q^j)+1 ∧
      orderOf (-(4:ZMod r))=M ∧ orderOf (-(4:ZMod s))=M ∧ 4*M∣r-1 ∧ 4*M∣s-1 := by
  let M := q^(j+1)
  let x := 2^((M-1)/2)
  let A := 2*x*(x-1)+1
  let B := 2*x*(x+1)+1
  have Mpos : 0<q^j := pow_pos qp.pos _
  have Mlarge : 2*(q^j)+3≤M := by
    dsimp [M]; rw [pow_succ]; nlinarith only [Mpos,q5,Nat.mul_le_mul_right (q^j) q5]
  have Mrep : M=2*((M-1)/2)+1 := by
    obtain ⟨i,hi⟩ := (qp.odd_of_ne_two (by omega)).pow (n:=j+1)
    change M=2*i+1 at hi
    omega
  have x4 : 4≤x := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤(M-1)/2)
  have rep : 2^(2*M)+1=A*B := by
    have M4 : 2*M=4*((M-1)/2)+2 := by omega
    have xp : x^4=2^(4*((M-1)/2)) := by dsimp [x]; rw [←pow_mul,mul_comm]
    rw [M4,pow_add,←xp]
    dsimp only [A,B]
    have hx := Nat.sub_add_cancel (by omega : 1≤x)
    nlinarith only [hx,congrArg (fun v : ℕ => (2*x*(x+1)+1)*(2*x)*v) hx]
  have prev : 2^(2*q^j) ≤ x^2 := by
    dsimp [x]; rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have al : 2^(2*q^j)+1<A := by
    dsimp [A]
    have hx := Nat.sub_add_cancel (by omega : 1≤x)
    nlinarith only [prev,hx,x4,congrArg (fun v : ℕ => x*v) hx,Nat.mul_self_le_mul_self x4]
  have bl : 2^(2*q^j)+1<B := by dsimp [B]; nlinarith [prev]
  change Squarefree (2^(2*M)+1 : ℕ) at sf
  rw [rep,Nat.squarefree_mul_iff] at sf
  obtain ⟨r,rp,ra,ro⟩ := newFactor sf.2.1 (by positivity) al
  obtain ⟨s,sp,sb,so⟩ := newFactor sf.2.2 (by positivity) bl
  have rd : r∣2^(2*M)+1 := rep ▸ ra.mul_right B
  have sd : s∣2^(2*M)+1 := rep ▸ sb.mul_left A
  obtain ⟨r3,or,rf⟩ := primitiveOrder qp q5 rp rd ro
  obtain ⟨s3,os,ss⟩ := primitiveOrder qp q5 sp sd so
  exact ⟨r,s,fun h => rp.not_dvd_one (sf.1 ▸ Nat.dvd_gcd ra (h ▸ sb)),rp,sp,r3,s3,ra,sb,rd,sd,ro,so,or,os,rf,ss⟩

private theorem modular_seed {p q j : ℕ} (h : (2:ZMod p)^(2*(q^j))+1=0) :
    p∣2^(2*(q^j))+1 := by
  apply (ZMod.natCast_eq_zero_iff _ p).mp
  push_cast
  exact h

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk401 {q : ℕ} (qp : q.Prime) (lb : 401<q) (ub : q≤800) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 399, Nat.Coprime (b.val+402) (Nat.factorial 64) →
      ((b.val+402)%8=1∨(b.val+402)%8=3) →
      (b.val+402) ∈ ([409,419,433,443,449,457,467,491,499,521,523,547,563,569,571,577,587,593,601,617,619,641,643,659,673,683,691,739,761,769,787] : List ℕ) := by decide +kernel
  have mem : q∈([409,419,433,443,449,457,467,491,499,521,523,547,563,569,571,577,587,593,601,617,619,641,643,659,673,683,691,739,761,769,787] : List ℕ) := by
    let b : Fin 399 := ⟨q-402,by omega⟩
    have eq : b.val+402=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1637 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 1637≠41) ((avoid 1637 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 53633 prime53633 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 53633≠41) ((avoid 53633 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 5197 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 5197 x0 113 (by norm_num) (by decide) (by decide)
    have x2 := step 113 x1 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 773339215189 prime773339215189 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 773339215189 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 3593 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 3593 x0 599 (by norm_num) (by decide) (by decide)
    exact (avoid 599 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 71293 prime71293 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 71293 x0 829 (by norm_num) (by decide) (by decide)
    exact (avoid 829 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 252181 prime252181 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 252181≠41) ((avoid 252181 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 3929 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 3929 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1997 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1997 x0 37 (by norm_num) (by decide) (by decide)
    have x2 := step 37 x1 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 16673 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 16673≠41) ((avoid 16673 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 8369 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 8369 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 67887077 prime67887077 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 67887077≠41) ((avoid 67887077 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 51797 prime51797 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 51797 x0 89 (by norm_num) (by decide) (by decide)
    exact (avoid 89 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 47797 prime47797 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 47797 x0 23899 prime23899 (by decide) (by decide)
    exact (avoid 23899 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2384497 prime2384497 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 2384497 x0 25367 prime25367 (by decide) (by decide)
    exact (by decide : 25367≠41) ((avoid 25367 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2309 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 2309 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 35221 prime35221 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 35221 x0 1601 (by norm_num) (by decide) (by decide)
    have x2 := step 1601 x1 89 (by norm_num) (by decide) (by decide)
    exact (avoid 89 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 88767273475365809494287801750133 prime88767273475365809494287801750133 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 88767273475365809494287801750133 x0 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 7213 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 7213 x0 3607 (by norm_num) (by decide) (by decide)
    exact (avoid 3607 x1).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 86381 prime86381 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 86381 x0 4799 (by norm_num) (by decide) (by decide)
    exact (avoid 4799 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2477 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 2477≠41) ((avoid 2477 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 62248793 prime62248793 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 62248793 x0 6977 (by norm_num) (by decide) (by decide)
    have x2 := step 6977 x1 1163 (by norm_num) (by decide) (by decide)
    have x3 := step 1163 x2 97 (by norm_num) (by decide) (by decide)
    exact (by decide : 97≠41) ((avoid 97 x3).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 7981661881 prime7981661881 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 7981661881 x0 1031489 prime1031489 (by decide) (by decide)
    exact (avoid 1031489 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 5273 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 5273 x0 293 (by norm_num) (by decide) (by decide)
    exact (by decide : 293≠41) ((avoid 293 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2693 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 2693 x0 449 (by norm_num) (by decide) (by decide)
    exact (avoid 449 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1951402384429 prime1951402384429 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 1951402384429 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 11057 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 11057 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2957 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 2957 x0 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 9133 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 9133 x0 4567 (by norm_num) (by decide) (by decide)
    have x2 := step 4567 x1 571 (by norm_num) (by decide) (by decide)
    have x3 := step 571 x2 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x3).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1508116661 prime1508116661 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1508116661 x0 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 47221 prime47221 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 47221≠41) ((avoid 47221 x0).2.1 (by decide))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk800 {q : ℕ} (qp : q.Prime) (lb : 800<q) (ub : q≤1200) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 400, Nat.Coprime (b.val+801) (Nat.factorial 64) →
      ((b.val+801)%8=1∨(b.val+801)%8=3) →
      (b.val+801) ∈ ([809,811,827,857,859,881,883,907,929,937,947,953,971,977,1009,1019,1033,1049,1051,1091,1097,1123,1129,1153,1163,1171,1187,1193] : List ℕ) := by decide +kernel
  have mem : q∈([809,811,827,857,859,881,883,907,929,937,947,953,971,977,1009,1019,1033,1049,1051,1091,1097,1123,1129,1153,1163,1171,1187,1193] : List ℕ) := by
    let b : Fin 400 := ⟨q-801,by omega⟩
    have eq : b.val+801=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 6473 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 6473 x0 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 5336381 prime5336381 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 5336381 x0 2687 (by norm_num) (by decide) (by decide)
    exact (by decide : 2687≠41) ((avoid 2687 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 36389 prime36389 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 36389 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4702664630197 prime4702664630197 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 4702664630197 x0 227 (by norm_num) (by decide) (by decide)
    have x2 := step 227 x1 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 41233 prime41233 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 41233 x0 389 (by norm_num) (by decide) (by decide)
    exact (avoid 389 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 292493 prime292493 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 292493 x0).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 3533 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 3533 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 36684968468392674349 prime36684968468392674349 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 36684968468392674349 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 7433 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 7433≠41) ((avoid 7433 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 802073 prime802073 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 802073≠41) ((avoid 802073 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 189401 prime189401 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 189401 x0 31567 prime31567 (by decide) (by decide)
    have x2 := step 31567 x1 1973 (by norm_num) (by decide) (by decide)
    exact (by decide : 1973≠41) ((avoid 1973 x2).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 20405494957 prime20405494957 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 20405494957 x0 139 (by norm_num) (by decide) (by decide)
    exact (avoid 139 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 19421 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 19421 x0 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 36716449417 prime36716449417 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 36716449417 x0 59 (by norm_num) (by decide) (by decide)
    exact (avoid 59 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 12109 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 12109 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 61141 prime61141 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 61141 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4133 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 4133 x0 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4640777 prime4640777 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 4640777 x0 347 (by norm_num) (by decide) (by decide)
    have x2 := step 347 x1 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 92489 prime92489 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 92489 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 13093 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 13093 x0 6547 (by norm_num) (by decide) (by decide)
    have x2 := step 6547 x1 1637 (by norm_num) (by decide) (by decide)
    exact (by decide : 1637≠41) ((avoid 1637 x2).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 114089 prime114089 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 114089 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4493 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 4493≠41) ((avoid 4493 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4517 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 4517 x0 251 (by norm_num) (by decide) (by decide)
    exact (by decide : 251≠41) ((avoid 251 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 152197 prime152197 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 152197 x0 76099 prime76099 (by decide) (by decide)
    exact (avoid 76099 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 37453253 prime37453253 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 37453253 x0).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 13152673 prime13152673 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 13152673 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 383215829 prime383215829 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 383215829 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 55665356141 prime55665356141 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 55665356141 x0 2381 (by norm_num) (by decide) (by decide)
    have x2 := step 2381 x1 397 (by norm_num) (by decide) (by decide)
    have x3 := step 397 x2 199 (by norm_num) (by decide) (by decide)
    exact (avoid 199 x3).1 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk1200 {q : ℕ} (qp : q.Prime) (lb : 1200<q) (ub : q≤1600) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 400, Nat.Coprime (b.val+1201) (Nat.factorial 64) →
      ((b.val+1201)%8=1∨(b.val+1201)%8=3) →
      (b.val+1201) ∈ ([1201,1217,1249,1259,1283,1289,1291,1297,1307,1321,1361,1409,1427,1433,1451,1459,1481,1483,1489,1499,1523,1531,1553,1571,1579] : List ℕ) := by decide +kernel
  have mem : q∈([1201,1217,1249,1259,1283,1289,1291,1297,1307,1321,1361,1409,1427,1433,1451,1459,1481,1483,1489,1499,1523,1531,1553,1571,1579] : List ℕ) := by
    let b : Fin 400 := ⟨q-1201,by omega⟩
    have eq : b.val+1201=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2786321 prime2786321 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 2786321≠41) ((avoid 2786321 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 321289 prime321289 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 321289 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 529577 prime529577 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 529577≠41) ((avoid 529577 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 28277141 prime28277141 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 28277141 x0 1559 (by norm_num) (by decide) (by decide)
    exact (avoid 1559 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 35564761 prime35564761 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 35564761 x0 773147 prime773147 (by decide) (by decide)
    have x2 := step 773147 x1 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2206769 prime2206769 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 2206769 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 199505629454028359771143201093 prime199505629454028359771143201093 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 199505629454028359771143201093≠41) ((avoid 199505629454028359771143201093 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 5189 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 5189 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 109789 prime109789 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 109789 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 592880653 prime592880653 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 592880653 x0 6307241 prime6307241 (by decide) (by decide)
    have x2 := step 6307241 x1 37 (by norm_num) (by decide) (by decide)
    have x3 := step 37 x2 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x3).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 157877 prime157877 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 157877≠41) ((avoid 157877 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 11273 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 11273 x0 1879 (by norm_num) (by decide) (by decide)
    exact (avoid 1879 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 713501 prime713501 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 713501 x0 181 (by norm_num) (by decide) (by decide)
    exact (by decide : 181≠41) ((avoid 181 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 110366155999741 prime110366155999741 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 110366155999741 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 133493 prime133493 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 133493 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 30277164043193 prime30277164043193 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 30277164043193 x0 126719 prime126719 (by decide) (by decide)
    exact (avoid 126719 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 3424073 prime3424073 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 3424073 x0).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 26071141 prime26071141 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 26071141 x0 13035571 prime13035571 (by decide) (by decide)
    have x2 := step 13035571 x1 1171 (by norm_num) (by decide) (by decide)
    have x3 := step 1171 x2 293 (by norm_num) (by decide) (by decide)
    exact (by decide : 293≠41) ((avoid 293 x3).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 42822438543769 prime42822438543769 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 42822438543769 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 36123396542237915182866917 prime36123396542237915182866917 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 36123396542237915182866917 x0 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 108020109149 prime108020109149 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 108020109149 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 55117 prime55117 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 55117≠41) ((avoid 55117 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 16733127737 prime16733127737 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 16733127737 x0 2788854623 prime2788854623 (by decide) (by decide)
    have x2 := step 2788854623 x1 73 (by norm_num) (by decide) (by decide)
    have x3 := step 73 x2 37 (by norm_num) (by decide) (by decide)
    have x4 := step 37 x3 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x4).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 691241 prime691241 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 691241 x0 5009 (by norm_num) (by decide) (by decide)
    exact (avoid 5009 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 6317 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 6317 x0 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x1).2.1 (by decide))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk1600 {q : ℕ} (qp : q.Prime) (lb : 1600<q) (ub : q≤2000) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 400, Nat.Coprime (b.val+1601) (Nat.factorial 64) →
      ((b.val+1601)%8=1∨(b.val+1601)%8=3) →
      (b.val+1601) ∈ ([1601,1609,1619,1627,1657,1667,1697,1699,1721,1723,1747,1753,1777,1787,1801,1811,1867,1873,1889,1907,1913,1931,1979,1987,1993] : List ℕ) := by decide +kernel
  have mem : q∈([1601,1609,1619,1627,1657,1667,1697,1699,1721,1723,1747,1753,1777,1787,1801,1811,1867,1873,1889,1907,1913,1931,1979,1987,1993] : List ℕ) := by
    let b : Fin 400 := ⟨q-1601,by omega⟩
    have eq : b.val+1601=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 12809 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 12809 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 19309 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 19309 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 19429 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 19429 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 16230953 prime16230953 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 16230953 x0 227 (by norm_num) (by decide) (by decide)
    have x2 := step 227 x1 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 26513 prime26513 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 26513 x0 491 (by norm_num) (by decide) (by decide)
    exact (avoid 491 x1).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 38180969 prime38180969 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 38180969 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 13577 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 13577 x0 73 (by norm_num) (by decide) (by decide)
    have x2 := step 73 x1 37 (by norm_num) (by decide) (by decide)
    have x3 := step 37 x2 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x3).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 20389 prime20389 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 20389 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 96377 prime96377 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 96377 x0 16063 (by norm_num) (by decide) (by decide)
    have x2 := step 16063 x1 251 (by norm_num) (by decide) (by decide)
    exact (by decide : 251≠41) ((avoid 251 x2).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 136992911173 prime136992911173 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 136992911173≠41) ((avoid 136992911173 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 27953 prime27953 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 27953 x0 1553 (by norm_num) (by decide) (by decide)
    exact (by decide : 1553≠41) ((avoid 1553 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 7013 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 7013≠41) ((avoid 7013 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 7109 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 7109 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1329529 prime1329529 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 1329529 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 23233706849 prime23233706849 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 23233706849 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 14489 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 14489 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 44809 prime44809 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 44809 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 44953 prime44953 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 44953≠41) ((avoid 44953 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 45337 prime45337 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 45337 x0 22669 prime22669 (by decide) (by decide)
    exact (avoid 22669 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1807837 prime1807837 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1807837 x0 903919 prime903919 (by decide) (by decide)
    exact (avoid 903919 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1591150987961 prime1591150987961 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 1591150987961 x0).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 23173 prime23173 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 23173 x0 11587 (by norm_num) (by decide) (by decide)
    have x2 := step 11587 x1 2897 (by norm_num) (by decide) (by decide)
    exact (by decide : 2897≠41) ((avoid 2897 x2).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 252587078442657646537 prime252587078442657646537 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 252587078442657646537 x0 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 7949 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 7949 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1299437 prime1299437 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 1299437≠41) ((avoid 1299437 x0).2.1 (by decide))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk2000 {q : ℕ} (qp : q.Prime) (lb : 2000<q) (ub : q≤2400) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 400, Nat.Coprime (b.val+2001) (Nat.factorial 64) →
      ((b.val+2001)%8=1∨(b.val+2001)%8=3) →
      (b.val+2001) ∈ ([2003,2011,2017,2027,2081,2083,2089,2099,2113,2129,2131,2137,2153,2161,2179,2203,2243,2251,2267,2273,2281,2297,2339,2347,2371,2377,2393] : List ℕ) := by decide +kernel
  have mem : q∈([2003,2011,2017,2027,2081,2083,2089,2099,2113,2129,2131,2137,2153,2161,2179,2203,2243,2251,2267,2273,2281,2297,2339,2347,2371,2377,2393] : List ℕ) := by
    let b : Fin 400 := ⟨q-2001,by omega⟩
    have eq : b.val+2001=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 250739578049 prime250739578049 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 250739578049 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 920793289987614829 prime920793289987614829 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 920793289987614829 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 8069 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 8069 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 12332269 prime12332269 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 12332269 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 41621 prime41621 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 41621≠41) ((avoid 41621 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1674733 prime1674733 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1674733 x0 837367 prime837367 (by decide) (by decide)
    exact (by decide : 837367≠41) ((avoid 837367 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 83561 prime83561 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 83561 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 92357 prime92357 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 92357≠41) ((avoid 92357 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 189662881 prime189662881 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 189662881 x0 94831441 prime94831441 (by decide) (by decide)
    exact (avoid 94831441 x1).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 104043371587201 prime104043371587201 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 104043371587201 x0 52021685793601 prime52021685793601 (by decide) (by decide)
    exact (by decide : 52021685793601≠41) ((avoid 52021685793601 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 33584561 prime33584561 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 33584561 x0 2389 (by norm_num) (by decide) (by decide)
    exact (avoid 2389 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 641101 prime641101 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 641101≠41) ((avoid 641101 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 51673 prime51673 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 51673≠41) ((avoid 51673 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 14170964957 prime14170964957 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 14170964957 x0 179 (by norm_num) (by decide) (by decide)
    exact (avoid 179 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 409199473997 prime409199473997 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 409199473997≠41) ((avoid 409199473997 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 26437 prime26437 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 26437 x0 13219 (by norm_num) (by decide) (by decide)
    exact (avoid 13219 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 71777 prime71777 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 71777≠41) ((avoid 71777 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 837373 prime837373 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 837373 x0 5897 (by norm_num) (by decide) (by decide)
    have x2 := step 5897 x1 983 (by norm_num) (by decide) (by decide)
    exact (avoid 983 x2).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 434417855820434767471513 prime434417855820434767471513 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 434417855820434767471513 x0 2393 (by norm_num) (by decide) (by decide)
    exact (by decide : 2393≠41) ((avoid 2393 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 272761 prime272761 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 272761≠41) ((avoid 272761 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 164233 prime164233 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 164233≠41) ((avoid 164233 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2087496636113790049 prime2087496636113790049 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 2087496636113790049 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 28069 prime28069 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 28069 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 628997 prime628997 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 628997 x0 79 (by norm_num) (by decide) (by decide)
    exact (avoid 79 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 493169 prime493169 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 493169 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 237701 prime237701 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 237701 x0 229 (by norm_num) (by decide) (by decide)
    exact (avoid 229 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 20464937 prime20464937 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 20464937 x0 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x1).2.1 (by decide))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk2400 {q : ℕ} (qp : q.Prime) (lb : 2400<q) (ub : q≤2800) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 400, Nat.Coprime (b.val+2401) (Nat.factorial 64) →
      ((b.val+2401)%8=1∨(b.val+2401)%8=3) →
      (b.val+2401) ∈ ([2411,2417,2441,2459,2467,2473,2521,2531,2539,2579,2593,2609,2617,2633,2657,2659,2683,2689,2699,2707,2713,2729,2731,2753,2777] : List ℕ) := by decide +kernel
  have mem : q∈([2411,2417,2441,2459,2467,2473,2521,2531,2539,2579,2593,2609,2617,2633,2657,2659,2683,2689,2699,2707,2713,2729,2731,2753,2777] : List ℕ) := by
    let b : Fin 400 := ⟨q-2401,by omega⟩
    have eq : b.val+2401=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 18233804717 prime18233804717 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 18233804717 x0 1012989151 prime1012989151 (by decide) (by decide)
    exact (by decide : 1012989151≠41) ((avoid 1012989151 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 48341 prime48341 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 48341≠41) ((avoid 48341 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 380797 prime380797 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 380797 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 147541 prime147541 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 147541 x0 73771 prime73771 (by decide) (by decide)
    have x2 := step 73771 x1 18443 (by norm_num) (by decide) (by decide)
    have x3 := step 18443 x2 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x3).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1090384397 prime1090384397 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1090384397 x0 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4540429 prime4540429 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 4540429 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 32581404001 prime32581404001 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 32581404001≠41) ((avoid 32581404001 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 20249 prime20249 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 20249 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 284369 prime284369 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 284369 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 30949 prime30949 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 30949 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 19115597 prime19115597 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 19115597 x0 89 (by norm_num) (by decide) (by decide)
    exact (avoid 89 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 52181 prime52181 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 52181 x0 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 73277 prime73277 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 73277 x0 59 (by norm_num) (by decide) (by decide)
    exact (avoid 59 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4202269 prime4202269 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 4202269 x0).1 (by decide)
  · refine ⟨2,?_⟩
    intro P base step avoid
    have x0 := base 28238597 prime28238597 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 28238597 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨2,?_⟩
    intro P base step avoid
    have x0 := base 1640305193 prime1640305193 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1640305193 x0 599 (by norm_num) (by decide) (by decide)
    exact (avoid 599 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 10733 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 10733 x0 1789 (by norm_num) (by decide) (by decide)
    exact (avoid 1789 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 548557 prime548557 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 548557 x0 157 (by norm_num) (by decide) (by decide)
    have x2 := step 157 x1 79 (by norm_num) (by decide) (by decide)
    exact (avoid 79 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 25669713977 prime25669713977 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 25669713977 x0 1129 (by norm_num) (by decide) (by decide)
    exact (avoid 1129 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 584713 prime584713 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 584713 x0 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 586009 prime586009 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 586009 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 65497 prime65497 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 65497 x0 32749 prime32749 (by decide) (by decide)
    exact (avoid 32749 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 305873 prime305873 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 305873 x0 16993 (by norm_num) (by decide) (by decide)
    have x2 := step 16993 x1 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 99109 prime99109 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 99109 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2288249 prime2288249 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 2288249 x0).1 (by decide)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk2800 {q : ℕ} (qp : q.Prime) (lb : 2800<q) (ub : q≤3200) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 400, Nat.Coprime (b.val+2801) (Nat.factorial 64) →
      ((b.val+2801)%8=1∨(b.val+2801)%8=3) →
      (b.val+2801) ∈ ([2801,2803,2819,2833,2843,2851,2857,2897,2939,2953,2963,2969,2971,3001,3011,3019,3041,3049,3067,3083,3089,3121,3137,3163,3169,3187] : List ℕ) := by decide +kernel
  have mem : q∈([2801,2803,2819,2833,2843,2851,2857,2897,2939,2953,2963,2969,2971,3001,3011,3019,3041,3049,3067,3083,3089,3121,3137,3163,3169,3187] : List ℕ) := by
    let b : Fin 400 := ⟨q-2801,by omega⟩
    have eq : b.val+2801=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 22409 prime22409 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 22409 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 11213 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 11213≠41) ((avoid 11213 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4067738069 prime4067738069 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 4067738069 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 45329 prime45329 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 45329 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 45021749 prime45021749 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 45021749 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 250889 prime250889 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 250889 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1279937 prime1279937 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 1279937 x0).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1814386872997138213 prime1814386872997138213 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1814386872997138213 x0 1063 (by norm_num) (by decide) (by decide)
    exact (by decide : 1063≠41) ((avoid 1063 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 199853 prime199853 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 199853 x0 3701 (by norm_num) (by decide) (by decide)
    have x2 := step 3701 x1 617 (by norm_num) (by decide) (by decide)
    have x3 := step 617 x2 103 (by norm_num) (by decide) (by decide)
    have x4 := step 103 x3 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x4).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 11813 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 11813 x0 179 (by norm_num) (by decide) (by decide)
    exact (avoid 179 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 106669 prime106669 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 106669 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 95009 prime95009 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 95009 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 309222504868441 prime309222504868441 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 309222504868441 x0 179 (by norm_num) (by decide) (by decide)
    exact (avoid 179 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 48017 prime48017 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 48017 x0 151 (by norm_num) (by decide) (by decide)
    have x2 := step 151 x1 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1838247862229 prime1838247862229 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 1838247862229 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 3034173155873 prime3034173155873 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 3034173155873≠41) ((avoid 3034173155873 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 27355152184604175317 prime27355152184604175317 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 27355152184604175317 x0 5113 (by norm_num) (by decide) (by decide)
    have x2 := step 5113 x1 2557 (by norm_num) (by decide) (by decide)
    have x3 := step 2557 x2 1279 (by norm_num) (by decide) (by decide)
    exact (avoid 1279 x3).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 12197 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 12197 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 12269 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 12269 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4680277611337 prime4680277611337 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 4680277611337≠41) ((avoid 4680277611337 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 17273689 prime17273689 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 17273689 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 162293 prime162293 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 162293 x0 2459 (by norm_num) (by decide) (by decide)
    exact (avoid 2459 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 25097 prime25097 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 25097 x0 89 (by norm_num) (by decide) (by decide)
    exact (avoid 89 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 12653 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 12653 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 126761 prime126761 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 126761 x0 37 (by norm_num) (by decide) (by decide)
    have x2 := step 37 x1 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 50993 prime50993 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 50993 x0 2833 (by norm_num) (by decide) (by decide)
    have x2 := step 2833 x1 13 (by norm_num) (by decide) (by decide)
    exact (by decide : 13≠41) ((avoid 13 x2).2.1 (by decide))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk3200 {q : ℕ} (qp : q.Prime) (lb : 3200<q) (ub : q≤3600) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 400, Nat.Coprime (b.val+3201) (Nat.factorial 64) →
      ((b.val+3201)%8=1∨(b.val+3201)%8=3) →
      (b.val+3201) ∈ ([3203,3209,3217,3251,3257,3259,3299,3307,3313,3323,3329,3331,3347,3361,3371,3433,3449,3457,3467,3491,3499,3529,3539,3547,3571,3593] : List ℕ) := by decide +kernel
  have mem : q∈([3203,3209,3217,3251,3257,3259,3299,3307,3313,3323,3329,3331,3347,3361,3371,3433,3449,3457,3467,3491,3499,3529,3539,3547,3571,3593] : List ℕ) := by
    let b : Fin 400 := ⟨q-3201,by omega⟩
    have eq : b.val+3201=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 9557753 prime9557753 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 9557753 x0 149 (by norm_num) (by decide) (by decide)
    exact (avoid 149 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 77017 prime77017 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 77017 x0 97 (by norm_num) (by decide) (by decide)
    exact (by decide : 97≠41) ((avoid 97 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4163542550985749 prime4163542550985749 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 4163542550985749 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4283689119129244189 prime4283689119129244189 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 4283689119129244189 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 860772989 prime860772989 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 860772989 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 13037 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 13037 x0).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 26393 prime26393 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 26393 x0 83 (by norm_num) (by decide) (by decide)
    exact (by decide : 83≠41) ((avoid 83 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 13229 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 13229 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 7672909 prime7672909 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 7672909 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 454651783349 prime454651783349 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 454651783349 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 199741 prime199741 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 199741 x0 99871 prime99871 (by decide) (by decide)
    have x2 := step 99871 x1 3121 (by norm_num) (by decide) (by decide)
    exact (by decide : 3121≠41) ((avoid 3121 x2).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1252457 prime1252457 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1252457 x0 4093 (by norm_num) (by decide) (by decide)
    have x2 := step 4093 x1 89 (by norm_num) (by decide) (by decide)
    exact (avoid 89 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 321313 prime321313 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 321313≠41) ((avoid 321313 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 148784749 prime148784749 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 148784749 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 2534993 prime2534993 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 2534993≠41) ((avoid 2534993 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 94046224813 prime94046224813 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 94046224813 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 41389 prime41389 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 41389 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 13829 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 13829 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 69341 prime69341 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 69341≠41) ((avoid 69341 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1029356261 prime1029356261 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 1029356261 x0 192547 prime192547 (by decide) (by decide)
    have x2 := step 192547 x1 1301 (by norm_num) (by decide) (by decide)
    exact (by decide : 1301≠41) ((avoid 1301 x2).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 13997 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 13997 x0 2333 (by norm_num) (by decide) (by decide)
    have x2 := step 2333 x1 389 (by norm_num) (by decide) (by decide)
    exact (avoid 389 x2).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 84697 prime84697 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 84697 x0 42349 prime42349 (by decide) (by decide)
    exact (avoid 42349 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 5209409 prime5209409 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 5209409 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 18955169 prime18955169 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 18955169 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 553747829 prime553747829 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 553747829 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 71861 prime71861 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 71861≠41) ((avoid 71861 x0).2.1 (by decide))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem chunk3600 {q : ℕ} (qp : q.Prime) (lb : 3600<q) (ub : q≤4096) (qr : q%8=1∨q%8=3) :
    ∃ j : ℕ, ∀ P : Set ℕ,
      (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
      (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
      (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
  have check : ∀ b : Fin 496, Nat.Coprime (b.val+3601) (Nat.factorial 64) →
      ((b.val+3601)%8=1∨(b.val+3601)%8=3) →
      (b.val+3601) ∈ ([3617,3643,3659,3673,3691,3697,3739,3761,3769,3779,3793,3803,3833,3851,3881,3889,3907,3923,3929,3931,3947,4001,4003,4019,4027,4049,4051,4057,4073,4091] : List ℕ) := by decide +kernel
  have mem : q∈([3617,3643,3659,3673,3691,3697,3739,3761,3769,3779,3793,3803,3833,3851,3881,3889,3907,3923,3929,3931,3947,4001,4003,4019,4027,4049,4051,4057,4073,4091] : List ℕ) := by
    let b : Fin 496 := ⟨q-3601,by omega⟩
    have eq : b.val+3601=q := by dsimp [b]; omega
    have cop : Nat.Coprime q (Nat.factorial 64) := qp.coprime_iff_not_dvd.mpr
      (fun dv => (by omega : ¬q≤64) (qp.dvd_factorial.mp dv))
    simpa only [eq] using (check b (eq ▸ cop) (eq ▸ qr))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 68415036481349 prime68415036481349 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 68415036481349 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 43717 prime43717 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 43717 x0 21859 prime21859 (by decide) (by decide)
    exact (avoid 21859 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 468353 prime468353 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 468353 x0 78059 prime78059 (by decide) (by decide)
    exact (avoid 78059 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 187469921 prime187469921 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 187469921 x0 19 (by norm_num) (by decide) (by decide)
    exact (avoid 19 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 103349 prime103349 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 103349 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 621097 prime621097 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 621097 x0 79 (by norm_num) (by decide) (by decide)
    exact (avoid 79 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 14957 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 14957 x0 277 (by norm_num) (by decide) (by decide)
    have x2 := step 277 x1 139 (by norm_num) (by decide) (by decide)
    exact (avoid 139 x2).1 (by decide)
  · refine ⟨2,?_⟩
    intro P base step avoid
    have x0 := base 8604363943333 prime8604363943333 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 8604363943333 x0 171654709 prime171654709 (by decide) (by decide)
    exact (avoid 171654709 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 15077 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 15077≠41) ((avoid 15077 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 90697 prime90697 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 90697 x0 449 (by norm_num) (by decide) (by decide)
    exact (avoid 449 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 22621453 prime22621453 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 22621453 x0 41737 prime41737 (by decide) (by decide)
    exact (avoid 41737 x1).2.2 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 365089 prime365089 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 365089 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 20360897 prime20360897 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 20360897 x0 16883 (by norm_num) (by decide) (by decide)
    exact (by decide : 16883≠41) ((avoid 16883 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 30809 prime30809 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 30809 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 124193 prime124193 (by decide) (modular_seed (by reduce_mod_char))
    exact (by decide : 124193≠41) ((avoid 124193 x0).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 108893 prime108893 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 108893 x0 18149 (by norm_num) (by decide) (by decide)
    exact (avoid 18149 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 15629 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 15629 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4315301 prime4315301 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 4315301 x0 509 (by norm_num) (by decide) (by decide)
    exact (avoid 509 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 181079753 prime181079753 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 181079753 x0 30179959 prime30179959 (by decide) (by decide)
    exact (avoid 30179959 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 298757 prime298757 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 298757 x0 29 (by norm_num) (by decide) (by decide)
    exact (avoid 29 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 170368309 prime170368309 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 170368309 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 4113029 prime4113029 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 4113029 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 624469 prime624469 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 624469 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 1006649106109 prime1006649106109 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 1006649106109 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 64433 prime64433 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 64433 x0 10739 (by norm_num) (by decide) (by decide)
    exact (avoid 10739 x1).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 48589 prime48589 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 48589 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 11634473 prime11634473 (by decide) (modular_seed (by reduce_mod_char))
    have x1 := step 11634473 x0 41257 prime41257 (by decide) (by decide)
    exact (by decide : 41257≠41) ((avoid 41257 x1).2.1 (by decide))
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 16229 (by norm_num) (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 16229 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 391009 prime391009 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 391009 x0).1 (by decide)
  · refine ⟨1,?_⟩
    intro P base step avoid
    have x0 := base 32842549 prime32842549 (by decide) (modular_seed (by reduce_mod_char))
    exact (avoid 32842549 x0).1 (by decide)

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 4096<q → q%8=1 → ∀ P : Set ℕ,
    (∀ j : ℕ, Squarefree (2^(2*q^j)+1 : ℕ)) →
    (∀ j p : ℕ, p.Prime → 3<p → p∣2^(2*q^j)+1 → p∈P) →
    (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
    (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) →
    (∀ j : ℕ, let M := q^(j+1)
      let x := 2^((M-1)/2)
      ∃ r∈P, ∃ s∈P, r≠s ∧ r.Prime ∧ s.Prime ∧ 3<r ∧ 3<s ∧
        r∣2*x*(x-1)+1 ∧ s∣2*x*(x+1)+1 ∧
        r∣2^(2*M)+1 ∧ s∣2^(2*M)+1 ∧
        ¬r∣2^(2*q^j)+1 ∧ ¬s∣2^(2*q^j)+1 ∧
        orderOf (-(4:ZMod r))=M ∧ orderOf (-(4:ZMod s))=M ∧ 4*M∣r-1 ∧ 4*M∣s-1) →
    False

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 4096<q → q%8=3 → ∀ P : Set ℕ,
    (∀ j : ℕ, Squarefree (2^(2*q^j)+1 : ℕ)) →
    (∀ j p : ℕ, p.Prime → 3<p → p∣2^(2*q^j)+1 → p∈P) →
    (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
    (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) →
    (∀ j : ℕ, let M := q^(j+1)
      let x := 2^((M-1)/2)
      ∃ r∈P, ∃ s∈P, r≠s ∧ r.Prime ∧ s.Prime ∧ 3<r ∧ 3<s ∧
        r∣2*x*(x-1)+1 ∧ s∣2*x*(x+1)+1 ∧
        r∣2^(2*M)+1 ∧ s∣2^(2*M)+1 ∧
        ¬r∣2^(2*q^j)+1 ∧ ¬s∣2^(2*q^j)+1 ∧
        orderOf (-(4:ZMod r))=M ∧ orderOf (-(4:ZMod s))=M ∧ 4*M∣r-1 ∧ 4*M∣s-1) →
    False

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro ha hb q qp q401 qr _
  by_cases bound : q≤4096
  · have elim : ∃ j : ℕ, ∀ P : Set ℕ,
        (∀ p : ℕ, p.Prime → 3<p → p∣2^(2*(q^j))+1 → p∈P) →
        (∀ p∈P, ∀ r : ℕ, r.Prime → 3<r → r∣p+1 → r∈P) →
        (∀ p∈P, ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1) → False := by
      by_cases h800 : q≤800
      · exact chunk401 qp (by omega) h800 qr
      by_cases h1200 : q≤1200
      · exact chunk800 qp (by omega) h1200 qr
      by_cases h1600 : q≤1600
      · exact chunk1200 qp (by omega) h1600 qr
      by_cases h2000 : q≤2000
      · exact chunk1600 qp (by omega) h2000 qr
      by_cases h2400 : q≤2400
      · exact chunk2000 qp (by omega) h2400 qr
      by_cases h2800 : q≤2800
      · exact chunk2400 qp (by omega) h2800 qr
      by_cases h3200 : q≤3200
      · exact chunk2800 qp (by omega) h3200 qr
      by_cases h3600 : q≤3600
      · exact chunk3200 qp (by omega) h3600 qr
      exact chunk3600 qp (by omega) bound qr
    obtain ⟨j,hj⟩ := elim
    refine ⟨j,?_⟩
    rintro ⟨_,P,b,c,a⟩
    exact hj P b c a
  classical
  by_contra no
  push Not at no
  have sf (j : ℕ) := (no j).1
  choose C cb cc ca using fun j : ℕ => (no j).2
  let P : Set ℕ := {p | ∃ j, p∈C j}
  have base (j p : ℕ) (hp : p.Prime) (pg : 3<p) (dv : p∣2^(2*q^j)+1) : p∈P :=
    ⟨j,cb j p hp pg dv⟩
  have closed (p : ℕ) (hp : p∈P) (r : ℕ) (pr : r.Prime) (r3 : 3<r) (dv : r∣p+1) : r∈P := by
    obtain ⟨j,hj⟩ := hp
    exact ⟨j,cc j p hj r pr r3 dv⟩
  have safe (p : ℕ) (hp : p∈P) : ¬5∣p+1 ∧ (7∣p+1 → p=41) ∧ ¬41∣p+1 := by
    obtain ⟨j,hj⟩ := hp
    exact ca j p hj
  rcases qr with r1|r3
  · apply ha q qp (by omega) r1 P sf base closed safe
    intro j
    obtain ⟨r,s,ne,rp,sp,rg,sg,ra,sb,rd,sd,ro,so,ordr,ords,rf,ss⟩ := paired qp (by omega) (sf (j+1))
    exact ⟨r,base (j+1) r rp rg rd,s,base (j+1) s sp sg sd,ne,rp,sp,rg,sg,ra,sb,rd,sd,ro,so,ordr,ords,rf,ss⟩
  · apply hb q qp (by omega) r3 P sf base closed safe
    intro j
    obtain ⟨r,s,ne,rp,sp,rg,sg,ra,sb,rd,sd,ro,so,ordr,ords,rf,ss⟩ := paired qp (by omega) (sf (j+1))
    exact ⟨r,base (j+1) r rp rg rd,s,base (j+1) s sp sg sd,ne,rp,sp,rg,sg,ra,sb,rd,sd,ro,so,ordr,ords,rf,ss⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
