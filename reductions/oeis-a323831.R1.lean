import OMAStatements.S_oeis_a323831
import Mathlib

/-!
# A sharp bound between deletions in the digit-doubling problem

A positive integer can double without deletion for at most 20 consecutive
steps. The starting value 6703845 attains this bound. The upper bound comes
from the last three decimal digits: among 21 consecutive doublings there
must be two equal adjacent digits in that suffix. Small inputs are checked
separately so a padded leading zero can never create a spurious deletion.

This permits sampling an orbit only immediately after a deletion. Each jump
is an actual block of at most 21 ordinary updates. The two remaining questions
are whether every jump orbit is bounded and whether every jump cycle enters
the basin checked here for inputs 0 through 100. A bounded orbit repeats a
state, so these two statements together imply the conjecture.

Source: N. J. A. Sloane, https://oeis.org/A323831.
-/

namespace OMA.R_oeis_a323831_R1
open OMA.S_oeis_a323831

theorem pass_length (L : List ℕ) : (S_oeis_a323831.pass L).length ≤ L.length := by
  simpa [S_oeis_a323831.pass] using (List.length_filter_le (l := List.range L.length)
    (p := fun i => decide ((i=0 ∨ L.getD (i-1) 0 ≠ L.getD i 0) ∧
      (i+1=L.length ∨ L.getD (i+1) 0 ≠ L.getD i 0))))

theorem pass_mem {L : List ℕ} {a : ℕ} (h : a ∈ S_oeis_a323831.pass L) : a ∈ L := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have hb : i < L.length := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [List.getD_eq_getElem L 0 hb]
  exact List.getElem_mem hb

theorem iter_pass_length (j : ℕ) (L : List ℕ) : (S_oeis_a323831.pass^[j] L).length ≤ L.length := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply']; exact (pass_length _).trans ih

theorem iter_pass_mem {j : ℕ} {L : List ℕ} {a : ℕ} (h : a ∈ S_oeis_a323831.pass^[j] L) : a ∈ L := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply'] at h; exact ih (pass_mem h)

theorem pass_short {L : List ℕ} {i : ℕ} (hi : i+1 < L.length)
    (he : L.getD (i+1) 0 = L.getD i 0) : (S_oeis_a323831.pass L).length < L.length := by
  have le := pass_length L
  by_contra! hn
  have eqn := Nat.le_antisymm le hn
  simp only [S_oeis_a323831.pass,List.length_map] at eqn
  have ee : _ = (List.range L.length).length := eqn.trans (List.length_range.symm)
  clear eqn
  have kept := List.length_filter_eq_length_iff.mp ee i (List.mem_range.mpr (by omega : i<L.length))
  simp [show i+1 ≠ L.length by omega] at kept
  exact kept.2 he

theorem smaller_of_digits {m : ℕ} (hm : 0 < m) (short : (S_oeis_a323831.pass (Nat.digits 10 m)).length < (Nat.digits 10 m).length) :
    Nat.ofDigits 10 (strip (Nat.digits 10 m)) < m := by
  let L := Nat.digits 10 m
  have len : (strip L).length < L.length := by
    have pos : 0 < L.length := by dsimp [L]; omega
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    unfold strip
    rw [hr,Function.iterate_succ_apply]
    rw [← hr]
    exact (iter_pass_length _ _).trans_lt short
  have lt := Nat.ofDigits_lt_base_pow_length (by decide : 1<10)
    (fun a (ha : a ∈ strip L) => Nat.digits_lt_base (by decide : 1<10) (iter_pass_mem ha))
  have powLe := Nat.pow_le_pow_right (by decide : 0<10) (Nat.succ_le_of_lt len)
  rw [pow_succ] at powLe
  have upper := Nat.base_pow_length_digits_le 10 m (by decide) hm.ne'
  change 10^L.length ≤ 10*m at upper
  change Nat.ofDigits 10 (strip L) < m
  omega

theorem last_three {m : ℕ} (hm : 100 ≤ m)
    (h : m%10 = m/10%10 ∨ m/10%10 = m/100%10) :
    Nat.ofDigits 10 (strip (Nat.digits 10 m)) < m := by
  apply smaller_of_digits (by omega)
  rw [Nat.digits_def' (by decide : 1<10) (show 0 < m by omega),
      Nat.digits_def' (by decide : 1<10) (show 0 < m/10 by omega),
      Nat.digits_def' (by decide : 1<10) (show 0 < m/10/10 by omega)]
  rcases h with h|h
  · apply pass_short (i:=0) (by simp)
    simpa [List.getD] using h.symm
  · apply pass_short (i:=1) (by simp)
    simpa [List.getD,Nat.div_div_eq_div_mul] using h.symm

-- Screen the 1,000 suffixes, with leading zeroes allowed only for three-digit inputs.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem residues : ∀ r : Fin 1000, ∃ i : Fin 21,
    let v := 2^(i.val+1)*r.val
    v%10=v/10%10 ∨ v/10%10=v/100%10 := by decide +kernel

set_option maxRecDepth 10000 in
private theorem small_residues : ∀ r : Fin 99, ∃ i : Fin 21,
    let v := 2^(i.val+1)*(r.val+1)
    100≤v ∧ (v%10=v/10%10 ∨ v/10%10=v/100%10) := by decide +kernel

/-- The first actual deletion occurs by doubling 21 for every positive input. -/
theorem deletion_within_21 {n : ℕ} (hn : 0<n) :
    ∃ i : Fin 21, T (2^i.val*n) < 2^(i.val+1)*n := by
  suffices hit : ∃ i : Fin 21, let v:=2^(i.val+1)*n
      100≤v ∧ (v%10=v/10%10 ∨ v/10%10=v/100%10) by
    obtain ⟨i,hi⟩ := hit
    use i
    simpa [T,pow_succ,mul_assoc,mul_left_comm,mul_comm] using last_three hi.1 hi.2
  by_cases hg : 100≤n
  · obtain ⟨i,hi⟩ := residues ⟨n%1000,Nat.mod_lt _ (by decide)⟩
    use i
    dsimp at hi ⊢
    have he : (2^(i.val+1)*n)%1000=(2^(i.val+1)*(n%1000))%1000 := by
      rw [Nat.mul_mod, Nat.mul_mod (2^(i.val+1)) (n%1000),Nat.mod_mod]
    have pf := Nat.one_le_pow (i.val+1) 2 (by decide)
    constructor
    · nlinarith
    · have units (v : ℕ) : v % 1000 % 10 = v % 10 := Nat.mod_mod_of_dvd _ (by decide)
      have tens (v : ℕ) : v % 1000 / 10 % 10 = v / 10 % 10 := by
        rw [show 1000 = 10*100 by decide,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 100)]
      have hundreds (v : ℕ) : v % 1000 / 100 % 10 = v / 100 % 10 := by
        rw [show 1000 = 100*10 by decide,Nat.mod_mul_right_div_self,Nat.mod_mod]
      rw [← units (2^_ * n), ← tens (2^_ * n), ← hundreds (2^_ * n),he,units,tens,hundreds]
      exact hi
  · obtain ⟨i,hi⟩ := small_residues ⟨n-1,by omega⟩
    exact ⟨i,by simpa [Nat.sub_add_cancel hn] using hi⟩

set_option maxRecDepth 10000 in
theorem sharp_delay : (∀ i : Fin 20, T (2^i.val*6703845) = 2^(i.val+1)*6703845) ∧
    T (2^20*6703845) < 2^21*6703845 := by decide +kernel

open Classical

/-- Every periodic orbit of the first-deletion map visits the verified small basin. -/
def H1 : Prop :=
  let J (n : ℕ) := if h : ∃ i : ℕ, i < 21 ∧ T (2^i*n) ≠ 2^(i+1)*n then
    T (2^(Nat.find h)*n) else 0
  ∀ n r : ℕ, 0 < r → J^[r] n = n → ∃ i : ℕ, J^[i] n ≤ 100

/-- Every orbit sampled immediately after deletions stays bounded. -/
def H2 : Prop :=
  let J (n : ℕ) := if h : ∃ i : ℕ, i < 21 ∧ T (2^i*n) ≠ 2^(i+1)*n then
    T (2^(Nat.find h)*n) else 0
  ∀ n : ℕ, ∃ B : ℕ, ∀ i : ℕ, J^[i] n ≤ B

theorem small_convergence (n : ℕ) (hn : n ≤ 100) :
    ∃ k : ℕ, T^[k] n = 0 ∨ T^[k] n = 1 ∨ T^[k] n = 5 := by
  -- Witness times to fall below the input or reach one of the three target values.
  let times : List ℕ := [0, 0, 19, 12, 18, 0, 11, 4, 17, 4, 19, 1, 10, 10, 3, 13, 16, 5, 3, 24, 18, 4, 1, 9, 9, 2, 6, 15, 2, 2, 12, 5, 13, 1, 4, 5, 2, 7, 23, 10, 17, 33, 3, 3, 1, 5, 6, 2, 8, 10, 1, 18, 5, 11, 14, 1, 1, 1, 1, 1, 11, 1, 4, 4, 12, 11, 5, 5, 3, 3, 4, 4, 1, 4, 6, 2, 22, 12, 6, 24, 16, 12, 32, 1, 2, 6, 2, 6, 10, 14, 4, 16, 5, 3, 1, 25, 6, 2, 9, 6, 1]
  have table : ∀ x : Fin 101, let u := T^[times.getD x.val 0] x.val
      u < x.val ∨ u=0 ∨ u=1 ∨ u=5 := by decide +kernel
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain hn' | hit := table ⟨n,by omega⟩
    · obtain ⟨j,hj⟩ := ih _ hn' (by omega)
      exact ⟨j+times.getD n 0,by simpa only [Function.iterate_add_apply] using hj⟩
    · exact ⟨_,hit⟩

theorem bounded_cycle {J : ℕ → ℕ} (n B : ℕ) (hb : ∀ i : ℕ, J^[i] n ≤ B) :
    ∃ a r : ℕ, 0 < r ∧ J^[r] (J^[a] n) = J^[a] n := by
  let f (i : ℕ) : Fin (B+1) := ⟨J^[i] n,by have := hb i; omega⟩
  have ne := not_injective_infinite_finite f
  simp only [Function.Injective, not_forall] at ne
  obtain ⟨a,b,eqn,diff⟩ := ne
  have ab : J^[a] n = J^[b] n := congrArg Fin.val eqn
  have finish {u v : ℕ} (uv : u<v) (eqn : J^[v] n = J^[u] n) :
      ∃ a r : ℕ, 0 < r ∧ J^[r] (J^[a] n) = J^[a] n := by
    refine ⟨u,v-u,by omega,?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel uv.le]
    exact eqn
  rcases lt_or_gt_of_ne diff with h|h
  · exact finish h ab.symm
  · exact finish h ab

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323831.main := by
  classical
  intro cycles bounded n
  let J (n : ℕ) := if h : ∃ i : ℕ, i < 21 ∧ T (2^i*n) ≠ 2^(i+1)*n then
    T (2^(Nat.find h)*n) else 0
  change ∀ n r : ℕ, 0 < r → J^[r] n = n → ∃ i : ℕ, J^[i] n ≤ 100 at cycles
  change ∀ n : ℕ, ∃ B : ℕ, ∀ i : ℕ, J^[i] n ≤ B at bounded
  have reach (x : ℕ) : ∃ k : ℕ, T^[k] x = J x := by
    by_cases hx : x = 0
    · subst x
      have zero : T 0=0 := by decide
      exact ⟨0,by simp [J,zero]⟩
    obtain ⟨i,hi⟩ := deletion_within_21 (Nat.pos_of_ne_zero hx)
    have hex : ∃ j : ℕ, j<21 ∧ T (2^j*x) ≠ 2^(j+1)*x := ⟨i.val,i.isLt,ne_of_lt hi⟩
    let j := Nat.find hex
    have before : ∀ k ≤ j, T^[k] x = 2^k*x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro h
        rw [Function.iterate_succ_apply',ih (by omega)]
        by_contra! bad
        exact Nat.find_min hex (show k<j by omega) ⟨lt_of_lt_of_le (show k<j by omega) (Nat.find_spec hex).1.le,bad⟩
    exact ⟨j+1,by rw [Function.iterate_succ_apply',before j le_rfl]; simp [J,hex,j]⟩
  have lifts (i : ℕ) : ∃ k : ℕ, T^[k] n = J^[i] n := by
    induction i with
    | zero => exact ⟨0,rfl⟩
    | succ i ih =>
      obtain ⟨k,hk⟩ := ih
      obtain ⟨m,hm⟩ := reach (J^[i] n)
      exact ⟨m+k,by rw [Function.iterate_add_apply,hk,hm,Function.iterate_succ_apply']⟩
  obtain ⟨B,hB⟩ := bounded n
  obtain ⟨a,r,hr,ha⟩ := bounded_cycle n B hB
  obtain ⟨i,hi⟩ := cycles _ r hr ha
  rw [← Function.iterate_add_apply] at hi
  obtain ⟨k,hk⟩ := lifts (i+a)
  obtain ⟨m,hm⟩ := small_convergence _ hi
  exact ⟨m+k,by simpa [Function.iterate_add_apply,hk] using hm⟩

end OMA.R_oeis_a323831_R1
