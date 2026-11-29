import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Inside residue class 1 modulo 15 the unary exponent is 1 modulo 4. An edge
is either a Cunningham link (exponent one), or has exponent at least five
and source 31 modulo 480. Count only changes from the first kind to the
second. A window without a change has a deep prefix and a Cunningham suffix.

A long Cunningham suffix with bottom b supplies primes 2^t*(b-1)+1 at
every height from zero to its length. Fermat's theorem bounds the length
strictly below b-1. Thus the entire finite wheel through any chosen cutoff
must be avoided, and a further explicit test forces 11*13*19*29 to divide
b-1. Only these surviving bottoms enter the ladder hypothesis. The
longest-path rank is as in the residue-13 companion, PR 70119; the
disjoint-window counting lemma is from PR 53129.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Nat Finset
open scoped BigOperators Classical

/-- Bound transitions from a doubling link to a non-doubling link. -/
def H1 : Prop := ∃ K : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, f i∈P ∧ f i%15=1) →
    (∀ i<L, 1+f i=2^(e i)*f (i+1)) →
    ((range L).filter (fun i => i+1<L ∧ e i=1 ∧ e (i+1)≠1)).card ≤ K

/-- Bound the pure doubling ladders only at bottoms surviving a finite wheel. -/
def H2 : Prop := ∃ Y D : ℕ, 29≤Y ∧ ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ b L : ℕ, 1<b → b%15=1 → 78793 ∣ b-1 →
    (∀ t≤L, 2^t*(b-1)+1 ∈ P) →
    (∀ r ≤ Y, r.Prime → ∀ t<r, ¬ r ∣ 2^t*(b-1)+1) → L≤D

/-- Bound the stationary pieces, on which every vertex is 31 modulo 480. -/
def H3 : Prop := ∃ D : ℕ, ∀ m : ℕ, 0 < m → m % 2 = 0 → ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P → 41 ∈ P → 7 ∈ P →
    (2^m+1)*(1+3^764)*(∏ p ∈ P, (p+1)) = 2^(m+1)*3^764*∏ p ∈ P, p →
    ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i≤L, f i∈P ∧ f i%480=31) →
    (∀ i<L, ∃ e : ℕ, 1+f i=2^e*f (i+1)) → L≤D

theorem deep_source {p q e : ℕ} (hp : p%15=1) (hq : q%15=1) (different : e≠1)
    (edge : 1+p=2^e*q) : p%480=31 := by
  have deep : 5≤e := by
    by_contra! small
    have test := congrArg (·%15) edge
    change (1+p)%15=(2^e*q)%15 at test
    rw [Nat.mul_mod,hq] at test
    interval_cases e <;> norm_num at test ⊢ <;> omega
  have powdiv : (32:ℕ) ∣ 2^e := pow_dvd_pow _ deep
  have dvd : 32 ∣ 1+p := edge ▸ dvd_mul_of_dvd_left powdiv _
  have hp32 : p%32=31 := by omega
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 32)).mp
    (show Nat.ModEq 15 p 31 ∧ Nat.ModEq 32 p 31 from ⟨hp,hp32⟩)

theorem ladder_values (f : ℕ → ℕ) (s n : ℕ) (positive : 0<f (s+n))
    (steps : ∀ i<n, 1+f (s+i)=2*f (s+(i+1))) :
    ∀ t≤n, f (s+(n-t))=2^t*(f (s+n)-1)+1 := by
  intro t
  induction t with
  | zero => intro _; simp only [Nat.sub_zero,pow_zero,one_mul]; omega
  | succ t ih =>
    intro ht
    have up := ih (by omega)
    have link := steps (n-(t+1)) (by omega)
    rw [show n-(t+1)+1=n-t by omega,up] at link
    rw [pow_succ]
    nlinarith only [link]

/-- Fermat kills a ladder once its height reaches the bottom prime minus one. -/
theorem below_bottom {b L : ℕ} (prime : b.Prime) (odd : b≠2)
    (terms : ∀ t≤L, (2^t*(b-1)+1).Prime) : L < b-1 := by
  by_contra! tall
  let : Fact b.Prime := ⟨prime⟩
  have b3 : 3≤b := by have := prime.two_le; omega
  have nonzero : (2 : ZMod b) ≠ 0 := by
    intro zero
    have dvd := (ZMod.natCast_eq_zero_iff 2 b).mp zero
    exact odd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp dvd)
  have unity := ZMod.pow_card_sub_one_eq_one nonzero
  have divides : b ∣ 2^(b-1)*(b-1)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,unity,one_mul,
      Nat.cast_sub (by omega : 1≤b),ZMod.natCast_self,Nat.cast_one]
    ring
  have left : 2 ≤ (2:ℕ)^(b-1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤b-1)
  have lt : b < 2^(b-1)*(b-1)+1 := by
    have twice := Nat.mul_le_mul_right (b-1) left
    omega
  rcases (Nat.dvd_prime (terms _ tall)).mp divides with one|eq <;> omega

theorem small_prime_tests {b L Y : ℕ} (prime : b.Prime) (odd : b≠2)
    (terms : ∀ t≤L, (2^t*(b-1)+1).Prime) (large : Y≤L) :
    ∀ r ≤ Y, r.Prime → ∀ t<r, ¬ r ∣ 2^t*(b-1)+1 := by
  have above := below_bottom prime odd terms
  intro r rY rp t tr dvd
  have bottomLe : b ≤ 2^t*(b-1)+1 := by
    have lower := Nat.mul_le_mul_right (b-1) (Nat.one_le_pow t 2 (by decide : 0<2))
    omega
  rcases (Nat.dvd_prime (terms t (by omega))).mp dvd with one|eq
  · exact rp.ne_one one
  · omega

theorem sieve_factor {r n : ℕ} (rp : r.Prime) (test : ∀ z : Fin r, z.val≠0 →
      ∃ j : Fin r, (2^j.val*z.val+1)%r=0)
    (safe : ∀ j<r, ¬r ∣ 2^j*n+1) : r ∣ n := by
  by_contra miss
  let z : Fin r := ⟨n%r, Nat.mod_lt n rp.pos⟩
  obtain ⟨j,zero⟩ := test z (fun h => miss (Nat.dvd_of_mod_eq_zero h))
  apply safe j.val j.isLt
  have same := ((Nat.mod_modEq n r).mul_left (2^j.val)).add_right 1
  change (2^j.val*(n%r)+1)%r = (2^j.val*n+1)%r at same
  exact Nat.dvd_of_mod_eq_zero (same.symm.trans zero)

set_option maxRecDepth 12000 in
theorem wheel {Y n : ℕ} (hy : 29≤Y) (safe : ∀ r≤Y, r.Prime → ∀ t<r, ¬ r ∣ 2^t*n+1) :
    78793 ∣ n := by
  have w11 := sieve_factor (by decide : Nat.Prime 11) (by decide) (safe 11 (by omega) (by decide))
  have w13 := sieve_factor (by decide : Nat.Prime 13) (by decide) (safe 13 (by omega) (by decide))
  have w19 := sieve_factor (by decide : Nat.Prime 19) (by decide) (safe 19 (by omega) (by decide))
  have w29 := sieve_factor (by decide : Nat.Prime 29) (by decide) (safe 29 hy (by decide))
  exact (show Nat.Coprime (11*13*19) 29 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime (11*13) 19 by decide).mul_dvd_of_dvd_of_dvd
      ((show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd w11 w13) w19) w29

theorem rank_from_paths (valid : ℕ → Prop) (B : ℕ)
    (bound : ∀ L : ℕ, ∀ f e : ℕ → ℕ, (∀ i ≤ L, valid (f i)) →
       (∀ i < L, 1+f i=2^(e i)*f (i+1)) → L≤B) :
    ∃ rank : ℕ → ℕ, (∀ p, rank p ≤ B) ∧ ∀ p q, valid p → valid q →
        (∃ j : ℕ, p+1=2^j*q) → rank q < rank p := by
  classical
  let path (p L : ℕ) := ∃ f e : ℕ → ℕ, f 0=p ∧
    (∀ i ≤ L, valid (f i)) ∧ ∀ i < L, 1+f i=2^(e i)*f (i+1)
  let rank (p : ℕ) := Nat.findGreatest (path p) B
  refine ⟨rank,fun p => Nat.findGreatest_le _,?_⟩
  rintro p q vp vq ⟨j,edge⟩
  have base : path q 0 := ⟨fun _ => q,fun _ => 0,rfl,fun _ _ => vq,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨f,e,first,members,steps⟩ := Nat.findGreatest_spec (P:=path q) (Nat.zero_le B) base
  change ∀ i ≤ rank q, valid (f i) at members
  change ∀ i < rank q, 1+f i=2^(e i)*f (i+1) at steps
  let g : ℕ → ℕ := fun i => Nat.casesOn i p f
  let u : ℕ → ℕ := fun i => Nat.casesOn i j e
  have vertices (i : ℕ) (hi : i≤rank q+1) : valid (g i) := by
    cases i with
    | zero => exact vp
    | succ i => exact members i (by change i+1≤rank q+1 at hi; omega)
  have links (i : ℕ) (hi : i<rank q+1) : 1+g i=2^(u i)*g (i+1) := by
    cases i with
    | zero => change 1+p=2^j*f 0; rw [first]; simpa only [Nat.add_comm 1] using edge
    | succ i => exact steps i (by change i+1<rank q+1 at hi; omega)
  exact Nat.le_findGreatest (P:=path p) (bound _ g u vertices links) ⟨g,u,rfl,vertices,links⟩

lemma clean_block {A K : ℕ} (bad : ℕ → Prop) [DecidablePred bad] (apos : 0 < A)
    (budget : ((Finset.range (A*(K+1))).filter bad).card ≤ K) :
    ∃ s, s+A ≤ A*(K+1) ∧ ∀ i < A, ¬ bad (s+i) := by
  by_contra! hn
  have fail (b : Fin (K+1)) : ∃ i < A, bad (A*b.val+i) := by
    apply hn
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left A (by omega)
  choose j bound hit using fail
  let T := (Finset.range (A*(K+1))).filter bad
  let slot (b : Fin (K+1)) : T :=
    ⟨A*b.val+j b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Nat.mul_le_mul_left A (show b.val+1 ≤ K+1 by omega)
      rw [Nat.mul_succ] at this
      have := bound b
      omega),hit b⟩⟩
  have idx (b : Fin (K+1)) : (slot b).val / A = b.val := by
    dsimp only [slot]
    rw [Nat.mul_add_div apos, Nat.div_eq_of_lt (bound b), Nat.add_zero]
  have inj : Function.Injective slot := by
    intro b c eq
    apply Fin.ext
    rw [←idx b, ←idx c, eq]
  have hcard := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  change K+1 ≤ ((Finset.range (A*(K+1))).filter bad).card at hcard
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨K,switches⟩ ⟨Y,D,yLarge,ladders⟩ ⟨S,stationary⟩
  let A := max Y D
  let W := S+A+3
  let bound := W*(K+1)
  refine ⟨bound,?_⟩
  intro m positive even P prime noThree has41 has7 balance
  let valid (p : ℕ) := p∈P ∧ p%15=1
  have lengths (L : ℕ) (f e : ℕ → ℕ) (member : ∀ i≤L, valid (f i))
      (edges : ∀ i<L, 1+f i=2^(e i)*f (i+1)) : L≤bound := by
    have count := switches m positive even P prime noThree has41 has7 balance L f e member edges
    have pureBound (s n : ℕ) (room : s+n≤L) (pure : ∀ j<n, e (s+j)=1) : n≤A := by
      by_contra! long
      let b := f (s+n)
      have bottom := prime b (member _ room).1
      have values := ladder_values f s n bottom.1.pos (fun j hj => by
        have link := edges (s+j) (by omega)
        rw [pure j hj,pow_one] at link
        exact link)
      have selected (t : ℕ) (ht : t≤n) : 2^t*(b-1)+1∈P :=
        values t ht ▸ (member (s+(n-t)) (by omega)).1
      have tests := small_prime_tests bottom.1 bottom.2 (fun t ht => (prime _ (selected t ht)).1)
        ((le_max_left Y D).trans long.le)
      have limited := ladders m positive even P prime noThree has41 has7 balance b n
        bottom.1.one_lt (member _ room).2 (wheel yLarge tests) selected tests
      exact (not_lt_of_ge (limited.trans (le_max_right ..))) long
    have early (s : ℕ) (room : s+(S+2)≤L) : ∃ i < S+2, e (s+i)=1 := by
      by_contra! allDeep
      have same (i : ℕ) (hi : i≤S+1) : f (s+i)∈P ∧ f (s+i)%480=31 := by
        have ix : s+i<L := by omega
        exact ⟨(member _ ix.le).1,deep_source (member _ ix.le).2 (member (s+i+1) (by omega)).2
          (allDeep _ (by omega)) (edges _ ix)⟩
      have impossible := stationary m positive even P prime noThree has41 has7 balance (S+1)
        (fun i => f (s+i)) same (fun i hi => ⟨e (s+i),edges (s+i) (by omega)⟩)
      omega
    by_contra! long
    have within : W*(K+1)≤L := long.le
    let switch (i : ℕ) := i+1<L ∧ e i=1 ∧ e (i+1)≠1
    have lowCount := (card_le_card (filter_subset_filter switch (range_mono within))).trans count
    obtain ⟨s,room,absent⟩ := clean_block switch (by dsimp [W]; omega : 0<W) lowCount
    have window : s+(S+A+3)≤L := room.trans within
    obtain ⟨i,small,one⟩ := early s (by omega)
    have stays (j : ℕ) (hj : j<A+1) : e (s+i+j)=1 := by
      induction j with
      | zero => exact one
      | succ j ih =>
        have prev := ih (by omega)
        by_contra fail
        apply absent (i+j) (by dsimp [W]; omega)
        exact ⟨by omega,by simpa only [Nat.add_assoc] using prev,by simpa only [Nat.add_assoc] using fail⟩
    have impossible := pureBound (s+i) (A+1) (by omega) stays
    omega
  obtain ⟨rank,cap,down⟩ := rank_from_paths valid bound lengths
  exact ⟨rank,fun _ _ => cap _,fun p hp q hq p1 q1 edge => down p q ⟨hp,p1⟩ ⟨hq,q1⟩ edge⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1
