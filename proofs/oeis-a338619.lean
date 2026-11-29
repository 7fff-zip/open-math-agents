import OMAStatements.S_oeis_a338619
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Max

namespace GreedyTriple
open OMA.S_oeis_a338619

def ok (a b c : ℕ) : Prop :=
  (if Nat.gcd a b ≠ 1 then 1 else 0) +
  (if Nat.gcd a c ≠ 1 then 1 else 0) +
  (if Nat.gcd b c ≠ 1 then 1 else 0) = 1

def Rule (a : ℕ → ℕ) : Prop :=
  ∀ i c, 1 ≤ i → 0 < c → (∀ k, 1 ≤ k → k < i+2 → a k ≠ c) →
    ok (a i) (a (i+1)) c → a (i+2) ≤ c

theorem rule_after {a : ℕ→ℕ} (rule : Rule a) (i c : ℕ) (hi : 1 ≤ i) (hc : 0 < c)
    (unused : ∀ j, 1 ≤ j → a j ≠ c) (h : ok (a i) (a (i+1)) c) : a (i+2) ≤ c :=
  rule i c hi hc (fun j hj _ => unused j hj) h

end GreedyTriple

namespace GreedyTriple
open OMA.S_oeis_a338619

private theorem mem_le_sum {x} {xs : List ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he|he
    · subst y; simp
    · have := ih he
      simp only [List.sum_cons]
      omega

private theorem candidate_exists {xs : List ℕ} {a b : ℕ} (ha : 0 < a) (hb : 1 < b)
    (amem : a ∈ xs) (bmem : b ∈ xs) :
    ∃ c, 0 < c ∧ c∉xs ∧ ok a b c := by
  obtain ⟨q, hq', hq⟩ := Nat.exists_infinite_primes (xs.sum+1)
  have hqa : ¬ q ∣ a := by
    intro h
    have h1 := mem_le_sum amem
    have h2 := Nat.le_of_dvd ha h
    omega
  have hqb : ¬ q ∣ b := by
    intro h
    have h1 := mem_le_sum bmem
    have h2 := Nat.le_of_dvd (show 0 < b by omega) h
    omega
  have aq : Nat.Coprime a q := (hq.coprime_iff_not_dvd.mpr hqa).symm
  have bq : Nat.Coprime b q := (hq.coprime_iff_not_dvd.mpr hqb).symm
  have memq : q ∉ xs := by
    intro h
    have := mem_le_sum h
    omega
  by_cases hab : Nat.gcd a b = 1
  · obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
    have ap : Nat.Coprime a p := Nat.Coprime.of_dvd_right hpb (show Nat.Coprime a b from hab)
    have apq : Nat.gcd a (p*q) = 1 := ap.mul_right aq
    have bpq : Nat.gcd b (p*q) ≠ 1 := by
      intro hf
      have hd := Nat.dvd_gcd hpb (dvd_mul_right p q)
      rw [hf] at hd
      exact hp.ne_one (Nat.dvd_one.mp hd)
    refine ⟨p*q, Nat.mul_pos hp.pos hq.pos, ?_, by simp [ok, hab, apq, bpq]⟩
    intro h
    have hs := mem_le_sum h
    have hle := Nat.le_mul_of_pos_left q hp.pos
    omega
  · exact ⟨q, hq.pos, memq, by simp [ok, hab, show Nat.gcd a q=1 from aq, show Nat.gcd b q=1 from bq]⟩

private def old (xs : List ℕ) := xs.tail.headD 2
private def recent (xs : List ℕ) := xs.headD 2
private def Cand (xs : List ℕ) (c : ℕ) : Prop :=
  0 < c ∧ c∉xs ∧ ok (old xs) (recent xs) c

private noncomputable def nextVal (xs : List ℕ) : ℕ := by
  classical
  exact if h : ∃ c, Cand xs c then Nat.find h else 0

private theorem nextVal_spec {xs : List ℕ} (h : ∃ c, Cand xs c) :
    Cand xs (nextVal xs) := by
  classical
  unfold nextVal
  rw [dif_pos h]
  exact Nat.find_spec h

private theorem nextVal_min {xs : List ℕ} {c : ℕ} (h : Cand xs c) : nextVal xs ≤ c := by
  classical
  unfold nextVal
  have he : ∃ c, Cand xs c := ⟨c, h⟩
  rw [dif_pos he]
  exact Nat.find_min' he h

private noncomputable def hist : ℕ → List ℕ
  | 0 => [2, 1]
  | n+1 => nextVal (hist n) :: hist n

private theorem hist_nonempty (n : ℕ) : hist n ≠ [] := by cases n <;> simp [hist]

private theorem hist_tail_nonempty (n : ℕ) : (hist n).tail ≠ [] := by
  cases n with
  | zero => decide
  | succ n => simpa [hist] using hist_nonempty n

private theorem recent_mem (n : ℕ) : recent (hist n) ∈ hist n := by
  cases n <;> simp [hist, recent]

private theorem old_mem (n : ℕ) : old (hist n) ∈ hist n := by
  cases n with
  | zero => simp [old, hist]
  | succ n =>
    simp only [hist, old, List.tail_cons]
    exact List.mem_cons_of_mem _ (recent_mem n)

private theorem one_mem (n : ℕ) : 1 ∈ hist n := by
  induction n with
  | zero => simp [hist]
  | succ n ih => exact List.mem_cons_of_mem _ ih

private theorem hist_valid (n : ℕ) :
    (∀ x ∈ hist n, 0 < x) ∧ 1 < recent (hist n) ∧ Cand (hist n) (nextVal (hist n)) := by
  induction n with
  | zero =>
    have ha : ∀ x ∈ hist 0, 0 < x := by simp [hist]
    have hb : 1 < recent (hist 0) := by decide
    refine ⟨ha, hb, ?_⟩
    exact nextVal_spec (candidate_exists (ha _ (old_mem 0)) hb (old_mem 0) (recent_mem 0))
  | succ n ih =>
    have ha : ∀ x ∈ hist (n+1), 0 < x := by
      intro x hx
      rcases List.mem_cons.mp hx with he|he
      · rw [he]
        exact ih.2.2.1
      · exact ih.1 x he
    have hb : 1 < recent (hist (n+1)) := by
      change 1 < nextVal (hist n)
      have hn := ih.2.2.1
      have he : nextVal (hist n) ≠ 1 := by
        intro eq
        exact ih.2.2.2.1 (eq ▸ one_mem n)
      omega
    refine ⟨ha, hb, ?_⟩
    exact nextVal_spec (candidate_exists (ha _ (old_mem (n+1))) hb (old_mem (n+1)) (recent_mem (n+1)))

noncomputable def seq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => recent (hist n)

private theorem seq_hist_pair (n : ℕ) :
    old (hist n) = seq (n+1) ∧ recent (hist n) = seq (n+2) := by
  cases n <;> exact ⟨rfl, rfl⟩

private theorem seq_succ (n : ℕ) : seq (n+3) = nextVal (hist n) := rfl

private theorem mem_hist (n x : ℕ) :
    x ∈ hist n ↔ ∃ i, 1 ≤ i ∧ i ≤ n+2 ∧ seq i=x := by
  induction n with
  | zero =>
    simp only [hist, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨i, hi, h2, hix⟩
      have : i=1 ∨ i=2 := by omega
      rcases this with rfl|rfl
      · exact Or.inr hix.symm
      · exact Or.inl hix.symm
  | succ n ih =>
    simp only [hist, List.mem_cons, ih,← seq_succ]
    constructor
    · rintro (rfl|⟨i, hi, h2, rfl⟩)
      · exact ⟨n+3, by omega, by omega, rfl⟩
      · exact ⟨i, hi, by omega, rfl⟩
    · rintro ⟨i, hi, h2, hix⟩
      by_cases h : i=n+3
      · subst i
        exact Or.inl hix.symm
      · exact Or.inr ⟨i, hi, by omega, hix⟩

private theorem seq_inj_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : seq i ≠ seq j := by
  by_cases hj : j ≤ 2
  · have he : i=1 := by omega
    have hf : j=2 := by omega
    subst i; subst j
    decide
  · let n := j-3
    have e : j=n+3 := by omega
    have ne := (hist_valid n).2.2.2.1
    intro eq
    apply ne
    exact (mem_hist n _).2 ⟨i, hi, by omega, eq.trans (e ▸ seq_succ n)⟩

theorem seq_valid : Valid seq := by
  constructor
  · intro i hi
    apply (hist_valid i).1 (seq i)
    exact (mem_hist i _).2 ⟨i, hi, by omega, rfl⟩
  · constructor
    · intro i j hi hj eq
      rcases lt_trichotomy i j with lt|e|lt
      · exact (seq_inj_lt hi lt eq).elim
      · exact e
      · exact (seq_inj_lt hj lt eq.symm).elim
    · intro i hi
      let n := i-1
      have he : i=n+1 := by omega
      rw [he]
      have h := (hist_valid n).2.2.2.2
      change ok (old _) (recent _) (nextVal _) at h
      rw [(seq_hist_pair n).1,(seq_hist_pair n).2,←seq_succ] at h
      exact h

theorem seq_rule : Rule seq := by
  intro i c hi pc un hp
  let n := i-1
  have he : i=n+1 := by omega
  rw [he] at un hp ⊢
  have hc : Cand (hist n) c := by
    refine ⟨pc, ?_, ?_⟩
    · intro hm
      obtain ⟨k, hk, hkn, eq⟩ := (mem_hist n c).1 hm
      exact un k hk (by omega) eq
    · rw [(show old (hist n)=seq (n+1) from (seq_hist_pair n).1),
          (show recent (hist n)=seq (n+2) from (seq_hist_pair n).2)]
      exact hp
  exact nextVal_min hc

theorem seq_lex : LexMin seq := by
  classical
  refine ⟨seq_valid, ?_⟩
  intro b hb
  by_cases he : ∀ i, 1 ≤ i → seq i=b i
  · exact Or.inl he
  · have hex : ∃ i, 1 ≤ i ∧ seq i ≠ b i := by
      by_contra hn
      apply he
      intro i hi
      by_contra hne
      exact hn ⟨i, hi, hne⟩
    let k := Nat.find hex
    have hk : 1 ≤ k ∧ seq k ≠ b k := Nat.find_spec hex
    have hp : ∀ i, 1 ≤ i → i < k → seq i=b i := by
      intro i hi hlt
      by_contra hn
      exact (Nat.find_min hex hlt) ⟨hi, hn⟩
    refine Or.inr ⟨k, hk.1, hp, ?_⟩
    have hle : seq k ≤ b k := by
      by_cases h1 : k=1
      · rw [h1]
        exact hb.1 1 (by decide)
      by_cases h2 : k=2
      · rw [h2]
        have eq : seq 1 = b 1 := hp 1 (by decide) (by omega)
        have diff : b 2 ≠ b 1 := fun h => by
          have hbad := hb.2.1 2 1 (by decide) (by decide) h
          omega
        change 2 ≤ b 2
        have bp := hb.1 2 (by decide)
        change 1=b 1 at eq
        omega
      · let i := k-2
        have ei : i+2=k := by omega
        have pi : 1 ≤ i := by omega
        rw [←ei]
        apply seq_rule i (b (i+2)) pi (hb.1 _ (by omega))
        · intro j hj lj eq
          have h := hb.2.1 j (i+2) hj (by omega) ((hp j hj (by omega)).symm.trans eq)
          omega
        · rw [hp i pi (by omega), hp (i+1) (by omega) (by omega)]
          exact hb.2.2 i pi
    exact lt_of_le_of_ne hle hk.2

theorem lex_eq {a b : ℕ→ℕ} (ha : LexMin a) (hb : LexMin b) :
    ∀ i, 1 ≤ i → a i=b i := by
  rcases ha.2 b hb.1 with h|⟨k, hk, hprev, hlt⟩
  · exact h
  rcases hb.2 a ha.1 with h|⟨l, hl, hother, hgt⟩
  · exact fun i hi => (h i hi).symm
  rcases lt_trichotomy k l with h|h|h
  · have qe := hother k hk h
    omega
  · subst l
    omega
  · have qe := hprev l hl h
    omega

end GreedyTriple

namespace GreedyTriple
open OMA.S_oeis_a338619

private theorem mem_sum {x} {xs : List ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he|he
    · subst y; simp
    · have := ih he
      simp only [List.sum_cons]
      omega

theorem escape_of_valid {a : ℕ → ℕ} (hV : Valid a) :
    ∀ M, ∃ N, ∀ i, N ≤ i → M < a i := by
  classical
  intro M
  let index (m : ℕ) := if h : ∃ i, 1 ≤ i ∧ a i=m then Nat.find h else 0
  let xs := (List.range (M+1)).map index
  refine ⟨xs.sum+1, ?_⟩
  intro i hi
  by_contra hf
  have hmi : a i < M+1 := by omega
  have hpos : 1 ≤ i := by omega
  have hex : ∃ j, 1 ≤ j ∧ a j=a i := ⟨i, hpos, rfl⟩
  have he : index (a i) = i := by
    have h := Nat.find_spec hex
    unfold index
    rw [dif_pos hex]
    exact hV.2.1 _ _ h.1 hpos h.2
  have hxs : index (a i) ∈ xs :=
    List.mem_map.mpr ⟨a i, List.mem_range.mpr hmi, rfl⟩
  have hb := mem_sum hxs
  omega

end GreedyTriple

namespace GreedyTriple
open OMA.S_oeis_a338619

private theorem escape {a : ℕ → ℕ} (hV : Valid a) (B : ℕ) :
    ∃ N, ∀ i, N ≤ i → 1 ≤ i → B < a i := by
  let S : Set ℕ := {i | 1 ≤ i ∧ a i ≤ B}
  have hBound : (a '' S).Finite := (Finset.range (B+1)).finite_toSet.subset (by
    rintro _ ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hi.2))
  have hf : S.Finite := hBound.of_finite_image (by
    intro i hi j hj hij
    exact hV.2.1 i j hi.1 hj.1 hij)
  obtain ⟨M, hM⟩ := hf.bddAbove
  refine ⟨M+1, ?_⟩
  intro i hi hi'
  by_contra! h
  have hb : i ≤ M := hM (show i ∈ S from ⟨hi', h⟩)
  omega

private theorem primeSupportUnbounded {a : ℕ → ℕ} (hV : Valid a) (rule : Rule a)
    (B : ℕ) : ∃ q, B < q ∧ q.Prime ∧ ∃ i, 1 ≤ i ∧ q ∣ a i := by
  by_contra! hy
  have hbound : ∀ q, q.Prime → ∀ i, 1 ≤ i → q ∣ a i → q ≤ B := by
    intro q hq i hi h
    by_contra! hlt
    exact hy q hlt hq i hi h
  obtain ⟨q, hqB, hq⟩ := Nat.exists_infinite_primes (B+1)
  have hqFresh (i : ℕ) (hi : 1 ≤ i) : ¬q ∣ a i := by
    intro h
    have := hbound q hq i hi h
    omega
  obtain ⟨N, hN⟩ := escape hV (q*B+q+1)
  let i := N+1
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hlarge : q*B+q+1 < a (i+2) := hN _ (by dsimp [i]; omega) (by omega)
  have hqA : (a i).Coprime q := (hq.coprime_iff_not_dvd.2 (hqFresh i hi)).symm
  have hqC : (a (i+1)).Coprime q :=
    (hq.coprime_iff_not_dvd.2 (hqFresh (i+1) (by omega))).symm
  by_cases hra : (a i).Coprime (a (i+1))
  · have hAi : a i ≠ 1 := by
      have hh := hN i (by dsimp [i]; omega) hi
      omega
    obtain ⟨r, hr, hrA⟩ := Nat.exists_prime_and_dvd hAi
    have hrB := hbound r hr i hi hrA
    have hrC : ¬ r ∣ a (i+1) := by
      intro hr'
      have h1 := Nat.dvd_gcd hrA hr'
      rw [show Nat.gcd (a i) (a (i+1)) = 1 from hra] at h1
      exact hr.not_dvd_one h1
    have hAC : ¬ (a i).Coprime (q*r) := Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r, hr, hrA, dvd_mul_left r q⟩
    have hCC : (a (i+1)).Coprime (q*r) :=
      Nat.coprime_mul_iff_right.mpr ⟨hqC,(hr.coprime_iff_not_dvd.2 hrC).symm⟩
    have hok : ok (a i) (a (i+1)) (q*r) := by
      change Nat.gcd (a i) (a (i+1)) = 1 at hra
      change Nat.gcd (a i) (q*r) ≠ 1 at hAC
      change Nat.gcd (a (i+1)) (q*r) = 1 at hCC
      simp [ok, hra, hAC, hCC]
    have hle := rule_after rule i (q*r) hi (Nat.mul_pos hq.pos hr.pos) (by
      intro j hj he
      exact hqFresh j hj (he ▸ dvd_mul_right q r)) hok
    have hle' := Nat.mul_le_mul_left q hrB
    omega
  · have hok : ok (a i) (a (i+1)) q := by
      change Nat.gcd (a i) (a (i+1)) ≠ 1 at hra
      change Nat.gcd (a i) q = 1 at hqA
      change Nat.gcd (a (i+1)) q = 1 at hqC
      simp [ok, hra, hqA, hqC]
    have hle := rule_after rule i q hi hq.pos (by
      intro j hj he
      exact hqFresh j hj (he ▸ dvd_refl q)) hok
    omega

theorem primeInf {a : ℕ → ℕ} (hV : Valid a) (rule : Rule a) {p : ℕ} (hp : p.Prime) :
    ∀ N, ∃ i, N ≤ i ∧ 1 ≤ i ∧ p ∣ a i := by
  intro N
  by_contra! h
  let M := (Finset.range (N+3)).sup a
  have hM (i : ℕ) (hi : i < N+3) : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr hi)
  let u := p^(M+1)
  have huM : M < u := lt_trans (Nat.lt_succ_self M) (Nat.lt_pow_self hp.one_lt)
  have hu : 0 < u := Nat.pow_pos hp.pos
  have hpu : p ∣ u := by
    dsimp [u]
    rw [Nat.pow_succ]
    exact dvd_mul_left p _
  obtain ⟨q, hqB, hq, hex⟩ := primeSupportUnbounded hV rule u
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  change 1 ≤ j ∧ q ∣ a j at hj
  have hjN : N+3 ≤ j := by
    by_contra! hlt
    have hh := hM j hlt
    have hle := Nat.le_of_dvd (hV.1 j hj.1) hj.2
    omega
  let i := j-2
  have hi : 1 ≤ i := by dsimp [i]; omega
  have hiN : N ≤ i := by dsimp [i]; omega
  have he : i+2 = j := by dsimp [i]; omega
  have hqNot (k : ℕ) (hk : 1 ≤ k) (hkj : k < j) : ¬ q ∣ a k := by
    intro hd
    exact (Nat.find_min hex hkj) ⟨hk, hd⟩
  obtain ⟨r, hr⟩ := hj.2
  have hrPos : 0 < r := by
    by_contra! hz
    have hzero : r = 0 := by omega
    rw [hzero, Nat.mul_zero] at hr
    have := hV.1 j hj.1
    omega
  have hcPos : 0 < u*r := Nat.mul_pos hu hrPos
  have hunused (k : ℕ) (hk : 1 ≤ k) : a k ≠ u*r := by
    intro heq
    by_cases hkN : N ≤ k
    · exact h k hkN hk (heq ▸ dvd_trans hpu (dvd_mul_right u r))
    · have hl := hM k (by omega)
      have hle := Nat.le_of_dvd hcPos (dvd_mul_right u r)
      omega
  have hsame (k : ℕ) (hk : 1 ≤ k) (hkN : N ≤ k) (hkj : k < j) :
      Nat.gcd (a k) (u*r) = 1 ↔ Nat.gcd (a k) (q*r) = 1 := by
    change (a k).Coprime (u*r) ↔ (a k).Coprime (q*r)
    have hpC : (a k).Coprime u := hp.coprime_pow_of_not_dvd (h k hkN hk)
    have hqC : (a k).Coprime q := (hq.coprime_iff_not_dvd.mpr (hqNot k hk hkj)).symm
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
    exact ⟨fun h => ⟨hqC, h.2⟩, fun h => ⟨hpC, h.2⟩⟩
  have hok : ok (a i) (a (i+1)) (u*r) := by
    have hh : ok (a i) (a (i+1)) (q*r) := by
      rw [←hr,←he]
      exact hV.2.2 i hi
    have h1 := hsame i hi hiN (by omega)
    have h2 := hsame (i+1) (by omega) (by omega) (by omega)
    by_cases hz : Nat.gcd (a i) (u*r) = 1 <;>
      by_cases hw : Nat.gcd (a (i+1)) (u*r) = 1 <;>
      simp_all [ok]
  have hle := rule_after rule i (u*r) hi hcPos hunused hok
  rw [he, hr] at hle
  have hlt := Nat.mul_lt_mul_of_pos_right hqB hrPos
  omega

end GreedyTriple

namespace GreedyTriple
open OMA.S_oeis_a338619

private theorem tripleGood {a : ℕ → ℕ} (h : Valid a) (i : ℕ) (hi : 1 ≤ i) :
    ok (a i) (a (i+1)) (a (i+2)) := h.2.2 i hi

private theorem twoEdges {x y z : ℕ} (h : ok x y z)
    (hxy : ¬ x.Coprime y) (hyz : ¬ y.Coprime z) : False := by
  unfold ok at h
  have hxy' : x.gcd y ≠ 1 := hxy
  have hyz' : y.gcd z ≠ 1 := hyz
  rw [if_pos hxy', if_pos hyz'] at h
  omega

private theorem omitsBad {a : ℕ → ℕ} {k : ℕ} (h : Rule a) (hk : 0 < k)
    (missing : ∀ i, 1 ≤ i → a i ≠ k)
    {i : ℕ} (hi : 1 ≤ i) (large : k < a (i+2)) : ¬ ok (a i) (a (i+1)) k :=
  fun hg => (not_le_of_gt large) (rule_after h i k hi hk missing hg)

private theorem mixedHasEdge {x y k : ℕ} (h : ¬ok x y k)
    (mixed : (x.Coprime k ∧ ¬ y.Coprime k) ∨ (¬ x.Coprime k ∧ y.Coprime k)) :
    ¬ x.Coprime y := by
  intro hxy
  apply h
  change x.gcd y = 1 at hxy
  rcases mixed with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · change x.gcd k = 1 at hx
    change y.gcd k ≠ 1 at hy
    simp [ok, hxy, hx, hy]
  · change x.gcd k ≠ 1 at hx
    change y.gcd k = 1 at hy
    simp [ok, hxy, hx, hy]

private theorem whiteCoprime {x y k : ℕ} (h : ¬ok x y k)
    (hx : x.Coprime k) (hy : y.Coprime k) : x.Coprime y := by
  by_contra hxy
  change x.gcd y ≠ 1 at hxy
  exact h (by simp [ok, hxy, hx.gcd_eq_one, hy.gcd_eq_one])

private theorem sharesVia {d x y : ℕ} (hd : 1 < d) (hx : d ∣ x) (hy : d ∣ y) :
    ¬x.Coprime y :=
  Nat.not_coprime_of_dvd_of_dvd hd hx hy

private theorem powHasFactor {p e : ℕ} (he : 0 < e) : p ∣ p^e := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  rw [pow_succ]
  exact Nat.dvd_mul_left _ _

private theorem primePowIn {a : ℕ → ℕ} (hV : Valid a) (rule : Rule a)
    (escape : ∀ M, ∃ N, ∀ i, N ≤ i → M < a i)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (pm : ∀ N, ∃ i, N ≤ i ∧ 1 ≤ i ∧ p ∣ a i) :
    ∃ i, 1 ≤ i ∧ a i = p^e := by
  by_contra! missing
  obtain ⟨N, hN⟩ := escape (p^e)
  obtain ⟨i, hi, _, hpi⟩ := pm (N+2)
  let j := i-1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have heq : j+1=i := by dsimp [j]; omega
  rw [←heq] at hpi
  have hc : ¬ (a (j+1)).Coprime (p^e) := sharesVia hp.one_lt hpi (powHasFactor he)
  have nb (k : ℕ) (hk : 1 ≤ k) (hl : N ≤ k+2) := omitsBad rule
    (Nat.pow_pos hp.pos) missing hk (hN _ hl)
  have hleft : ¬(a j).Coprime (a (j+1)) := by
    by_cases h : (a j).Coprime (p^e)
    · exact mixedHasEdge (nb j hj (by omega)) (Or.inl ⟨h, hc⟩)
    · exact sharesVia hp.one_lt (Classical.byContradiction fun hpj =>
        h (hp.coprime_pow_of_not_dvd hpj)) hpi
  have hright : ¬(a (j+1)).Coprime (a (j+2)) := by
    by_cases h : (a (j+2)).Coprime (p^e)
    · exact mixedHasEdge (nb (j+1) (by omega) (by rw [heq]; omega)) (Or.inr ⟨hc, h⟩)
    · exact sharesVia hp.one_lt hpi (Classical.byContradiction fun hpj =>
        h (hp.coprime_pow_of_not_dvd hpj))
  exact twoEdges (tripleGood hV j hj) hleft hright

private theorem noLateMultiple {a : ℕ → ℕ} {k N i : ℕ} (hV : Valid a) (rule : Rule a)
    (hk : 1 < k) (missing : ∀ i, 1 ≤ i → a i ≠ k)
    (hN : ∀ i, N ≤ i → k < a i)
    (hi : N+2 ≤ i) : ¬ k ∣ a i := by
  intro hd
  let j := i-1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have heq : j+1=i := by dsimp [j]; omega
  rw [←heq] at hd
  have hc : ¬ (a (j+1)).Coprime k := sharesVia hk hd (dvd_refl _)
  have nb (k' : ℕ) (hk' : 1 ≤ k') (hl : N ≤ k'+2) := omitsBad rule
    (by omega : 0 < k) missing hk' (hN _ hl)
  have hleft : ¬(a j).Coprime (a (j+1)) := by
    by_cases h : (a j).Coprime k
    · exact mixedHasEdge (nb j hj (by omega)) (Or.inl ⟨h, hc⟩)
    · exact fun hxy => h (Nat.Coprime.coprime_dvd_right hd hxy)
  have hright : ¬(a (j+1)).Coprime (a (j+2)) := by
    by_cases h : (a (j+2)).Coprime k
    · exact mixedHasEdge (nb (j+1) (by omega) (by rw [heq]; omega)) (Or.inr ⟨hc, h⟩)
    · exact fun hxy => h (Nat.Coprime.coprime_dvd_right hd hxy.symm)
  exact twoEdges (tripleGood hV j hj) hleft hright

private theorem whitePairCandidate {x y k q e : ℕ} (hp : q.Prime) (he : 0 < e)
    (hx : x = q^e) (hy : y.Coprime k) (hxy : x.Coprime y) :
    ok x y (k*q) ∧ ok y x (k*q) := by
  have hd : q ∣ x := hx ▸ powHasFactor he
  have hnq : ¬ q ∣ y := fun h => sharesVia hp.one_lt hd h hxy
  have hyM : y.Coprime (k*q) := hy.mul_right (hp.coprime_iff_not_dvd.mpr hnq).symm
  have hxM : x.gcd (k*q) ≠ 1 := sharesVia hp.one_lt hd (Nat.dvd_mul_left q k)
  constructor
  · simp [ok, hxy.gcd_eq_one, hyM.gcd_eq_one, hxM]
  · simp [ok, hxy.symm.gcd_eq_one, hyM.gcd_eq_one, hxM]

theorem surj_of_rule {a : ℕ → ℕ} (hV : Valid a) (rule : Rule a) (one : a 1 = 1)
    (escape : ∀ M, ∃ N, ∀ i, N ≤ i → M < a i)
    (primeInf : ∀ p : ℕ, p.Prime → ∀ N, ∃ i, N ≤ i ∧ 1 ≤ i ∧ p ∣ a i)
    (k : ℕ) (hk : 1 ≤ k) : ∃ i, 1 ≤ i ∧ a i = k := by
  by_contra! missing
  have hk' : 1 < k := by
    by_contra! hh
    have hEq : k = 1 := by omega
    exact missing 1 (by decide) (one.trans hEq.symm)
  obtain ⟨N, hN⟩ := escape k
  let L := (Finset.range (N+2)).sup a
  have early (i : ℕ) (hi : i < N+2) : a i ≤ L :=
    Finset.le_sup (Finset.mem_range.mpr hi)
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (max L k+1)
  have hqk : ¬q ∣ k := fun hd => by
    have hx := Nat.le_of_dvd (by omega : 0 < k) hd
    omega
  let M := k*q
  have hMq : q ≤ M := by
    simpa [M] using Nat.mul_le_mul_right q hk
  have hM : 0 < M := hp.pos.trans_le hMq
  have absentM (i : ℕ) (_ : 1 ≤ i) : a i ≠ M := by
    intro h
    by_cases hi : i < N+2
    · have hd := early i hi
      rw [h] at hd
      omega
    · apply noLateMultiple (i := i) (N := N) hV rule hk' missing hN (by omega)
      rw [h]
      exact Nat.dvd_mul_right k q
  obtain ⟨T, hT⟩ := escape M
  let H := max T N+4
  let C := (Finset.range H).sup a
  let e := C+1
  have eh : 0 < e := by simp [e]
  obtain ⟨i, _, hqi⟩ := primePowIn hV rule escape hp eh (primeInf q hp)
  have late : H ≤ i := by
    by_contra! hi
    have low : a i ≤ C := Finset.le_sup (Finset.mem_range.mpr hi)
    have hh : e < q^e := Nat.lt_pow_self hp.one_lt
    rw [hqi] at low
    omega
  let j := i-1
  have hj : 1 ≤ j := by dsimp [H, j] at *; omega
  have heq : j+1=i := by dsimp [H, j] at *; omega
  have nb (l : ℕ) (hl : 1 ≤ l) (hs : N ≤ l+2) := omitsBad rule (by omega : 0 < k)
    missing hl (hN _ hs)
  rw [←heq] at hqi
  have hc : (a (j+1)).Coprime k := by
    rw [hqi]
    exact (hp.coprime_pow_of_not_dvd hqk).symm
  have hNj : N ≤ j+2 := by dsimp [H] at late; omega
  have hTj : T ≤ j+2 := by dsimp [H] at late; omega
  by_cases left : (a j).Coprime k
  · have hn := whiteCoprime (nb j hj hNj) left hc
    have good := (whitePairCandidate hp eh hqi left hn.symm).2
    exact (not_le_of_gt (hT _ hTj)) (rule_after rule j M hj hM absentM good)
  · have hright : (a (j+2)).Coprime k := by
      by_contra right
      exact twoEdges (tripleGood hV j hj)
        (mixedHasEdge (nb j hj hNj) (Or.inr ⟨left, hc⟩))
        (mixedHasEdge (nb (j+1) (by omega) (by omega)) (Or.inl ⟨hc, right⟩))
    have hn := whiteCoprime (nb (j+1) (by omega) (by omega)) hc hright
    have good := (whitePairCandidate hp eh hqi hright hn).1
    exact (not_le_of_gt (hT ((j+1)+2) (by omega)))
      (rule_after rule (j+1) M (by omega) hM absentM good)

end GreedyTriple

open OMA.S_oeis_a338619 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338619.main := by
  refine ⟨⟨GreedyTriple.seq, GreedyTriple.seq_lex⟩, ?_⟩
  intro a ha
  have eq := GreedyTriple.lex_eq ha GreedyTriple.seq_lex
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ha.1.1 x hx
  · intro x hx y hy e
    exact ha.1.2.1 x y hx hy e
  · intro m hm
    obtain ⟨i, hi, hv⟩ := GreedyTriple.surj_of_rule GreedyTriple.seq_valid GreedyTriple.seq_rule rfl (GreedyTriple.escape_of_valid GreedyTriple.seq_valid) (fun p hp => GreedyTriple.primeInf GreedyTriple.seq_valid GreedyTriple.seq_rule hp) m hm
    exact ⟨i, hi,(eq i hi).trans hv⟩

