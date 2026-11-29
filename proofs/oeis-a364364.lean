import OMAStatements.S_oeis_a364364

-- Problem: oeis-a364364
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a364364.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A364364

open OMA.S_oeis_a364364
open scoped Classical

theorem len (t : ℕ) : (terms t).length = t + 3 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [terms, ih]

theorem stable {i t u : ℕ} (hi : i < t + 3) (h : t ≤ u) :
    (terms u).getD i 0 = (terms t).getD i 0 := by
  induction u, h using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    rw [terms, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [len]; omega)]
    exact ih

theorem at_hist {n t : ℕ} (hn : 0 < n) (ht : n ≤ t + 3) :
    (terms t).getD (n - 1) 0 = a n := by
  unfold a
  rcases le_total n t with h | h
  · exact stable (by omega) h
  · exact (stable (by omega) h).symm

theorem init1 : a 1 = 1 := (at_hist (t:=0) (by decide) (by decide)).symm
theorem init2 : a 2 = 2 := (at_hist (t:=0) (by decide) (by decide)).symm
theorem init3 : a 3 = 3 := (at_hist (t:=0) (by decide) (by decide)).symm

theorem pick_eq (t : ℕ) : a (t + 4) = OMA.S_oeis_a364364.next (terms t) := by
  rw [← at_hist (t:=t + 1) (by omega) (by omega), terms]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [len]; omega)]
  simp [len]

theorem hist (t m : ℕ) : m ∈ terms t ↔ ∃ i, 0 < i ∧ i < t + 4 ∧ a i=m := by
  induction t with
  | zero =>
    constructor
    · intro h
      simp [terms] at h
      rcases h with rfl|rfl|rfl
      · exact ⟨1, by decide, by decide, init1⟩
      · exact ⟨2, by decide, by decide, init2⟩
      · exact ⟨3, by decide, by decide, init3⟩
    · rintro ⟨i,hi,hi',rfl⟩
      interval_cases i <;> simp [terms, init1, init2, init3]
  | succ t ih =>
    rw [terms, List.mem_append, List.mem_singleton, ← pick_eq, ih]
    constructor
    · rintro (⟨i,hi,hu,he⟩|rfl)
      · exact ⟨i,hi,by omega,he⟩
      · exact ⟨t + 4,by omega,by omega,rfl⟩
    · rintro ⟨i,hi,hu,he⟩
      by_cases h : i=t + 4
      · exact Or.inr (h ▸ he.symm)
      · exact Or.inl ⟨i,hi,by omega,he⟩

def branch (n : ℕ) : Prop :=
  (a (n - 3)).Coprime (a (n - 2)) ∧ (a (n - 2)).Coprime (a (n - 1)) ∧
    (a (n - 3)).Coprime (a (n - 1))

def fresh (n m : ℕ) : Prop := ∀ i, 0 < i → i < n → a i ≠ m

def eligible (n m : ℕ) : Prop := 0 < m ∧ fresh n m ∧
  (if branch n then ¬m.Coprime (a (n - 1)) else m.Coprime (a (n - 2)))

theorem last_eq (t : ℕ) : (terms t).getLastD 0 = a (t + 3) := by
  cases t with
  | zero => exact init3.symm
  | succ t => simp [terms, pick_eq, Nat.add_assoc]

theorem inf_eq {n : ℕ} (hn : 4 ≤ n) : a n = sInf {m | eligible n m} := by
  classical
  obtain ⟨t,rfl⟩ : ∃ t, n=t + 4 := ⟨n - 4,by omega⟩
  rw [pick_eq]
  unfold OMA.S_oeis_a364364.next
  rw [len, last_eq]
  have hi := at_hist (n:=t + 1) (t:=t) (by omega) (by omega)
  have hj := at_hist (n:=t + 2) (t:=t) (by omega) (by omega)
  have hu (m : ℕ) : m ∉ terms t ↔ fresh (t + 4) m := by
    simp [hist, fresh]
  have hi' : (terms t).getD t 0 = a (t + 1) := by simpa using hi
  have hj' : (terms t).getD (t + 1) 0 = a (t + 2) := by simpa using hj
  simp only [show t + 3 - 3=t by omega, show t + 3 - 2=t + 1 by omega, hi', hj']
  split
  · rename_i hh
    have h : branch (t + 4) := hh
    simp only [eligible, if_pos h, hu, show t + 4 - 1 = t + 3 by omega]
  · rename_i hh
    have h : ¬branch (t + 4) := hh
    simp only [eligible, if_neg h, hu, show t + 4 - 2 = t + 2 by omega]

theorem bound_mem (l : List ℕ) {m : ℕ} (h : m∈l) : m ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem choose_spec (t : ℕ) (hj : 0 < a (t + 2)) (hk : 1 < a (t + 3)) :
    eligible (t + 4) (a (t + 4)) := by
  classical
  rw [inf_eq (n:=t + 4) (by omega)]
  apply Nat.sInf_mem (s := {m | eligible (t + 4) m})
  let b := (terms t).foldr max 0
  have free {m} (hm : b < m) : fresh (t + 4) m := by
    intro i hi hi' he
    exact hm.not_ge (bound_mem _ ((hist t m).mpr ⟨i,hi,hi',he⟩))
  by_cases h : branch (t + 4)
  · let k := a (t + 3)
    have kpos : 0 < k := by dsimp [k]; omega
    have large : b < k * (b + 1) := by nlinarith
    refine ⟨k * (b + 1), ?_⟩
    simp only [Set.mem_setOf_eq, eligible, if_pos h]
    refine ⟨by omega,free large,?_⟩
    change ¬ Nat.Coprime (k * (b + 1)) k
    simp [Nat.Coprime, k, show a (t + 3) ≠ 1 by omega]
  · obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (max b (a (t + 2)) + 1)
    have hb : b < p := by omega
    have ha : a (t + 2) < p := by omega
    refine ⟨p, pp.pos, free hb, ?_⟩
    simp only [if_neg h]
    exact pp.coprime_iff_not_dvd.mpr (fun hd => ha.not_ge (Nat.le_of_dvd hj hd))

theorem valid (t : ℕ) : 0 < a (t + 2) ∧ 1 < a (t + 3) := by
  induction t with
  | zero => simp [init2, init3]
  | succ t ih =>
    have h := choose_spec t ih.1 ih.2
    have h1 := h.2.1 1 (by decide) (by omega)
    rw [init1] at h1
    have hpos := h.1
    exact ⟨by exact Nat.zero_lt_of_lt ih.2,by change 1 < a (t + 4); omega⟩

theorem spec {n} (hn : 4 ≤ n) : eligible n (a n) := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t + 4 := ⟨n - 4,by omega⟩
  exact choose_spec t (valid t).1 (valid t).2

theorem apos {n} (hn : 0 < n) : 0 < a n := by
  by_cases h : 4 ≤ n
  · exact (spec h).1
  · interval_cases n <;> simp [init1,init2,init3]

theorem ainj {i j} (hi : 0 < i) (hj : 0 < j) (h : a i=a j) : i=j := by
  have aux {s t} (hs : 0 < s) (hst : s < t) : a s ≠ a t := by
    by_cases ht : 4 ≤ t
    · exact (spec ht).2.1 s hs hst
    · interval_cases t <;> interval_cases s <;> simp_all [init1,init2,init3]
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (aux hi hlt h).elim
  · exact he
  · exact (aux hj hgt h.symm).elim

theorem specA {n} (hn : 4 ≤ n) (h : branch n) : ¬Nat.Coprime (a n) (a (n - 1)) := by
  simpa [h] using (spec hn).2.2

theorem specB {n} (hn : 4 ≤ n) (h : ¬branch n) : Nat.Coprime (a n) (a (n - 2)) := by
  simpa [h] using (spec hn).2.2

theorem minA {n m} (hn : 4 ≤ n) (h : branch n) (hm : 0 < m) (hu : fresh n m)
    (hc : ¬Nat.Coprime m (a (n - 1))) : a n ≤ m := by
  rw [inf_eq hn]
  exact Nat.sInf_le (show eligible n m from ⟨hm,hu,by simpa [h] using hc⟩)

theorem minB {n m} (hn : 4 ≤ n) (h : ¬branch n) (hm : 0 < m) (hu : fresh n m)
    (hc : Nat.Coprime m (a (n - 2))) : a n ≤ m := by
  rw [inf_eq hn]
  exact Nat.sInf_le (show eligible n m from ⟨hm,hu,by simpa [h] using hc⟩)

theorem afterA {n} (hn : 4 ≤ n) (h : branch n) : ¬branch (n + 1) ∧ ¬branch (n + 2) := by
  have hc := specA hn h
  constructor
  · intro hb
    exact hc (by simpa [show n + 1 - 2=n - 1 by omega] using hb.2.1.symm)
  · intro hb
    exact hc (by simpa [show n + 2 - 3=n - 1 by omega] using hb.1.symm)

theorem escape (m : ℕ) : ∃ N, ∀ n ≥ N, m < a n := by
  induction m with
  | zero =>
    exact ⟨1,fun n hn => apos (by omega)⟩
  | succ m ih =>
    obtain ⟨N,hN⟩ := ih
    by_cases h : ∃ i, 0 < i ∧ a i=m + 1
    · obtain ⟨i,hi,he⟩ := h
      refine ⟨max N (i + 1),?_⟩
      intro n hn
      have := hN n (by omega)
      have hne : a n ≠ m + 1 := fun hh => by
        have := ainj (i:=n) (j:=i) (by omega) hi (hh.trans he.symm)
        omega
      omega
    · exact ⟨max N 1, fun n hn => by
        have := hN n (by omega)
        have hne : a n ≠ m + 1 := fun hh => h ⟨n,by omega,hh⟩
        omega⟩

theorem omitted_tail {m : ℕ} (hm : 0 < m) (ho : ∀ i, 0 < i → a i ≠ m) :
    ∃ N, 4 ≤ N ∧ ∀ i ≥ N, ¬branch i ∧ ¬Nat.Coprime m (a i) := by
  obtain ⟨N,hN⟩ := escape m
  let T := max N 4
  have hb {i} (hi : T ≤ i) : ¬branch i := by
    have hi4 : 4 ≤ i := by dsimp [T] at hi; omega
    have hiN : N ≤ i := by dsimp [T] at hi; omega
    intro ha
    by_cases hc : Nat.Coprime m (a (i - 1))
    · have h := minB (n:=i + 1) (by omega) (afterA hi4 ha).1 hm
        (fun j hj _ => ho j hj) (by simpa [show i + 1 - 2=i - 1 by omega] using hc)
      exact (hN (i + 1) (by omega)).not_ge h
    · exact (hN i hiN).not_ge (minA hi4 ha hm (fun j hj _ => ho j hj) hc)
  refine ⟨T,le_max_right _ _,?_⟩
  intro i hi
  refine ⟨hb hi,?_⟩
  intro hc
  have hiT : T ≤ i + 2 := by omega
  have hi4 : 4 ≤ i + 2 := by dsimp [T] at hi; omega
  have hiN : N ≤ i + 2 := by dsimp [T] at hi; omega
  exact (hN (i + 2) hiN).not_ge (minB hi4 (hb hiT) hm (fun j hj _ => ho j hj) (by simpa using hc))

theorem prime_hit {p} (hp : Nat.Prime p) : ∃ i, 0 < i ∧ a i=p := by
  by_contra! ho
  obtain ⟨N,h4,hN⟩ := omitted_tail hp.pos ho
  have hd (i) (hi : N ≤ i) : p ∣ a i := by
    by_contra h
    exact (hN i hi).2 (hp.coprime_iff_not_dvd.mpr h)
  have hc := specB (n:=N + 2) (by omega) (hN (N + 2) (by omega)).1
  have hg : p ∣ Nat.gcd (a (N + 2)) (a N) := Nat.dvd_gcd (hd _ (by omega)) (hd _ le_rfl)
  change Nat.gcd (a (N + 2)) (a N) = 1 at hc
  rw [hc] at hg
  exact hp.not_dvd_one hg

theorem all_hit {m} (hm : 0 < m) : ∃ i, 0 < i ∧ a i=m := by
  by_contra! ho
  obtain ⟨N,h4,hN⟩ := omitted_tail hm ho
  let b := (terms N).foldr max 0
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (max m b + 1)
  obtain ⟨i,hi,he⟩ := prime_hit pp
  have hl : N ≤ i := by
    by_contra! h
    have hm' : p ∈ terms N := (hist _ _).mpr ⟨i,hi,by omega,he⟩
    have hh : p ≤ b := bound_mem _ hm'
    omega
  apply (hN i hl).2
  rw [he]
  exact (pp.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hm h; omega)).symm

theorem bij : Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m} := by
  refine ⟨fun i hi => apos hi, fun i hi j hj he => ainj hi hj he, ?_⟩
  intro m hm
  obtain ⟨i,hi,he⟩ := all_hit hm
  exact ⟨i,hi,he⟩

structure PrimeRules (f : ℕ → ℕ) (A : ℕ → Prop) : Prop where
  one : f 1 = 1
  two : f 2 = 2
  three : f 3 = 3
  pos {n} : 0 < n → 0 < f n
  inj {i j} : 0 < i → 0 < j → f i = f j → i = j
  afterStep {n} : 4 ≤ n → A n → ¬ A (n+1) ∧ ¬ A (n+2)
  spec {n} : 4 ≤ n → A n → ¬ Nat.Coprime (f n) (f (n-1))
  minLeft {n m} : 4 ≤ n → A n → 0 < m →
    (∀ i, 0 < i → i < n → f i ≠ m) → ¬ Nat.Coprime m (f (n-1)) → f n ≤ m
  minRight {n m} : 4 ≤ n → ¬ A n → 0 < m →
    (∀ i, 0 < i → i < n → f i ≠ m) → Nat.Coprime m (f (n-2)) → f n ≤ m

variable {f : ℕ → ℕ} {A : ℕ → Prop}

private theorem primeFour (h : PrimeRules f A) {k : ℕ} (hk : 4 ≤ k) : 4 ≤ f k := by
  have hp := h.pos (show 0 < k by omega)
  have h1 : f k ≠ 1 := fun e => by
    have := h.inj (show 0 < k by omega) (by decide : 0 < 1) (e.trans h.one.symm)
    omega
  have h2 : f k ≠ 2 := fun e => by
    have := h.inj (show 0 < k by omega) (by decide : 0 < 2) (e.trans h.two.symm)
    omega
  have h3 : f k ≠ 3 := fun e => by
    have := h.inj (show 0 < k by omega) (by decide : 0 < 3) (e.trans h.three.symm)
    omega
  omega

private theorem primeGap (h : PrimeRules f A) {k n : ℕ} (hk : 4 ≤ k)
    (hb : A k) (hn : A n) (hlt : k < n) : k + 2 < n := by
  obtain ⟨h1,h2⟩ := h.afterStep hk hb
  have x : n ≠ k+1 := fun e => h1 (e ▸ hn)
  have y : n ≠ k+2 := fun e => h2 (e ▸ hn)
  omega

private theorem countPrior (h : PrimeRules f A) {p n d : ℕ} (hp : 4 ≤ p)
    (hd : 0 < d) (hnA : A n)
    (prior : ∀ k, 4 ≤ k → k < n → ¬ A k → f k < p)
    (witness : ∀ i : Fin ((p-1)/2), ∃ k, 4 ≤ k ∧ k < n ∧
      A k ∧ f k = d * (p/2+1+i.val)) : False := by
  classical
  choose u u4 ult uA uval using witness
  let half (j : Fin (2*((p-1)/2))) : Fin ((p-1)/2) :=
    ⟨j.val/2, by have := j.isLt; omega⟩
  let idx (j : Fin (2*((p-1)/2))) := u (half j) + 1 + j.val%2
  have idx4 (j) : 4 ≤ idx j := by
    dsimp [idx]
    have := u4 (half j)
    omega
  have idxB (j) : ¬ A (idx j) := by
    obtain ⟨h1,h2⟩ := h.afterStep (u4 (half j)) (uA (half j))
    rcases (show j.val%2=0 ∨ j.val%2=1 by omega) with e|e
    · simpa [idx,e] using h1
    · simpa [idx,e,Nat.add_assoc] using h2
  have idxlt (j) : idx j < n := by
    dsimp [idx]
    have := primeGap h (u4 (half j)) (uA (half j)) hnA (ult (half j))
    omega
  let g (j : Fin (2*((p-1)/2))) : Fin (p-4) :=
    ⟨f (idx j) - 4, by
      have := prior _ (idx4 j) (idxlt j) (idxB j)
      have := primeFour h (idx4 j)
      omega⟩
  have injg : Function.Injective g := by
    intro j k he
    have he' := congrArg Fin.val he
    change f (idx j) - 4 = f (idx k) - 4 at he'
    have j4 := idx4 j
    have k4 := idx4 k
    have fj4 := primeFour h j4
    have fk4 := primeFour h k4
    have eqIdx := h.inj (show 0 < idx j by omega) (show 0 < idx k by omega)
      (show f (idx j) = f (idx k) by omega)
    change u (half j) + 1 + j.val%2 = u (half k) + 1 + k.val%2 at eqIdx
    have eu : u (half j) = u (half k) := by
      rcases lt_trichotomy (u (half j)) (u (half k)) with lt|eq|gt
      · have := primeGap h (u4 _) (uA (half j)) (uA (half k)) lt
        omega
      · exact eq
      · have := primeGap h (u4 _) (uA (half k)) (uA (half j)) gt
        omega
    have em := (uval (half j)).symm.trans ((congrArg f eu).trans (uval (half k)))
    have et := Nat.eq_of_mul_eq_mul_left hd em
    change p/2+1+j.val/2 = p/2+1+k.val/2 at et
    apply Fin.ext
    omega
  have bad : 2*((p-1)/2) ≤ p-4 := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective g injg
  omega

private theorem primeFirst (h : PrimeRules f A) {p n : ℕ}
    (hp : p.Prime) (hn : 0 < n) (divn : p ∣ f n)
    (old : ∀ k, 0 < k → k < n → ¬ p ∣ f k) : f n = p := by
  classical
  have pp := hp.two_le
  have px := Nat.le_of_dvd (h.pos hn) divn
  by_contra ne
  have xp : p < f n := by omega
  have n4 : 4 ≤ n := by
    by_contra! e
    interval_cases n <;> simp_all [h.one,h.two,h.three] <;>
      interval_cases p <;> norm_num at *
  have p4 : 4 ≤ p := by
    have n2 := old 2 (by decide) (by omega)
    have n3 := old 3 (by decide) (by omega)
    rw [h.two] at n2
    rw [h.three] at n3
    by_contra! e
    interval_cases p <;> simp_all
  have unused {k : ℕ} (hk : k ≤ n) : ∀ i, 0 < i → i < k → f i ≠ p := by
    intro i hi hik eq
    exact old i hi (by omega) (eq ▸ dvd_refl p)
  have Bbound {k : ℕ} (hk : 4 ≤ k) (hkn : k ≤ n) (hb : ¬ A k) : f k ≤ p :=
    h.minRight hk hb hp.pos (unused hkn)
      (hp.coprime_iff_not_dvd.mpr (old _ (by omega) (by omega)))
  have hnA : A n := by
    by_contra hb
    have := Bbound n4 le_rfl hb
    omega
  have prior (k) (hk : 4 ≤ k) (hkn : k < n) (hb : ¬ A k) : f k < p := by
    have := Bbound hk hkn.le hb
    have neq := unused (le_refl n) k (by omega) hkn
    omega
  have nc := h.spec n4 hnA
  obtain ⟨d,hd,hdg⟩ := Nat.exists_prime_and_dvd nc
  have dx := dvd_trans hdg (Nat.gcd_dvd_left _ _)
  have dk := dvd_trans hdg (Nat.gcd_dvd_right _ _)
  have pd : ¬ p ∣ d := fun dd => old (n-1) (by omega) (by omega) (dvd_trans dd dk)
  obtain ⟨z,hz⟩ := dx
  have pz : p ∣ z := (hp.dvd_mul.mp (hz ▸ divn)).resolve_left pd
  have dp : d*p ≤ f n := Nat.le_of_dvd (h.pos hn) (hz ▸ Nat.mul_dvd_mul_left d pz)
  apply countPrior h p4 hd.pos hnA prior
  intro i
  let t := p/2 + 1 + i.val
  have it := i.isLt
  have tp : t < p := by dsimp [t]; omega
  have pdt : p < d*t := by
    calc p < 2*t := by dsimp [t]; omega
         _ ≤ d*t := Nat.mul_le_mul_right t hd.two_le
  have dtx : d*t < f n := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left tp hd.pos) dp
  have dnc : ¬ Nat.Coprime (d*t) (f (n-1)) := by
    intro hc
    have dd := Nat.dvd_gcd (dvd_mul_right d t) dk
    change Nat.gcd (d*t) (f (n-1)) = 1 at hc
    rw [hc] at dd
    have := Nat.eq_one_of_dvd_one dd
    exact hd.ne_one this
  have occurs : ∃ k, 0 < k ∧ k < n ∧ f k = d*t := by
    by_contra! e
    have := h.minLeft n4 hnA (by omega : 0 < d*t) e dnc
    omega
  obtain ⟨k,kp,kn,kv⟩ := occurs
  have k4 : 4 ≤ k := by
    by_contra! e
    interval_cases k <;> simp_all [h.one,h.two,h.three] <;> omega
  have kA : A k := by
    by_contra e
    have := prior k k4 kn e
    omega
  exact ⟨k,k4,kn,kA,kv⟩

private theorem primeThrough (h : PrimeRules f A) {p n : ℕ}
    (hp : p.Prime) (hn : 0 < n) (divn : p ∣ f n) :
    ∃ k, 0 < k ∧ k ≤ n ∧ f k = p := by
  classical
  have ex : ∃ k, 0 < k ∧ p ∣ f k := ⟨n, hn, divn⟩
  obtain ⟨hp0,hd⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,hp0,Nat.find_min' ex ⟨hn,divn⟩,primeFirst h hp hp0 hd ?_⟩
  exact fun k hk hlt dv => Nat.find_min ex hlt ⟨hk,dv⟩

theorem primeOrderOfRules (h : PrimeRules f A) :
    ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → (f r).Prime → (f s).Prime → f r < f s → r < s := by
  intro r s hr hs hp hq hpq
  by_contra! sr
  have slt : s < r := by
    rcases lt_or_eq_of_le sr with lt|eq
    · exact lt
    · subst s
      omega
  have s4 : 4 ≤ s := by
    have p2 := hp.two_le
    by_contra! e
    interval_cases s <;> simp_all [h.one,h.two,h.three] <;> try omega
    have pe : f r = 2 := by omega
    have := h.inj hr (by decide : 0 < 2) (pe.trans h.two.symm)
    omega
  have nodiv {k m : ℕ} (hm : (f m).Prime) (hmpos : 0 < m)
      (hk : 0 < k) (hkm : k < m) : ¬ f m ∣ f k := by
    intro dv
    obtain ⟨i,hi,him,eq⟩ := primeThrough h hm hk dv
    have := h.inj hi hmpos eq
    omega
  have hb : ¬ A s := fun hh => h.spec s4 hh
    (hq.coprime_iff_not_dvd.mpr (nodiv hq hs (by omega) (by omega)))
  have small := h.minRight s4 hb hp.pos
    (fun i hi his eq => by have := h.inj hi hr eq; omega)
    (hp.coprime_iff_not_dvd.mpr (nodiv hp hr (by omega) (by omega)))
  omega

end A364364

open A364364 in
theorem OMA.solution : type_of% @OMA.S_oeis_a364364.main := by
  exact ⟨bij, primeOrderOfRules (A := branch)
    ⟨init1, init2, init3, apos, ainj, afterA, specA, minA, minB⟩⟩
