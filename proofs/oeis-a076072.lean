import OMAStatements.S_oeis_a076072

-- Problem: A076072: Largest multiple of n that can be formed by using the digits of the next n numbers, or 0 if no such number exists.
-- Upstream: formal-conjectures statements/oeis-a076072.lean:0 (declaration OMA.S_oeis_a076072.main)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A76072
open Finset

noncomputable section

private def residuesPairs (q : ℕ) [NeZero q] : List (ℕ × ℕ) → Finset (ZMod q)
  | [] => {0}
  | p :: ps =>
    let s := residuesPairs q ps
    s ∪ s.image (fun x => x + ((p.2 - p.1 : ℕ) : ZMod q) * 100 ^ ps.length)

private lemma zero_mem_pairs (q : ℕ) [NeZero q] (ps : List (ℕ × ℕ)) :
    0 ∈ residuesPairs q ps := by
  induction ps with
  | nil => simp [residuesPairs]
  | cons p ps ih => exact mem_union_left _ ih

private lemma add_closed (q : ℕ) [NeZero q] (s : Finset (ZMod q)) (u : ZMod q)
    (hu : IsUnit u) (h0 : 0 ∈ s) (h : ∀ x ∈ s, x + u ∈ s) : s = univ := by
  obtain ⟨v, rfl⟩ := hu
  have all (j : ℕ) : (j : ZMod q) * (v : ZMod q) ∈ s := by
    induction j with
    | zero => simpa using h0
    | succ j ih => simpa [Nat.cast_succ, add_mul] using h _ ih
  apply Finset.eq_univ_of_forall
  intro x
  simpa [mul_assoc] using all (x * (↑(v⁻¹) : ZMod q)).val

private lemma coveragePairs (q : ℕ) [NeZero q] (hc : Nat.Coprime 10 q) (ps : List (ℕ × ℕ))
    (hcop : ∀ p ∈ ps, Nat.Coprime (p.2 - p.1) q) :
    min q (ps.length + 1) ≤ (residuesPairs q ps).card := by
  have h10 : IsUnit (10 : ZMod q) := (ZMod.isUnit_iff_coprime 10 q).mpr hc
  have h100 : IsUnit (100 : ZMod q) := by
    simpa only [show (100 : ZMod q) = 10 * 10 by norm_num] using h10.mul h10
  induction ps with
  | nil => simp [residuesPairs]
  | cons p ps ih =>
    have hih := ih (fun x hx => hcop x (List.mem_cons_of_mem p hx))
    have hp : IsUnit ((p.2 - p.1 : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime _ q).mpr (hcop p List.mem_cons_self)
    have hu : IsUnit (((p.2 - p.1 : ℕ) : ZMod q) * 100 ^ ps.length) := hp.mul (h100.pow ps.length)
    let s := residuesPairs q ps
    by_cases h : s = univ
    · apply le_trans (min_le_left _ _)
      change q ≤ (s ∪ _).card
      have eq : s.card = q := by rw [h, Finset.card_univ, ZMod.card]
      exact eq.ge.trans (Finset.card_le_card Finset.subset_union_left)
    have bad : ¬ ∀ x ∈ s, x + ((p.2 - p.1 : ℕ) : ZMod q) * 100 ^ ps.length ∈ s :=
      fun e => h (add_closed q s _ hu (zero_mem_pairs q ps) e)
    push Not at bad
    obtain ⟨x, hx, hout⟩ := bad
    have lt : s.card < (residuesPairs q (p :: ps)).card := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_of_subset Finset.subset_union_left |>.mpr
      exact ⟨x + ((p.2 - p.1 : ℕ) : ZMod q) * 100 ^ ps.length,
        mem_union_right _ (mem_image.mpr ⟨x, hx, rfl⟩), hout⟩
    change min q (ps.length + 1) ≤ s.card at hih
    simp only [List.length_cons]
    omega

def wordPairs : List (ℕ × ℕ) → (ℕ → Bool) → List ℕ
  | [], _ => []
  | p :: ps, b => wordPairs ps b ++ (if b ps.length then [p.1, p.2] else [p.2, p.1])

def shiftPairs : List (ℕ × ℕ) → (ℕ → Bool) → ℕ
  | [], _ => 0
  | p :: ps, b => shiftPairs ps b + (if b ps.length then (p.2 - p.1) * 100 ^ ps.length else 0)

private lemma wordPairs_length (ps : List (ℕ × ℕ)) (b : ℕ → Bool) :
    (wordPairs ps b).length = 2 * ps.length := by
  induction ps with
  | nil => simp [wordPairs]
  | cons p ps ih => simp [wordPairs, ih]; split <;> simp <;> omega

private lemma shiftPairs_agree {ps : List (ℕ × ℕ)} {b c : ℕ → Bool}
    (h : ∀ j < ps.length, b j = c j) : shiftPairs ps b = shiftPairs ps c := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [shiftPairs, shiftPairs, ih (fun j hj => h j (by simp; omega)), h ps.length (by simp)]

private lemma wordPairs_bag (ps : List (ℕ × ℕ)) (b c : ℕ → Bool) :
    (wordPairs ps b : Multiset ℕ) = (wordPairs ps c : Multiset ℕ) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [wordPairs, ← Multiset.coe_add]; rw [ih]
    cases b ps.length <;> cases c ps.length <;> simp <;>
      exact List.Perm.append_left _ (List.Perm.swap _ _ _)

def val (l : List ℕ) : ℕ := Nat.ofDigits 10 l

private lemma val_wordPairs_eq (ps : List (ℕ × ℕ)) (hle : ∀ p ∈ ps, p.1 ≤ p.2) (b : ℕ → Bool) :
    val (wordPairs ps b) = val (wordPairs ps (fun _ => false)) + 9 * shiftPairs ps b := by
  induction ps with
  | nil => simp [wordPairs, shiftPairs, val]
  | cons p ps ih =>
    have hp : p.1 ≤ p.2 := hle p List.mem_cons_self
    have hih := ih (fun x hx => hle x (List.mem_cons_of_mem p hx))
    simp only [wordPairs, shiftPairs, val, Nat.ofDigits_append, wordPairs_length,
      Bool.false_eq_true, if_false]
    unfold val at hih
    rw [hih]
    have pw : 10 ^ (2 * ps.length) = 100 ^ ps.length := by rw [pow_mul]; norm_num
    rw [pw]
    cases b ps.length
    · simp [Nat.ofDigits_cons]; ring
    · simp only [ite_true, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero]
      have hsub : p.1 + 10 * p.2 = p.2 + 10 * p.1 + 9 * (p.2 - p.1) := by omega
      rw [hsub]
      ring

private lemma realize_shiftPairs (q : ℕ) [NeZero q] (ps : List (ℕ × ℕ)) (v : ZMod q)
    (hv : v ∈ residuesPairs q ps) :
    ∃ b : ℕ → Bool, (shiftPairs ps b : ZMod q) = v := by
  induction ps generalizing v with
  | nil =>
    simp [residuesPairs] at hv; subst v; exact ⟨fun _ => false, by simp [shiftPairs]⟩
  | cons p ps ih =>
    have finish (x : ZMod q) (hx : x ∈ residuesPairs q ps) (on : Bool) :
        ∃ b : ℕ → Bool, (shiftPairs (p :: ps) b : ZMod q) =
          if on then x + ((p.2 - p.1 : ℕ) : ZMod q) * 100 ^ ps.length else x := by
      obtain ⟨b, hb⟩ := ih x hx
      let c (j : ℕ) := if j = ps.length then on else b j
      have sub : shiftPairs ps c = shiftPairs ps b :=
        shiftPairs_agree fun j hj => by simp [c, ne_of_lt hj]
      refine ⟨c, ?_⟩
      have ce : c ps.length = on := by simp [c]
      simp only [shiftPairs, ce, sub]
      cases on <;> simp [hb]
    rcases mem_union.mp hv with h | h
    · exact finish v h false
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      exact finish x hx true

theorem arrange_mod_pairs (q : ℕ) [NeZero q] (cop : Nat.Coprime 10 q) (ps : List (ℕ × ℕ))
    (high : List ℕ)
    (hle : ∀ p ∈ ps, p.1 ≤ p.2)
    (hcop : ∀ p ∈ ps, Nat.Coprime (p.2 - p.1) (q / Nat.gcd 9 q))
    (hpairs : q / Nat.gcd 9 q - 1 ≤ ps.length)
    (hbase : Nat.gcd 9 q ∣ val (wordPairs ps (fun _ => false) ++ high)) :
    ∃ b : ℕ → Bool, q ∣ val (wordPairs ps b ++ high) := by
  set e := Nat.gcd 9 q
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left q (by norm_num : 0 < 9)
  have heq : e ∣ q := Nat.gcd_dvd_right 9 q
  have he9 : e ∣ 9 := Nat.gcd_dvd_left 9 q
  set q' := q / e
  set r := 9 / e
  have hq_eq : e * q' = q := Nat.mul_div_cancel' heq
  have h9_eq : e * r = 9 := Nat.mul_div_cancel' he9
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) heq) he_pos
  have : NeZero q' := ⟨hq'_pos.ne'⟩
  have hcop' : Nat.Coprime 10 q' := cop.coprime_dvd_right (by rw [← hq_eq]; exact dvd_mul_left q' e)
  have hcop_rq' : Nat.Coprime r q' := Nat.coprime_div_gcd_div_gcd he_pos
  have hr_unit : IsUnit (r : ZMod q') := (ZMod.isUnit_iff_coprime r q').mpr hcop_rq'
  obtain ⟨U, hU⟩ := hbase
  obtain ⟨u, hu⟩ := hr_unit
  let v : ZMod q' := -((U : ZMod q') * (↑(u⁻¹) : ZMod q'))
  have bound := coveragePairs q' hcop' ps hcop
  rw [min_eq_left (by omega)] at bound
  have all : residuesPairs q' ps = univ := Finset.eq_univ_of_card _ (by
    apply Nat.le_antisymm (Finset.card_le_univ _)
    simpa [ZMod.card] using bound)
  obtain ⟨b, hb⟩ := realize_shiftPairs q' ps v (by simp [all])
  refine ⟨b, ?_⟩
  have hval : val (wordPairs ps b ++ high) =
      val (wordPairs ps (fun _ => false) ++ high) + 9 * shiftPairs ps b := by
    simp only [val, Nat.ofDigits_append, wordPairs_length]
    have := val_wordPairs_eq ps hle b
    unfold val at this
    omega
  rw [hval, hU, ← h9_eq, mul_assoc, ← mul_add, ← hq_eq]
  apply Nat.mul_dvd_mul_left e
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [hb]
  dsimp [v]
  rw [← hu]
  have hcancel : (u : ZMod q') * (↑(u⁻¹) : ZMod q') = 1 := by
    exact_mod_cast Units.mul_inv u
  linear_combination -(U : ZMod q') * hcancel

end

def prefixCount (x d u : ℕ) : ℕ := x / (10 * u) * u + min u (x % (10 * u) - d * u)

theorem prefix_step (x d u : ℕ) (hd : d < 10) (hu : u = 1 ∨ u = 10 ∨ u = 100) :
    prefixCount (x + 1) d u = prefixCount x d u + if x / u % 10 = d then 1 else 0 := by
  rcases hu with rfl | rfl | rfl <;> unfold prefixCount <;>
    split <;> (try simp only [Nat.mul_one, Nat.div_one] at *) <;> omega

theorem prefix_floor (x n d u : ℕ) (hu : u = 1 ∨ u = 10 ∨ u = 100) :
    u * (n / (10 * u)) ≤ prefixCount (x + n) d u - prefixCount x d u := by
  rcases hu with rfl | rfl | rfl <;> unfold prefixCount <;>
    (try simp only [Nat.mul_one, Nat.one_mul]) <;> omega

theorem prefix_mono (a n d u : ℕ) (hd : d < 10) (hu : u = 1 ∨ u = 10 ∨ u = 100) :
    prefixCount a d u ≤ prefixCount (a + n) d u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, prefix_step _ _ _ hd hu]; omega

theorem prefix_le_of_le {a b d u : ℕ} (h : a ≤ b) (hd : d < 10) (hu : u = 1 ∨ u = 10 ∨ u = 100) :
    prefixCount a d u ≤ prefixCount b d u := by
  have := prefix_mono a (b - a) d u hd hu
  rwa [Nat.add_sub_of_le h] at this

def exactCount3 (a n d : ℕ) : ℕ :=
  (prefixCount (a + n) d 1 - prefixCount a d 1) +
  (prefixCount (max (a + n) 10) d 10 - prefixCount (max a 10) d 10) +
  (prefixCount (max (a + n) 100) d 100 - prefixCount (max a 100) d 100)

def block (a n : ℕ) : List ℕ := (List.range n).flatMap fun i => Nat.digits 10 (a + i)

theorem exactCount3_valid (a n d : ℕ) (ha : 1 ≤ a) (hd : d < 10) :
    exactCount3 a n d ≤ (block a n).count d := by
  unfold block
  induction n with
  | zero => simp [exactCount3]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.count_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have h1 := prefix_le_of_le (show a ≤ a + n by omega) hd (Or.inl rfl)
    have h10 := prefix_le_of_le (show max a 10 ≤ max (a + n) 10 by omega) hd (Or.inr (Or.inl rfl))
    have h100 := prefix_le_of_le (show max a 100 ≤ max (a + n) 100 by omega) hd (Or.inr (Or.inr rfl))
    have step1 : prefixCount (a + n + 1) d 1 =
        prefixCount (a + n) d 1 + if (a + n) % 10 = d then 1 else 0 := by
      simpa using prefix_step (a + n) d 1 hd (Or.inl rfl)
    unfold exactCount3 at *
    rw [show a + (n + 1) = a + n + 1 by omega]
    by_cases hlt10 : a + n < 10
    · have dig : Nat.digits 10 (a + n) = (a + n) % 10 :: Nat.digits 10 ((a + n) / 10) :=
        Nat.digits_def' (by norm_num) (by omega)
      rw [dig, List.count_cons]
      have hm10 : max (a + n + 1) 10 = max (a + n) 10 := by omega
      have hm100 : max (a + n + 1) 100 = max (a + n) 100 := by omega
      rw [hm10, hm100, step1]
      simp only [beq_iff_eq]
      omega
    · by_cases hlt100 : a + n < 100
      · have dig : Nat.digits 10 (a + n) =
            (a + n) % 10 :: ((a + n) / 10) % 10 :: Nat.digits 10 ((a + n) / 10 / 10) := by
          nth_rw 1 [Nat.digits_def' (by norm_num) (by omega : 0 < a + n)]
          rw [Nat.digits_def' (by norm_num) (by omega : 0 < (a + n) / 10)]
        rw [dig]
        simp only [List.count_cons, beq_iff_eq]
        have hm10a : max (a + n + 1) 10 = a + n + 1 := by omega
        have hm10b : max (a + n) 10 = a + n := by omega
        have hm100 : max (a + n + 1) 100 = max (a + n) 100 := by omega
        have step10 := prefix_step (a + n) d 10 hd (Or.inr (Or.inl rfl))
        rw [hm10a, hm100, step1, step10]
        rw [hm10b] at ih h10
        omega
      · have dig : Nat.digits 10 (a + n) =
            (a + n) % 10 :: ((a + n) / 10) % 10 :: ((a + n) / 100) % 10 ::
              Nat.digits 10 ((a + n) / 100 / 10) := by
          nth_rw 1 [Nat.digits_def' (by norm_num) (by omega : 0 < a + n)]
          rw [Nat.digits_def' (by norm_num) (by omega : 0 < (a + n) / 10)]
          rw [Nat.div_div_eq_div_mul]
          rw [Nat.digits_def' (by norm_num) (by omega : 0 < (a + n) / 100)]
        rw [dig]
        simp only [List.count_cons, beq_iff_eq]
        have hm10a : max (a + n + 1) 10 = a + n + 1 := by omega
        have hm10b : max (a + n) 10 = a + n := by omega
        have hm100a : max (a + n + 1) 100 = a + n + 1 := by omega
        have hm100b : max (a + n) 100 = a + n := by omega
        have step10 := prefix_step (a + n) d 10 hd (Or.inr (Or.inl rfl))
        have step100 := prefix_step (a + n) d 100 hd (Or.inr (Or.inr rfl))
        rw [hm10a, hm100a, step1, step10, step100]
        rw [hm10b] at ih h10
        rw [hm100b] at ih h100
        omega

private lemma block_sum_mod (a n : ℕ) :
    ((List.range n).map (a + ·)).sum ≡ (block a n).sum [MOD 9] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.sum_range_succ]
    unfold block
    rw [List.range_succ, List.flatMap_append, List.sum_append]
    simpa [block] using ih.add (Nat.modEq_nine_digits_sum (a + n))

private lemma twice_sum (a n : ℕ) :
    2 * ((List.range n).map (a + ·)).sum + n = n * (2 * a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.sum_range_succ]
    nlinarith

theorem gcd_dvd_sum (a n q : ℕ) (hq : q ∣ n) : Nat.gcd 9 q ∣ (block a n).sum := by
  let e := Nat.gcd 9 q
  have en : e ∣ n := (Nat.gcd_dvd_right ..).trans hq
  have e9 : e ∣ 9 := Nat.gcd_dvd_left ..
  let S := ((List.range n).map (a + ·)).sum
  have key : e ∣ 2 * S + n := by
    rw [show 2 * S + n = n * (2 * a + n) from twice_sum a n]
    exact dvd_mul_of_dvd_left en _
  have es : e ∣ 2 * S := (Nat.dvd_add_iff_left en).mpr key
  have eS : e ∣ S :=
    (Nat.Coprime.coprime_dvd_left e9 (by norm_num : Nat.Coprime 9 2)).dvd_of_dvd_mul_left es
  exact Nat.modEq_zero_iff_dvd.mp
    (((block_sum_mod a n).of_dvd e9).symm.trans (Nat.modEq_zero_iff_dvd.mpr eS))

private lemma zeros_val (t : ℕ) : val (List.replicate t 0) = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp [List.replicate_succ, val, Nat.ofDigits_cons,
      show Nat.ofDigits 10 (List.replicate t 0) = 0 from ih]

def Works (n : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ n ∣ m ∧ (Nat.digits 10 m).Perm (block (n + 1) n)

theorem build_pairs (n g q t leader : ℕ) [NeZero q] (ps : List (ℕ × ℕ))
    (fac : n = g * q) (gt : g ∣ 10 ^ t) (cop : Nat.Coprime 10 q)
    (hle : ∀ p ∈ ps, p.1 ≤ p.2)
    (hcop : ∀ p ∈ ps, Nat.Coprime (p.2 - p.1) (q / Nat.gcd 9 q))
    (hpairs : q / Nat.gcd 9 q - 1 ≤ ps.length)
    (positive : leader ≠ 0)
    (counts : ∀ d, (List.replicate t 0 ++ wordPairs ps (fun _ => false) ++ [leader]).count d ≤
      (block (n + 1) n).count d) : Works n := by
  let all : Multiset ℕ := block (n + 1) n
  let need : Multiset ℕ :=
    ((List.replicate t 0 ++ wordPairs ps (fun _ => false) ++ [leader]) : List ℕ)
  have sub : need ≤ all :=
    Multiset.le_iff_count.mpr (by simpa only [all, need, Multiset.coe_count] using counts)
  let spare := (all - need).toList
  have bag : (List.replicate t 0 ++ wordPairs ps (fun _ => false) ++ spare ++ [leader]).Perm
      (block (n + 1) n) := by
    apply Multiset.coe_eq_coe.mp
    change _ = all
    have eq := Multiset.sub_add_cancel sub
    unfold need at eq
    simp only [← Multiset.coe_add] at eq ⊢
    simp only [spare, Multiset.coe_toList]
    unfold need
    simp only [← Multiset.coe_add]
    convert eq using 1; ac_rfl
  let high := spare ++ [leader]
  have e9 := Nat.gcd_dvd_left 9 q
  have hsum := gcd_dvd_sum (n + 1) n q (by rw [fac]; exact dvd_mul_left ..)
  rw [← bag.sum_eq] at hsum
  have zeroSum : (List.replicate t (0 : ℕ)).sum = 0 := by simp
  simp only [List.sum_append, zeroSum, zero_add] at hsum
  have hbase : Nat.gcd 9 q ∣ val (wordPairs ps (fun _ => false) ++ high) := by
    have m9 := Nat.ofDigits_modEq' 10 1 9 (by norm_num) (wordPairs ps (fun _ => false) ++ high)
    rw [Nat.ofDigits_one] at m9
    apply Nat.modEq_zero_iff_dvd.mp ((m9.of_dvd e9).trans ?_)
    apply Nat.modEq_zero_iff_dvd.mpr
    simpa only [high, List.sum_append, Nat.add_assoc] using hsum
  obtain ⟨b, hb⟩ := arrange_mod_pairs q cop ps high hle hcop hpairs hbase
  let w := List.replicate t 0 ++ (wordPairs ps b ++ high)
  have perm : w.Perm (block (n + 1) n) := by
    apply List.Perm.trans _ bag
    simp only [w, high, List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.append_right
    exact Quotient.exact (wordPairs_bag ps b (fun _ => false))
  have digs : Nat.digits 10 (val w) = w := by
    apply Nat.digits_ofDigits _ (by norm_num)
    · intro i hi
      have := perm.mem_iff.mp hi
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp this
      exact Nat.digits_lt_base (by norm_num) hj
    · intro h
      simpa [w, high] using positive
  refine ⟨val w, ?_, ?_, by rw [digs]; exact perm⟩
  · by_contra! hn
    have z : val w = 0 := by omega
    rw [z, Nat.digits_zero] at digs
    simp [w, high] at digs
  · change n ∣ Nat.ofDigits 10 (List.replicate t 0 ++ (wordPairs ps b ++ high))
    rw [Nat.ofDigits_append, show Nat.ofDigits 10 (List.replicate t 0) = 0 from zeros_val t,
      zero_add, List.length_replicate, fac]
    exact Nat.mul_dvd_mul gt hb

theorem build_suffix (n g q leader : ℕ) (suf : List ℕ)
    (fac : n = g * q) (q9 : q ∣ 9) (cop : Nat.Coprime 10 q)
    (gsuf : g ∣ val suf) (gpow : g ∣ 10 ^ suf.length)
    (positive : leader ≠ 0)
    (counts : ∀ d, (suf ++ [leader]).count d ≤ (block (n + 1) n).count d) : Works n := by
  let all : Multiset ℕ := block (n + 1) n
  let need : Multiset ℕ := ((suf ++ [leader]) : List ℕ)
  have sub : need ≤ all :=
    Multiset.le_iff_count.mpr (by simpa only [all, need, Multiset.coe_count] using counts)
  let spare := (all - need).toList
  let w := suf ++ spare ++ [leader]
  have perm : w.Perm (block (n + 1) n) := by
    apply Multiset.coe_eq_coe.mp
    change _ = all
    have eq := Multiset.sub_add_cancel sub
    unfold need at eq
    simp only [w, ← Multiset.coe_add] at eq ⊢
    simp only [spare, Multiset.coe_toList]
    unfold need
    simp only [← Multiset.coe_add]
    convert eq using 1; ac_rfl
  have digs : Nat.digits 10 (val w) = w := by
    apply Nat.digits_ofDigits _ (by norm_num)
    · intro i hi
      have := perm.mem_iff.mp hi
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp this
      exact Nat.digits_lt_base (by norm_num) hj
    · intro h
      simpa [w] using positive
  refine ⟨val w, ?_, ?_, by rw [digs]; exact perm⟩
  · by_contra! hn
    have z : val w = 0 := by omega
    rw [z, Nat.digits_zero] at digs
    simp [w] at digs
  · have hg : g ∣ val w := by
      have hw : w = suf ++ (spare ++ [leader]) := by simp [w, List.append_assoc]
      rw [hw, val, Nat.ofDigits_append]
      exact dvd_add gsuf (dvd_mul_of_dvd_left gpow _)
    have hq : q ∣ val w := by
      have hsum := gcd_dvd_sum (n + 1) n q (by rw [fac]; exact dvd_mul_left ..)
      rw [Nat.gcd_eq_right q9, ← perm.sum_eq] at hsum
      have m9 := Nat.ofDigits_modEq' 10 1 9 (by norm_num) w
      rw [Nat.ofDigits_one] at m9
      exact Nat.modEq_zero_iff_dvd.mp ((m9.of_dvd q9).trans (Nat.modEq_zero_iff_dvd.mpr hsum))
    have hcgq : Nat.Coprime g q := (cop.pow_left suf.length).coprime_dvd_left gpow
    rw [fac]
    exact hcgq.mul_dvd_of_dvd_of_dvd hg hq

def expandTriples : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (cnt, a, b) :: rest => List.replicate cnt (a, b) ++ expandTriples rest

def triplePairsCount : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (cnt, _, _) :: rest => cnt + triplePairsCount rest

def tripleDigitCount (d : ℕ) : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (cnt, a, b) :: rest =>
    (if a = d then cnt else 0) + (if b = d then cnt else 0) + tripleDigitCount d rest

lemma expandTriples_length (ts : List (ℕ × ℕ × ℕ)) :
    (expandTriples ts).length = triplePairsCount ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rcases t with ⟨cnt, a, b⟩
    simp [expandTriples, triplePairsCount, ih]

lemma count_wordPairs_replicate (cnt a b d : ℕ) :
    (wordPairs (List.replicate cnt (a, b)) (fun _ => false)).count d =
      (if a = d then cnt else 0) + (if b = d then cnt else 0) := by
  induction cnt with
  | zero => simp [wordPairs]
  | succ cnt ih =>
    simp only [List.replicate_succ, wordPairs, Bool.false_eq_true, if_false,
      List.count_append, List.count_cons, List.count_nil, beq_iff_eq, ih]
    split_ifs <;> omega

lemma wordPairs_append (ps1 ps2 : List (ℕ × ℕ)) :
    wordPairs (ps1 ++ ps2) (fun _ => false) =
      wordPairs ps2 (fun _ => false) ++ wordPairs ps1 (fun _ => false) := by
  induction ps1 with
  | nil => simp [wordPairs]
  | cons p ps1 ih => simp [wordPairs, ih, List.append_assoc]

lemma count_wordPairs_expand (ts : List (ℕ × ℕ × ℕ)) (d : ℕ) :
    (wordPairs (expandTriples ts) (fun _ => false)).count d = tripleDigitCount d ts := by
  induction ts with
  | nil => simp [expandTriples, wordPairs, tripleDigitCount]
  | cons t ts ih =>
    rcases t with ⟨cnt, a, b⟩
    simp only [expandTriples, wordPairs_append, List.count_append, count_wordPairs_replicate,
      ih, tripleDigitCount]
    omega

lemma mem_expandTriples {ts : List (ℕ × ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ expandTriples ts) :
    ∃ cnt, (cnt, p.1, p.2) ∈ ts := by
  induction ts with
  | nil => simp [expandTriples] at hp
  | cons t ts ih =>
    rcases t with ⟨cnt, a, b⟩
    simp only [expandTriples, List.mem_append, List.mem_replicate] at hp
    rcases hp with ⟨_, rfl⟩ | h
    · exact ⟨cnt, List.mem_cons_self⟩
    · obtain ⟨c, hc⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc⟩

lemma tripleDigitCount_zero_of_ge {ts : List (ℕ × ℕ × ℕ)} {d : ℕ}
    (hts : ∀ t ∈ ts, t.2.1 < t.2.2 ∧ t.2.2 < 10) (hd : ¬ d < 10) :
    tripleDigitCount d ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨cnt, a, b⟩
    have ht := hts (cnt, a, b) List.mem_cons_self
    dsimp only at ht
    have ha : a ≠ d := by omega
    have hb : b ≠ d := by omega
    have hrest := ih (fun x hx => hts x (List.mem_cons_of_mem _ hx))
    simp [tripleDigitCount, ha, hb, hrest]

lemma coprime_ten_of_mod {q : ℕ} (h2 : q % 2 ≠ 0) (h5 : q % 5 ≠ 0) : Nat.Coprime 10 q := by
  have h2' : ¬ 2 ∣ q := fun h => h2 (Nat.mod_eq_zero_of_dvd h)
  have h5' : ¬ 5 ∣ q := fun h => h5 (Nat.mod_eq_zero_of_dvd h)
  exact (Nat.coprime_mul_iff_left.mpr
    ⟨Nat.prime_two.coprime_iff_not_dvd.mpr h2',
     Nat.prime_five.coprime_iff_not_dvd.mpr h5'⟩ : Nat.Coprime (2 * 5) q)

-- Large regime: n >= 1000
theorem split_modulus (n : ℕ) (hn : 0 < n) :
    ∃ g q t : ℕ, n = g * q ∧ g ∣ 10 ^ t ∧ Nat.Coprime 10 q ∧ 2 ^ t ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have peel (p : ℕ) (hp : p = 2 ∨ p = 5) (hd : p ∣ n) :
        ∃ g q t : ℕ, n = g * q ∧ g ∣ 10 ^ t ∧ Nat.Coprime 10 q ∧ 2 ^ t ≤ n := by
      obtain ⟨m, hm⟩ := hd
      have pos : 0 < m := by rcases hp with rfl | rfl <;> omega
      have less : m < n := by rcases hp with rfl | rfl <;> omega
      obtain ⟨g, q, t, eq, dvd, cop, bound⟩ := ih m less pos
      refine ⟨p * g, q, t + 1, by rw [mul_assoc, ← eq, ← hm], ?_, cop, ?_⟩
      · rw [pow_succ, mul_comm]
        exact Nat.mul_dvd_mul dvd (by rcases hp with rfl | rfl <;> norm_num)
      · rw [pow_succ]; rcases hp with rfl | rfl <;> omega
    by_cases h2 : 2 ∣ n
    · exact peel 2 (Or.inl rfl) h2
    by_cases h5 : 5 ∣ n
    · exact peel 5 (Or.inr rfl) h5
    refine ⟨1, n, 0, by simp, by simp, ?_, by omega⟩
    exact (Nat.coprime_mul_iff_left.mpr
      ⟨Nat.prime_two.coprime_iff_not_dvd.mpr h2,
       Nat.prime_five.coprime_iff_not_dvd.mpr h5⟩ : Nat.Coprime (2 * 5) n)

theorem zeros_budget (n t : ℕ) (h : 2 ^ t ≤ n) : t ≤ n / 200 + 10 := by
  have aux (k : ℕ) : 200 * (k + 1) < 2 ^ (k + 10) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k + 1 + 10 = (k + 10) + 1 by omega, pow_succ]
      omega
  by_contra hn
  have smaller : 2 ^ (n / 200 + 10) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := aux (n / 200)
  omega

theorem paired_capacity (n : ℕ) (hn : 1000 ≤ n) :
    n / 5 + 1 + (n / 200 + 10) ≤ n / 10 + 10 * (n / 100) + 100 * (n / 1000) ∧
    n - 1 ≤ 5 * (n / 5 + 1) := by omega

theorem large (n : ℕ) (hn : 1000 ≤ n) : Works n := by
  obtain ⟨g, q, t, fac, gt, cop, bound⟩ := split_modulus n (by omega)
  have hq : q ≠ 0 := by intro h; rw [h, mul_zero] at fac; omega
  have hg : 0 < g := by
    by_contra! h
    have e : g = 0 := by omega
    rw [e, zero_mul] at fac
    omega
  have qle : q ≤ n := by rw [fac]; exact Nat.le_mul_of_pos_left q hg
  have : NeZero q := ⟨hq⟩
  let k := n / 5 + 1
  let ts : List (ℕ × ℕ × ℕ) := [(k, 0, 1), (k, 2, 3), (k, 4, 5), (k, 6, 7), (k, 8, 9)]
  apply build_pairs n g q t 9 (expandTriples ts) fac gt cop
  · intro p hp
    rcases p with ⟨a, b⟩
    obtain ⟨c, hc⟩ := mem_expandTriples hp
    simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨_, h2⟩ <;> rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩ <;> omega
  · intro p hp
    rcases p with ⟨a, b⟩
    obtain ⟨c, hc⟩ := mem_expandTriples hp
    simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨_, h2⟩ <;> rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩ <;>
      simp
  · rw [expandTriples_length]
    have := (paired_capacity n hn).2
    have hdiv : q / Nat.gcd 9 q ≤ q := Nat.div_le_self q _
    simp only [ts, triplePairsCount]
    dsimp only [k] at *
    omega
  · norm_num
  · intro d
    simp only [List.count_append, List.count_replicate, count_wordPairs_expand,
      List.count_singleton, beq_iff_eq]
    by_cases hd : d < 10
    · apply le_trans _ (exactCount3_valid (n + 1) n d (by omega) hd)
      have z := zeros_budget n t bound
      have cap := (paired_capacity n hn).1
      have low : n / 10 + 10 * (n / 100) + 100 * (n / 1000) ≤ exactCount3 (n + 1) n d := by
        have s := prefix_floor (n + 1) n d 1 (Or.inl rfl)
        have h := prefix_floor (n + 1) n d 10 (Or.inr (Or.inl rfl))
        have u := prefix_floor (n + 1) n d 100 (Or.inr (Or.inr rfl))
        have hm1 : max (n + 1 + n) 10 = n + 1 + n := by omega
        have hm2 : max (n + 1) 10 = n + 1 := by omega
        have hm3 : max (n + 1 + n) 100 = n + 1 + n := by omega
        have hm4 : max (n + 1) 100 = n + 1 := by omega
        unfold exactCount3
        rw [hm1, hm2, hm3, hm4]
        omega
      apply le_trans _ low
      interval_cases d <;> simp [ts, tripleDigitCount, k] <;> omega
    · have h0 : 0 ≠ d := by omega
      have h9 : 9 ≠ d := by omega
      have hts0 : tripleDigitCount d ts = 0 := by
        apply tripleDigitCount_zero_of_ge _ hd
        intro x hx
        simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
      simp [h0, h9, hts0]

-- Fast factorizer for n < 1000
def peel10 : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, n => (1, n, 0)
  | fuel + 1, n =>
    if n % 10 = 0 then
      let r := peel10 fuel (n / 10)
      (10 * r.1, r.2.1, r.2.2 + 1)
    else if n % 2 = 0 then
      let r := peel10 fuel (n / 2)
      (2 * r.1, r.2.1, r.2.2 + 1)
    else if n % 5 = 0 then
      let r := peel10 fuel (n / 5)
      (5 * r.1, r.2.1, r.2.2 + 1)
    else (1, n, 0)

lemma peel10_spec (fuel n : ℕ) :
    let r := peel10 fuel n
    n = r.1 * r.2.1 ∧ r.1 ∣ 10 ^ r.2.2 := by
  induction fuel generalizing n with
  | zero => simp [peel10]
  | succ fuel ih =>
    unfold peel10
    split_ifs with h10 h2 h5
    · obtain ⟨heq, hdvd⟩ := ih (n / 10)
      refine ⟨?_, ?_⟩
      · dsimp only; rw [mul_assoc, ← heq]; omega
      · dsimp only; rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul hdvd (dvd_refl 10)
    · obtain ⟨heq, hdvd⟩ := ih (n / 2)
      refine ⟨?_, ?_⟩
      · dsimp only; rw [mul_assoc, ← heq]; omega
      · dsimp only; rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul hdvd (by norm_num)
    · obtain ⟨heq, hdvd⟩ := ih (n / 5)
      refine ⟨?_, ?_⟩
      · dsimp only; rw [mul_assoc, ← heq]; omega
      · dsimp only; rw [pow_succ, mul_comm]; exact Nat.mul_dvd_mul hdvd (by norm_num)
    · simp

def greedyPairsSum (t leader c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : ℕ :=
  let r0 := c0 - t
  let r1 := c1 - if leader = 1 then 1 else 0
  let r2 := c2 - if leader = 2 then 1 else 0
  let r3 := c3 - if leader = 3 then 1 else 0
  let r4 := c4 - if leader = 4 then 1 else 0
  let r5 := c5 - if leader = 5 then 1 else 0
  let r6 := c6 - if leader = 6 then 1 else 0
  let r7 := c7 - if leader = 7 then 1 else 0
  let r8 := c8 - if leader = 8 then 1 else 0
  let r9 := c9 - if leader = 9 then 1 else 0
  let p0 := min r0 r1
  let p1 := min (r1 - p0) r2
  let p2 := min (r2 - p1) r3
  let p3 := min (r3 - p2) r4
  let p4 := min (r4 - p3) r5
  let p5 := min (r5 - p4) r6
  let p6 := min (r6 - p5) r7
  let p7 := min (r7 - p6) r8
  let p8 := min (r8 - p7) r9
  p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8

def checkAdj (n leader : ℕ) : Bool :=
  let r := peel10 10 n
  let q := r.2.1
  let t := r.2.2
  let c0 := exactCount3 (n + 1) n 0
  let c1 := exactCount3 (n + 1) n 1
  let c2 := exactCount3 (n + 1) n 2
  let c3 := exactCount3 (n + 1) n 3
  let c4 := exactCount3 (n + 1) n 4
  let c5 := exactCount3 (n + 1) n 5
  let c6 := exactCount3 (n + 1) n 6
  let c7 := exactCount3 (n + 1) n 7
  let c8 := exactCount3 (n + 1) n 8
  let c9 := exactCount3 (n + 1) n 9
  let tot := greedyPairsSum t leader c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
  decide (0 < n ∧ 1 ≤ leader ∧ leader < 10 ∧ q ≠ 0 ∧ q % 2 ≠ 0 ∧ q % 5 ≠ 0 ∧
    t ≤ c0 ∧ 1 ≤ exactCount3 (n + 1) n leader ∧ q / Nat.gcd 9 q - 1 ≤ tot)

private lemma min_exists (a b : ℕ) : ∃ p, p = min a b ∧ p ≤ a ∧ p ≤ b :=
  ⟨min a b, rfl, Nat.min_le_left a b, Nat.min_le_right a b⟩

private lemma add_le_of_le_sub {p q c b : ℕ} (hb : b ≤ c) (h1 : p ≤ c - b) (h2 : q ≤ (c - b) - p) :
    p + q + b ≤ c := by omega

private lemma add_le_sub_l {a b c : ℕ} (h1 : a ≤ c) (h2 : b ≤ c - a) : a + b ≤ c := by omega

private lemma add_le_sub_r {a b c : ℕ} (h1 : b ≤ c) (h2 : a ≤ c - b) : a + b ≤ c := by omega

private def pick10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) : ℕ → ℕ
  | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
  | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8 | _ => c9

private lemma adj_count_bound
    (t leader c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 p0 p1 p2 p3 p4 p5 p6 p7 p8 d : ℕ)
    (ht : t ≤ c0) (hl1 : 1 ≤ leader) (hd : d < 10)
    (hlc : (leader = 1 → 1 ≤ c1) ∧ (leader = 2 → 1 ≤ c2) ∧ (leader = 3 → 1 ≤ c3) ∧
           (leader = 4 → 1 ≤ c4) ∧ (leader = 5 → 1 ≤ c5) ∧ (leader = 6 → 1 ≤ c6) ∧
           (leader = 7 → 1 ≤ c7) ∧ (leader = 8 → 1 ≤ c8) ∧ (leader = 9 → 1 ≤ c9))
    (hp0a : p0 ≤ c0 - t)
    (hp0b : p0 ≤ c1 - if leader = 1 then 1 else 0)
    (hp1a : p1 ≤ (c1 - if leader = 1 then 1 else 0) - p0)
    (hp1b : p1 ≤ c2 - if leader = 2 then 1 else 0)
    (hp2a : p2 ≤ (c2 - if leader = 2 then 1 else 0) - p1)
    (hp2b : p2 ≤ c3 - if leader = 3 then 1 else 0)
    (hp3a : p3 ≤ (c3 - if leader = 3 then 1 else 0) - p2)
    (hp3b : p3 ≤ c4 - if leader = 4 then 1 else 0)
    (hp4a : p4 ≤ (c4 - if leader = 4 then 1 else 0) - p3)
    (hp4b : p4 ≤ c5 - if leader = 5 then 1 else 0)
    (hp5a : p5 ≤ (c5 - if leader = 5 then 1 else 0) - p4)
    (hp5b : p5 ≤ c6 - if leader = 6 then 1 else 0)
    (hp6a : p6 ≤ (c6 - if leader = 6 then 1 else 0) - p5)
    (hp6b : p6 ≤ c7 - if leader = 7 then 1 else 0)
    (hp7a : p7 ≤ (c7 - if leader = 7 then 1 else 0) - p6)
    (hp7b : p7 ≤ c8 - if leader = 8 then 1 else 0)
    (hp8a : p8 ≤ (c8 - if leader = 8 then 1 else 0) - p7)
    (hp8b : p8 ≤ c9 - if leader = 9 then 1 else 0) :
    (if 0 = d then t else 0) +
      tripleDigitCount d [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
        (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
      (if leader = d then 1 else 0) ≤
    pick10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 d := by
  have hb (k ck : ℕ) (hk : leader = k → 1 ≤ ck) : (if leader = k then 1 else 0) ≤ ck := by
    by_cases h : leader = k <;> simp [h]
    exact hk h
  interval_cases d
  · have h0 : leader ≠ 0 := by omega
    have lhs : (if 0 = 0 then t else 0) +
        tripleDigitCount 0 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 0 then 1 else 0) = t + p0 := by
      simp [tripleDigitCount, h0]
    rw [lhs]; exact add_le_sub_l ht hp0a
  · have lhs : (if 0 = 1 then t else 0) +
        tripleDigitCount 1 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 1 then 1 else 0) = p0 + p1 + (if leader = 1 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_of_le_sub (hb 1 c1 hlc.1) hp0b hp1a
  · have lhs : (if 0 = 2 then t else 0) +
        tripleDigitCount 2 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 2 then 1 else 0) = p1 + p2 + (if leader = 2 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_of_le_sub (hb 2 c2 hlc.2.1) hp1b hp2a
  · have lhs : (if 0 = 3 then t else 0) +
        tripleDigitCount 3 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 3 then 1 else 0) = p2 + p3 + (if leader = 3 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_of_le_sub (hb 3 c3 hlc.2.2.1) hp2b hp3a
  · have lhs : (if 0 = 4 then t else 0) +
        tripleDigitCount 4 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 4 then 1 else 0) = p3 + p4 + (if leader = 4 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_of_le_sub (hb 4 c4 hlc.2.2.2.1) hp3b hp4a
  · have lhs : (if 0 = 5 then t else 0) +
        tripleDigitCount 5 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 5 then 1 else 0) = p4 + p5 + (if leader = 5 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_of_le_sub (hb 5 c5 hlc.2.2.2.2.1) hp4b hp5a
  · have lhs : (if 0 = 6 then t else 0) +
        tripleDigitCount 6 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 6 then 1 else 0) = p5 + p6 + (if leader = 6 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_of_le_sub (hb 6 c6 hlc.2.2.2.2.2.1) hp5b hp6a
  · have lhs : (if 0 = 7 then t else 0) +
        tripleDigitCount 7 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 7 then 1 else 0) = p6 + p7 + (if leader = 7 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_of_le_sub (hb 7 c7 hlc.2.2.2.2.2.2.1) hp6b hp7a
  · have lhs : (if 0 = 8 then t else 0) +
        tripleDigitCount 8 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 8 then 1 else 0) = p7 + p8 + (if leader = 8 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_of_le_sub (hb 8 c8 hlc.2.2.2.2.2.2.2.1) hp7b hp8a
  · have lhs : (if 0 = 9 then t else 0) +
        tripleDigitCount 9 [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
          (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)] +
        (if leader = 9 then 1 else 0) = p8 + (if leader = 9 then 1 else 0) := by
      simp [tripleDigitCount]
    rw [lhs]; exact add_le_sub_r (hb 9 c9 hlc.2.2.2.2.2.2.2.2) hp8b

theorem works_of_checkAdj {n leader : ℕ} (h : checkAdj n leader = true) : Works n := by
  unfold checkAdj at h
  have hspec := peel10_spec 10 n
  generalize hr : peel10 10 n = r at h hspec
  rcases r with ⟨g, q, t⟩
  dsimp only at h hspec
  obtain ⟨hn, hl1, hl10, hq0, h2, h5, ht0, hlead, htot⟩ := of_decide_eq_true h
  have : NeZero q := ⟨hq0⟩
  set c0 := exactCount3 (n + 1) n 0
  set c1 := exactCount3 (n + 1) n 1
  set c2 := exactCount3 (n + 1) n 2
  set c3 := exactCount3 (n + 1) n 3
  set c4 := exactCount3 (n + 1) n 4
  set c5 := exactCount3 (n + 1) n 5
  set c6 := exactCount3 (n + 1) n 6
  set c7 := exactCount3 (n + 1) n 7
  set c8 := exactCount3 (n + 1) n 8
  set c9 := exactCount3 (n + 1) n 9
  obtain ⟨p0, hp0, hp0a, hp0b⟩ := min_exists (c0 - t) (c1 - if leader = 1 then 1 else 0)
  obtain ⟨p1, hp1, hp1a, hp1b⟩ := min_exists ((c1 - if leader = 1 then 1 else 0) - p0) (c2 - if leader = 2 then 1 else 0)
  obtain ⟨p2, hp2, hp2a, hp2b⟩ := min_exists ((c2 - if leader = 2 then 1 else 0) - p1) (c3 - if leader = 3 then 1 else 0)
  obtain ⟨p3, hp3, hp3a, hp3b⟩ := min_exists ((c3 - if leader = 3 then 1 else 0) - p2) (c4 - if leader = 4 then 1 else 0)
  obtain ⟨p4, hp4, hp4a, hp4b⟩ := min_exists ((c4 - if leader = 4 then 1 else 0) - p3) (c5 - if leader = 5 then 1 else 0)
  obtain ⟨p5, hp5, hp5a, hp5b⟩ := min_exists ((c5 - if leader = 5 then 1 else 0) - p4) (c6 - if leader = 6 then 1 else 0)
  obtain ⟨p6, hp6, hp6a, hp6b⟩ := min_exists ((c6 - if leader = 6 then 1 else 0) - p5) (c7 - if leader = 7 then 1 else 0)
  obtain ⟨p7, hp7, hp7a, hp7b⟩ := min_exists ((c7 - if leader = 7 then 1 else 0) - p6) (c8 - if leader = 8 then 1 else 0)
  obtain ⟨p8, hp8, hp8a, hp8b⟩ := min_exists ((c8 - if leader = 8 then 1 else 0) - p7) (c9 - if leader = 9 then 1 else 0)
  let ts : List (ℕ × ℕ × ℕ) :=
    [(p0, 0, 1), (p1, 1, 2), (p2, 2, 3), (p3, 3, 4), (p4, 4, 5),
     (p5, 5, 6), (p6, 6, 7), (p7, 7, 8), (p8, 8, 9)]
  apply build_pairs n g q t leader (expandTriples ts) hspec.1 hspec.2 (coprime_ten_of_mod h2 h5)
  · intro p hp
    rcases p with ⟨a, b⟩
    obtain ⟨c, hc⟩ := mem_expandTriples hp
    simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨_, h2⟩ <;> rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩ <;> omega
  · intro p hp
    rcases p with ⟨a, b⟩
    obtain ⟨c, hc⟩ := mem_expandTriples hp
    simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h <;>
      rcases Prod.mk.inj h with ⟨_, h2⟩ <;> rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩ <;> simp
  · rw [expandTriples_length]
    simp only [ts, triplePairsCount]
    have hsum : greedyPairsSum t leader c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 =
        p0 + p1 + p2 + p3 + p4 + p5 + p6 + p7 + p8 := by
      unfold greedyPairsSum
      dsimp only
      rw [← hp0, ← hp1, ← hp2, ← hp3, ← hp4, ← hp5, ← hp6, ← hp7, ← hp8]
    rw [hsum] at htot
    omega
  · omega
  · intro d
    simp only [List.count_append, List.count_replicate, count_wordPairs_expand,
      List.count_singleton, beq_iff_eq]
    by_cases hd : d < 10
    · apply le_trans _ (exactCount3_valid (n + 1) n d (by omega) hd)
      have hbd := adj_count_bound t leader c0 c1 c2 c3 c4 c5 c6 c7 c8 c9
        p0 p1 p2 p3 p4 p5 p6 p7 p8 d ht0 hl1 hd
        ⟨fun h => by subst h; exact hlead, fun h => by subst h; exact hlead,
         fun h => by subst h; exact hlead, fun h => by subst h; exact hlead,
         fun h => by subst h; exact hlead, fun h => by subst h; exact hlead,
         fun h => by subst h; exact hlead, fun h => by subst h; exact hlead,
         fun h => by subst h; exact hlead⟩
        hp0a hp0b hp1a hp1b hp2a hp2b hp3a hp3b hp4a hp4b hp5a hp5b hp6a hp6b hp7a hp7b hp8a hp8b
      have hmatch : pick10 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 d = exactCount3 (n + 1) n d := by
        interval_cases d <;> rfl
      rw [hmatch] at hbd
      exact hbd
    · have h0 : 0 ≠ d := by omega
      have hl : leader ≠ d := by omega
      have hts0 : tripleDigitCount d ts = 0 := by
        apply tripleDigitCount_zero_of_ge _ hd
        intro x hx
        simp only [ts, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      simp [h0, hl, hts0]

-- Certificates for the 11 coprime-pair exceptions
def checkTriples (n leader : ℕ) (ts : List (ℕ × ℕ × ℕ)) : Bool :=
  decide (0 < n ∧ 1 ≤ leader ∧ leader < 10 ∧ n % 2 ≠ 0 ∧ n % 5 ≠ 0 ∧
    n / Nat.gcd 9 n - 1 ≤ triplePairsCount ts ∧
    (∀ t ∈ ts, t.2.1 < t.2.2 ∧ t.2.2 < 10 ∧ Nat.gcd (t.2.2 - t.2.1) (n / Nat.gcd 9 n) = 1) ∧
    (∀ d : Fin 10, (if leader = d.val then 1 else 0) + tripleDigitCount d.val ts ≤
      exactCount3 (n + 1) n d.val))

theorem works_of_checkTriples {n leader : ℕ} {ts : List (ℕ × ℕ × ℕ)}
    (h : checkTriples n leader ts = true) : Works n := by
  unfold checkTriples at h
  obtain ⟨hn, hl1, hl10, h2, h5, hlen, hts, hcnt⟩ := of_decide_eq_true h
  have : NeZero n := ⟨hn.ne'⟩
  apply build_pairs n 1 n 0 leader (expandTriples ts) (by simp) (by simp)
    (coprime_ten_of_mod h2 h5)
  · intro p hp
    obtain ⟨c, hc⟩ := mem_expandTriples hp
    exact le_of_lt (hts _ hc).1
  · intro p hp
    obtain ⟨c, hc⟩ := mem_expandTriples hp
    exact (hts _ hc).2.2
  · rw [expandTriples_length]; exact hlen
  · omega
  · intro d
    simp only [List.replicate_zero, List.nil_append, List.count_append, count_wordPairs_expand,
      List.count_singleton, beq_iff_eq]
    by_cases hd : d < 10
    · have hc := hcnt ⟨d, hd⟩
      dsimp only at hc
      have hv := exactCount3_valid (n + 1) n d (by omega) hd
      omega
    · have h0 : tripleDigitCount d ts = 0 :=
        tripleDigitCount_zero_of_ge (fun x hx => ⟨(hts x hx).1, (hts x hx).2.1⟩) hd
      have hlne : leader ≠ d := by omega
      simp [h0, hlne]

-- Certificates for the 7 suffix exceptions
def checkSuffix (n g q leader : ℕ) (suf : List ℕ) : Bool :=
  decide (0 < n ∧ n = g * q ∧ q ∣ 9 ∧ q % 2 ≠ 0 ∧ q % 5 ≠ 0 ∧
    g ∣ val suf ∧ g ∣ 10 ^ suf.length ∧ 1 ≤ leader ∧ leader < 10 ∧
    (∀ x ∈ suf, x < 10) ∧
    (∀ d : Fin 10, suf.count d.val + (if leader = d.val then 1 else 0) ≤
      exactCount3 (n + 1) n d.val))

theorem works_of_checkSuffix {n g q leader : ℕ} {suf : List ℕ}
    (h : checkSuffix n g q leader suf = true) : Works n := by
  unfold checkSuffix at h
  obtain ⟨hn, hfac, hq9, h2, h5, hgs, hgp, hl1, hl10, hsuf, hcnt⟩ := of_decide_eq_true h
  apply build_suffix n g q leader suf hfac hq9 (coprime_ten_of_mod h2 h5) hgs hgp (by omega)
  intro d
  simp only [List.count_append, List.count_singleton, beq_iff_eq]
  by_cases hd : d < 10
  · exact (hcnt ⟨d, hd⟩).trans (exactCount3_valid (n + 1) n d (by omega) hd)
  · have hmem : d ∉ suf := fun hm => hd (hsuf d hm)
    have hlne : leader ≠ d := by omega
    simp [List.count_eq_zero_of_not_mem hmem, hlne]

private theorem trip_11 : Works 11 := works_of_checkTriples (n := 11) (leader := 1)
  (ts := [(5, 1, 2), (1, 1, 7), (1, 1, 8), (1, 1, 9), (1, 3, 4), (1, 5, 6)]) (by decide)
private theorem trip_17 : Works 17 := works_of_checkTriples (n := 17) (leader := 1)
  (ts := [(1, 0, 9), (3, 1, 2), (6, 2, 3), (1, 2, 4), (1, 2, 8), (1, 2, 9), (1, 3, 4), (1, 5, 6), (1, 7, 8)]) (by decide)
private theorem trip_23 : Works 23 := works_of_checkTriples (n := 23) (leader := 1)
  (ts := [(1, 0, 9), (1, 1, 2), (5, 2, 3), (1, 2, 4), (1, 2, 6), (7, 3, 4), (2, 4, 5), (1, 5, 6), (1, 6, 7), (1, 7, 8), (1, 8, 9)]) (by decide)
private theorem trip_29 : Works 29 := works_of_checkTriples (n := 29) (leader := 1)
  (ts := [(2, 0, 9), (2, 1, 2), (1, 2, 3), (7, 3, 4), (4, 3, 5), (1, 3, 8), (6, 4, 5), (2, 5, 6), (1, 6, 7), (2, 7, 8)]) (by decide)
private theorem trip_31 : Works 31 := works_of_checkTriples (n := 31) (leader := 1)
  (ts := [(2, 0, 9), (2, 1, 2), (2, 2, 3), (4, 3, 4), (2, 3, 5), (3, 3, 6), (9, 4, 5), (2, 5, 6), (1, 6, 7), (2, 7, 8), (1, 8, 9)]) (by decide)
private theorem trip_37 : Works 37 := works_of_checkTriples (n := 37) (leader := 1)
  (ts := [(3, 0, 9), (3, 1, 2), (1, 2, 3), (4, 3, 4), (1, 3, 7), (7, 4, 5), (3, 4, 6), (6, 5, 6), (4, 6, 7), (3, 7, 8), (1, 8, 9)]) (by decide)
private theorem trip_43 : Works 43 := works_of_checkTriples (n := 43) (leader := 1)
  (ts := [(3, 0, 9), (3, 1, 2), (1, 2, 3), (3, 3, 4), (5, 4, 5), (3, 4, 8), (8, 5, 6), (1, 5, 7), (1, 5, 8), (7, 6, 7), (6, 7, 8), (1, 8, 9)]) (by decide)
private theorem trip_49 : Works 49 := works_of_checkTriples (n := 49) (leader := 1)
  (ts := [(4, 0, 9), (4, 1, 2), (1, 2, 3), (4, 3, 4), (1, 4, 5), (10, 5, 6), (4, 5, 9), (5, 6, 7), (10, 7, 8), (5, 8, 9)]) (by decide)
private theorem trip_71 : Works 71 := works_of_checkTriples (n := 71) (leader := 1)
  (ts := [(17, 0, 1), (9, 1, 2), (8, 1, 3), (1, 1, 4), (6, 1, 7), (9, 1, 8), (9, 1, 9), (9, 2, 3), (7, 4, 5), (2, 4, 7), (7, 6, 7), (8, 8, 9)]) (by decide)
private theorem trip_89 : Works 89 := works_of_checkTriples (n := 89) (leader := 1)
  (ts := [(19, 0, 1), (11, 1, 2), (11, 1, 3), (11, 1, 4), (11, 1, 5), (11, 1, 6), (10, 1, 7), (2, 1, 8), (11, 1, 9), (8, 2, 3), (8, 4, 5), (8, 6, 7), (7, 8, 9)]) (by decide)
private theorem trip_91 : Works 91 := works_of_checkTriples (n := 91) (leader := 1)
  (ts := [(19, 0, 1), (12, 1, 2), (12, 1, 3), (11, 1, 4), (13, 1, 5), (11, 1, 6), (13, 1, 7), (10, 1, 9), (7, 2, 3), (1, 2, 8), (6, 4, 5), (2, 4, 8), (6, 6, 7), (2, 6, 8), (7, 8, 9)]) (by decide)

private theorem suf_2 : Works 2 := works_of_checkSuffix (n := 2) (g := 2) (q := 1) (leader := 3) (suf := [4]) (by decide)
private theorem suf_4 : Works 4 := works_of_checkSuffix (n := 4) (g := 4) (q := 1) (leader := 7) (suf := [6, 5]) (by decide)
private theorem suf_8 : Works 8 := works_of_checkSuffix (n := 8) (g := 8) (q := 1) (leader := 1) (suf := [6, 1, 0]) (by decide)
private theorem suf_12 : Works 12 := works_of_checkSuffix (n := 12) (g := 4) (q := 3) (leader := 1) (suf := [4, 0]) (by decide)
private theorem suf_16 : Works 16 := works_of_checkSuffix (n := 16) (g := 16) (q := 1) (leader := 1) (suf := [6, 1, 0, 0]) (by decide)
private theorem suf_24 : Works 24 := works_of_checkSuffix (n := 24) (g := 8) (q := 3) (leader := 1) (suf := [8, 0, 0]) (by decide)
private theorem suf_32 : Works 32 := works_of_checkSuffix (n := 32) (g := 32) (q := 1) (leader := 1) (suf := [2, 3, 0, 0, 0]) (by decide)

private theorem wit_7 : Works 7 := by
  let w : List ℕ := [0, 1, 8, 9, 1, 2, 1, 3, 1, 1, 4, 1]
  have hdigs : Nat.digits 10 (val w) = w := by
    apply Nat.digits_ofDigits _ (by norm_num)
    · intro i hi; simp [w] at hi; omega
    · intro _; simp [w]
  have hblk : block 8 7 = [8, 9, 0, 1, 1, 1, 2, 1, 3, 1, 4, 1] := by
    unfold block
    simp [List.range_succ]
  refine ⟨val w, ?_, ?_, ?_⟩
  · norm_num [w, val, Nat.ofDigits]
  · norm_num [w, val, Nat.ofDigits]
  · rw [hdigs, hblk, List.perm_iff_count]
    intro d
    by_cases hd : d < 10
    · interval_cases d <;> simp [w]
    · have hl : d ∉ w := by simp [w]; omega
      have hr : d ∉ ([8, 9, 0, 1, 1, 1, 2, 1, 3, 1, 4, 1] : List ℕ) := by simp; omega
      simp [List.count_eq_zero_of_not_mem hl, List.count_eq_zero_of_not_mem hr]

private def exceptions : List ℕ :=
  [2, 4, 7, 8, 11, 12, 16, 17, 23, 24, 29, 31, 32, 37, 43, 49, 71, 89, 91]

private theorem known_exception (n : ℕ) (h : n ∈ exceptions) : Works n := by
  simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact suf_2
  · exact suf_4
  · exact wit_7
  · exact suf_8
  · exact trip_11
  · exact suf_12
  · exact suf_16
  · exact trip_17
  · exact trip_23
  · exact suf_24
  · exact trip_29
  · exact trip_31
  · exact suf_32
  · exact trip_37
  · exact trip_43
  · exact trip_49
  · exact trip_71
  · exact trip_89
  · exact trip_91

def allTrue (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | a, k + 1 => f a && allTrue f (a + 1) k

lemma allTrue_spec {f : ℕ → Bool} {a k n : ℕ} (h : allTrue f a k = true)
    (h1 : a ≤ n) (h2 : n < a + k) : f n = true := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    simp only [allTrue, Bool.and_eq_true] at h
    by_cases heq : n = a
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

private def coveredSmall (n : ℕ) : Bool :=
  checkAdj n 9 || checkAdj n 2 || checkAdj n 4 || exceptions.contains n

private def checkAdj9 (n : ℕ) : Bool := checkAdj n 9

private theorem batch_small : allTrue coveredSmall 1 98 = true := by decide
private theorem batch_mid0 : allTrue checkAdj9 99 150 = true := by decide
private theorem batch_mid1 : allTrue checkAdj9 249 150 = true := by decide
private theorem batch_mid2 : allTrue checkAdj9 399 150 = true := by decide
private theorem batch_mid3 : allTrue checkAdj9 549 150 = true := by decide
private theorem batch_mid4 : allTrue checkAdj9 699 150 = true := by decide
private theorem batch_mid5 : allTrue checkAdj9 849 151 = true := by decide

theorem all_works (n : ℕ) (hn : 0 < n) : Works n := by
  by_cases h1000 : 1000 ≤ n
  · exact large n h1000
  by_cases h99 : n < 99
  · have hc := allTrue_spec (n := n) batch_small (by omega) (by omega)
    simp only [coveredSmall, Bool.or_eq_true, List.contains_iff_mem] at hc
    rcases hc with ((h | h) | h) | h
    · exact works_of_checkAdj h
    · exact works_of_checkAdj h
    · exact works_of_checkAdj h
    · exact known_exception n h
  by_cases h249 : n < 249
  · have h := allTrue_spec (n := n) batch_mid0 (by omega) (by omega)
    exact works_of_checkAdj h
  by_cases h399 : n < 399
  · have h := allTrue_spec (n := n) batch_mid1 (by omega) (by omega)
    exact works_of_checkAdj h
  by_cases h549 : n < 549
  · have h := allTrue_spec (n := n) batch_mid2 (by omega) (by omega)
    exact works_of_checkAdj h
  by_cases h699 : n < 699
  · have h := allTrue_spec (n := n) batch_mid3 (by omega) (by omega)
    exact works_of_checkAdj h
  by_cases h849 : n < 849
  · have h := allTrue_spec (n := n) batch_mid4 (by omega) (by omega)
    exact works_of_checkAdj h
  · have h := allTrue_spec (n := n) batch_mid5 (by omega) (by omega)
    exact works_of_checkAdj h

private lemma bag_sum (a n : ℕ) : (block a n : Multiset ℕ) =
    (Finset.range n).sum (fun i => (Nat.digits 10 (a + i) : Multiset ℕ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [block, List.range_succ, Multiset.coe_add]

private theorem exact_block (n : ℕ) :
    (block (n + 1) n : Multiset ℕ) = OMA.S_oeis_a076072.nextDigits n := by
  unfold OMA.S_oeis_a076072.nextDigits
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, bag_sum]
  congr 2
  omega

end A76072

theorem OMA.solution : type_of% @OMA.S_oeis_a076072.main := by
  intro n hn
  obtain ⟨m, hm, hd, hbag⟩ := A76072.all_works n hn
  have hmem : m ∈ {k : ℕ | 0 < k ∧ n ∣ k ∧
      (Nat.digits 10 k : Multiset ℕ) = OMA.S_oeis_a076072.nextDigits n} :=
    ⟨hm, hd, (Multiset.coe_eq_coe.mpr hbag).trans (A76072.exact_block n)⟩
  have hbdd : BddAbove {k : ℕ | 0 < k ∧ n ∣ k ∧
      (Nat.digits 10 k : Multiset ℕ) = OMA.S_oeis_a076072.nextDigits n} := by
    refine ⟨10 ^ Multiset.card (OMA.S_oeis_a076072.nextDigits n), ?_⟩
    intro k hk
    have hlen : (Nat.digits 10 k).length = Multiset.card (OMA.S_oeis_a076072.nextDigits n) := by
      rw [← hk.2.2, Multiset.coe_card]
    have hlt : k < 10 ^ (Nat.digits 10 k).length :=
      Nat.lt_base_pow_length_digits (by norm_num : 1 < 10)
    rw [hlen] at hlt
    exact le_of_lt hlt
  have hle : m ≤ OMA.S_oeis_a076072.a n := le_csSup hbdd hmem
  omega
