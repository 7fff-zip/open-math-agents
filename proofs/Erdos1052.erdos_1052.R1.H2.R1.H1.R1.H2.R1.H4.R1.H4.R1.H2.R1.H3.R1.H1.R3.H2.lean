import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R3

/-!
The forced-223 argument and its rational path bounds are by wtho704, public
commit ca07a99b154493d9cd942f8e17de91f8606f48db. The two certificates and
their verification below are reproduced from RobVanProd's merged proof
https://github.com/lefttosolve2/open-math-agents/pull/54167 (tables 5 and 6).
The ancestor path-product estimate is due to adammcarter, with related
bounds by aroth01 and jacklarmer. This specialization applies the two
certificates to the hypotheses of tsik2011-dev's reduction #64192.
-/
namespace No223Certificate

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1

-- The Mersenne estimate is from PR #2626, as recorded in the merged 607-family reduction.
private theorem mersenne_small7 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 131071) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 := by
  have hk17 : k < 17 := by
    by_contra h
    have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

-- The Mersenne leaves: weights at 3, 7, 31, 127, then 8191, then the tail from 131071 on.
private theorem mersenne_bound7 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * (4096 / 4095 * (32768 / 32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 8191), q ∈ L ∧ 8191 ≤ q := fun q hq => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
    exact ⟨h1, by omega⟩
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q < 8191))
    (fun q => q < 131071) β
  have hmid : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q ≤
      4096 / 4095 := by
    have hsub : (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071) ⊆ {8191} := by
      intro q hq
      obtain ⟨hqL2, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqL, hge⟩ := hmemT q hqL2
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small7 (hLp q hqL) hk hlt
      rw [Finset.mem_singleton]
      omega
    calc ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q
        ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le)
            (fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).2)
      _ ≤ ∏ q ∈ ({8191} : Finset ℕ), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
          Finset.prod_le_prod_of_subset_of_one_le hsub
            (fun q hq => by
              have h8 := (hmemT q (Finset.mem_filter.mp hq).1).2
              have h8q : (8191 : ℚ) ≤ q := by exact_mod_cast h8
              exact div_nonneg (by linarith) (by linarith))
            (fun q (hq : q ∈ ({8191} : Finset ℕ)) _ => by
              have := Finset.mem_singleton.mp hq
              subst this
              norm_num)
      _ = 4096 / 4095 := by norm_num
  have htail : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
      32768 / 32767 := by
    have hmemT2 : ∀ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
        q ∈ L ∧ 131071 ≤ q := fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hq
      exact ⟨(hmemT q h1).1, by omega⟩
    have hle : ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q ≤
        ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071),
          (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT2 q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT2 q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (hmemT2 q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT2 q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT2 q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnn1 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 8191), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hnnA : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hnnB : (0 : ℚ) ≤ ∏ q ∈ (L.filter (fun q => ¬ q < 8191)).filter (fun q => ¬ q < 131071), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q (Finset.mem_filter.mp hq).1).1).1.le
  have hM : (0 : ℚ) ≤ β 3 * β 7 * β 31 * β 127 := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity
  rw [← hsplit, ← hsplit2]
  exact mul_le_mul hsmall (mul_le_mul hmid htail hnnB (by norm_num))
    (mul_nonneg hnnA hnnB) hM

-- Adapted from close257 in PR #40289. For k up to 9 the only primes
-- of the form 2^k * 257 - 1 are 4111 and 16447.
set_option maxRecDepth 16384 in
private theorem sharper_close {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e) (β : ℕ → ℚ)
    (hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({257} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (hnum : (1 + 1 / (2 : ℚ)^24) * ((1+257^2)/(257^2)) *
      ((β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767))) * ((257^2/(257^2-3))*(4112/4110*((16448/16446)*(131584/131582))))) < 2) :
    False := by
  classical
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨L,hLP,hL,hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 257 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hL x hx c hc h2 hd)
  have hpos : ∀ x ∈ L, 0 < β x :=
    fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hM : ∏ x ∈ L.filter (fun x => ¬ 257 ∣ x + 1), β x ≤
      β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767)) := by
    apply mersenne_bound7
    · exact fun x hx => (hP _ (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL,hxn⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxn (hleaf x hxL c hc h2 hd ▸ hd))
    · exact fun x hx => ⟨hpos x (Finset.mem_filter.mp hx).1, (hBd x (hLP (Finset.mem_filter.mp hx).1)).2⟩
    · exact h1
  have hZ : ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    exact Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => (hBd x (hLP (Finset.mem_filter.mp hx).1)).2)
  have hC : 0 ≤ β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767)) := by
    obtain ⟨h3,h7,h31,h127⟩ := h1
    positivity
  have hsplit : ∏ x ∈ L, β x ≤
      (β 3 * β 7 * β 31 * β 127 * (4096/4095*(32768/32767))) *
      ∏ x ∈ L.filter (fun x => 257 ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 257 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le) hC
  have hcombined := hmain.trans (mul_le_mul_of_nonneg_left hsplit (by positivity))
  have htail := zleaves_two (s := 9) (q0 := 4111) (q1 := 16447) hz (by norm_num)
    (by norm_num) (by norm_num) (fun k hk h9 hp => by
      by_cases h4 : k = 4
      · subst k
        exact Or.inl (by norm_num)
      by_cases h6 : k = 6
      · subst k
        exact Or.inr (by norm_num)
      exfalso
      interval_cases k <;> first | omega | (norm_num at hp))
    (fun x hx => hP x (hLP hx)) hleaf
  refine table_close hm hcombined (by positivity) (kk_le (by norm_num) (le_refl 257) he) hC
    (Finset.prod_nonneg fun x hx => B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)
    htail ?_
  norm_num at hnum ⊢
  exact hnum

-- Each table assumes that the primes in present occur and those in absent do not.
-- Reasons justify additional exclusions. A row (c,v,k) bounds the whole path above
-- c by v/1000000. Multipliers below k are checked individually. At or above k the
-- decreasing bound (p+1)/(p-1) suffices. The smaller list witnesses prime divisors
-- below c when a putative parent belongs to a different path.
private structure Table where
  present : List ℕ
  absent : List ℕ
  floor : ℕ
  reasons : List (ℕ × ℕ × ℕ)
  rows : List (ℕ × ℕ × ℕ)
  excluded : List ℕ
  smaller : List ℕ

private def major (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

-- A rule excludes p by abundance, closure, a square divisor, or a shared divisor.
private def validReason (t : Table) (old : List ℕ) (row : ℕ × ℕ × ℕ) : Bool :=
  let (p,d,s) := row
  decide ((d=0 ∧ p<t.floor ∧ p∉t.present) ∨
    (d.Prime ∧ d≠2 ∧ d≠257 ∧ d ∣ p+1 ∧
      ((s=0 ∧ d∈old) ∨ (s=1 ∧ d*d ∣ p+1) ∨ (s∈t.present ∧ s≠p ∧ d∣s+1))))

private def validate (t : Table) (old : List ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => decide (old = t.excluded)
  | r :: rs => validReason t old r && validate t (r.1 :: old) rs

private lemma ban_sound {P : Finset ℕ} (t : Table)
    (hyes : ∀ p ∈ t.present, p ∈ P) (hno : ∀ p ∈ t.absent, p ∉ P)
    (hfloor : ∀ p ∈ P, p ∉ t.present → t.floor ≤ p)
    (hclosed : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, d∣p+1 → d∈P)
    (hsquare : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, ¬d*d∣p+1)
    (hunique : ∀ d : ℕ, d.Prime → d≠2 → d≠257 → ∀ p ∈ P, ∀ q ∈ P,
      d∣p+1 → d∣q+1 → p=q)
    (hv : validate t t.absent t.reasons = true) : ∀ p ∈ t.excluded, p ∉ P := by
  suffices h : ∀ (rs : List (ℕ×ℕ×ℕ)) (ns : List ℕ), (∀ p ∈ ns, p ∉ P) →
      validate t ns rs = true → ∀ p ∈ t.excluded, p ∉ P from h t.reasons t.absent hno hv
  intro rs
  induction rs with
  | nil =>
    intro ns hn hv
    have he : ns = t.excluded := of_decide_eq_true hv
    rwa [← he]
  | cons r rs ih =>
    intro ns hn hv
    obtain ⟨p,d,s⟩ := r
    simp only [validate, Bool.and_eq_true, validReason, decide_eq_true_eq] at hv
    apply ih (p :: ns) _ hv.2
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · intro hp
      rcases hv.1 with ⟨_,hlt,hout⟩ | ⟨pr,h2,h257,hd,other⟩
      · exact (Nat.not_le_of_lt hlt) (hfloor q hp hout)
      · rcases other with ⟨_,ho⟩ | ⟨_,hs⟩ | ⟨hs,ne,hsd⟩
        · exact hn d ho (hclosed d pr h2 h257 q hp hd)
        · exact hsquare d pr h2 h257 q hp hs
        · exact ne (hunique d pr h2 h257 s (hyes s hs) q hp hsd hd)
    · exact hn q hq

private def fraction (rows : List (ℕ×ℕ×ℕ)) (p : ℕ) : ℕ × ℕ :=
  match rows.lookup p with
  | some (v,_) => (v,1000000)
  | none => (p+1,p-1)

private def weight (rows : List (ℕ×ℕ×ℕ)) (excluded : List ℕ) (p : ℕ) : ℚ :=
  if p ∈ excluded then 1 else
    match rows.lookup p with
    | some (v,_) => (v : ℚ)/1000000
    | none => major p

private lemma weight_frac {rows : List (ℕ×ℕ×ℕ)} {ex : List ℕ} {p : ℕ} (hp : 2 ≤ p)
    (hn : p ∉ ex) : weight rows ex p = ((fraction rows p).1 : ℚ) / (fraction rows p).2 ∧
    0 < (fraction rows p).2 := by
  cases h : rows.lookup p with
  | none => simp [weight, fraction, hn, h, major, Nat.cast_sub (show 1≤p by omega), show 1<p by omega]
  | some r => obtain ⟨v,k⟩ := r; simp [weight, fraction, hn, h]

private lemma lookup_mem {c v k : ℕ} {l : List (ℕ × ℕ × ℕ)}
    (h : l.lookup c = some (v,k)) : (c,v,k) ∈ l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨b,a⟩ := a
    by_cases e : c=b
    · subst b
      have ha : a=(v,k) := by simpa [List.lookup] using h
      subst a
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup, beq_eq_false_iff_ne.mpr e] using h))

-- The numerical test only needs one proper divisor to discard a composite integer.
private def divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257]

private def composite (p : ℕ) : Bool :=
  decide (p < 2) || divisors.any (fun d => decide (1 < d ∧ d < p ∧ d ∣ p))

private lemma composite_false {p : ℕ} (hp : p.Prime) : composite p = false := by
  have hn : ¬ composite p = true := by
    simp only [composite, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    rintro (h | ⟨d, _, h, hd, hdvd⟩)
    · exact (Nat.not_lt_of_ge hp.two_le) h
    · rcases (Nat.dvd_prime hp).mp hdvd with rfl | rfl <;> omega
  cases h : composite p <;> simp_all

private def rowOK (t : Table) (excluded : List ℕ) (r : ℕ×ℕ×ℕ) : Bool :=
  let (c,v,k) := r
  let u := c*k-1
  decide (2 ≤ u ∧ 2 ≤ c ∧ (c+1)*1000000 ≤ c*v ∧ v*(c-1) ≤ (c+1)*1000000 ∧
    (c+1)*(u+1)*1000000 ≤ c*v*(u-1)) &&
  (List.range k).all (fun j =>
    let p := c*j-1
    decide ((c+1)*(fraction t.rows p).1*1000000 ≤ c*v*(fraction t.rows p).2) ||
    composite p || decide (p ∈ excluded) ||
    t.smaller.any (fun q => decide (q<c ∧ q.Prime ∧ q≠2 ∧ q≠257 ∧ q∣p+1)))

private lemma read_row (t : Table) (excluded : List ℕ) (c v k : ℕ)
    (ok : rowOK t excluded (c,v,k) = true) :
    2 ≤ c*k-1 ∧ (1+1/(c:ℚ) ≤ (v:ℚ)/1000000 ∧ (v:ℚ)/1000000 ≤ major c) ∧
    (1+1/(c:ℚ))*major (c*k-1) ≤ (v:ℚ)/1000000 ∧
    ∀ j : Fin k, let p := c*j.val-1
      p.Prime → p ∉ excluded →
      (∀ q : ℕ, q.Prime → q≠2 → q≠257 → q∣p+1 → c≤q) →
      (1+1/(c:ℚ))*weight t.rows excluded p ≤ (v:ℚ)/1000000 := by
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨hu,hc,ha,hb,hd⟩,small⟩ := ok
  have hc' : (0:ℚ)<c := by exact_mod_cast (show 0<c by omega)
  have hc1 : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
  have hu' : (1:ℚ)<(↑(c*k-1):ℚ) := by exact_mod_cast (show 1<c*k-1 by omega)
  have hfactor : 1+1/(c:ℚ)=((c:ℚ)+1)/c := by field_simp
  rw [hfactor]
  refine ⟨hu,⟨?_,?_⟩,?_,?_⟩
  · rw [div_le_div_iff₀ hc' (by norm_num)]
    exact_mod_cast (by simpa [Nat.mul_comm] using ha : (c+1)*1000000 ≤ v*c)
  · unfold major
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    have g : (v:ℚ)*(↑(c-1):ℚ) ≤ ((c:ℚ)+1)*1000000 := by exact_mod_cast hb
    simpa [Nat.cast_sub (show 1≤c by omega)] using g
  · let u := c*k-1
    change (((c:ℚ)+1)/c)*(((u:ℚ)+1)/((u:ℚ)-1)) ≤ (v:ℚ)/1000000
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hc' (by dsimp [u]; linarith)) (by norm_num)]
    have g : ((c:ℚ)+1)*((u:ℚ)+1)*1000000 ≤ c*v*(↑(u-1):ℚ) := by exact_mod_cast hd
    rw [Nat.cast_sub (show 1≤u by omega),Nat.cast_one] at g
    linarith only [g]
  · intro j p hp hout hmin
    have s := List.all_eq_true.mp small j.val (List.mem_range.mpr j.isLt)
    change (decide ((c+1)*(fraction t.rows p).1*1000000 ≤ c*v*(fraction t.rows p).2) ||
      composite p || decide (p ∈ excluded) ||
      t.smaller.any (fun q => decide (q<c ∧ q.Prime ∧ q≠2 ∧ q≠257 ∧ q∣p+1))) = true at s
    simp only [hout, composite_false hp, decide_false, Bool.or_false, Bool.or_eq_true,
      decide_eq_true_eq, List.any_eq_true] at s
    rcases s with s | ⟨q,_,hq⟩
    · obtain ⟨eqw,hpos⟩ := weight_frac (rows:=t.rows) hp.two_le hout
      rw [eqw,div_mul_div_comm,div_le_div_iff₀ (mul_pos hc' (by exact_mod_cast hpos)) (by norm_num)]
      have g : ((c:ℚ)+1)*(fraction t.rows p).1*1000000 ≤ (c:ℚ)*v*(fraction t.rows p).2 := by exact_mod_cast s
      linarith only [g]
    · exact False.elim ((Nat.not_le_of_lt hq.1) (hmin q hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2))

private lemma bounds {t : Table} {ex : List ℕ} (hok : t.rows.all (rowOK t ex) = true)
    {c : ℕ} (hc : 2≤c) (hn : c∉ex) :
    1+1/(c:ℚ) ≤ weight t.rows ex c ∧ weight t.rows ex c ≤ major c := by
  cases h : t.rows.lookup c with
  | none => simp only [weight, h, if_neg hn]; exact ⟨one_add_le_B hc,le_rfl⟩
  | some r =>
    obtain ⟨v,k⟩ := r
    simpa only [weight,if_neg hn,h] using
      (read_row t ex c v k (List.all_eq_true.mp hok _ (lookup_mem h))).2.1

private lemma edge {t : Table} {ex : List ℕ} (hok : t.rows.all (rowOK t ex) = true)
    {c p : ℕ} (hc : c∉ex) (hp : p.Prime) (hpout : p∉ex) (hd : c∣p+1)
    (hmin : ∀ q : ℕ, q.Prime → q≠2 → q≠257 → q∣p+1 → c≤q)
    (hs : weight t.rows ex c ≠ major c) :
    (1+1/(c:ℚ))*weight t.rows ex p ≤ weight t.rows ex c := by
  cases h : t.rows.lookup c with
  | none => exact (hs (by simp [weight,hc,h])).elim
  | some r =>
    obtain ⟨v,k⟩ := r
    have row := read_row t ex c v k (List.all_eq_true.mp hok _ (lookup_mem h))
    obtain ⟨j,hj⟩ := hd
    have eqp : p=c*j-1 := by omega
    conv_rhs => simp only [weight,if_neg hc,h]
    by_cases hjk : j<k
    · simpa only [←eqp] using row.2.2.2 ⟨j,hjk⟩ (by simpa only [←eqp] using hp)
        (by simpa only [←eqp] using hpout) (by simpa only [←eqp] using hmin)
    · have hj' := Nat.mul_le_mul_left c (show k≤j by omega)
      have hb := B_anti (a:=c*k-1) row.1 (b:=p) (by omega)
      exact (mul_le_mul_of_nonneg_left ((bounds hok hp.two_le hpout).2.trans hb) (by positivity)).trans row.2.2.1

-- For an additional prime below the floor, its contribution would reach or exceed two.
private def floorOK (t : Table) : Bool :=
  let S := t.present.toFinset
  let u := ∏ s ∈ S, (s+1)
  let v := ∏ s ∈ S, s
  (List.range t.floor).all fun j => decide (2*(j*v) ≤ (j+1)*u)

private def passed (t : Table) : Bool :=
  let excluded := t.excluded
  let w := weight t.rows excluded
  validate t t.absent t.reasons && floorOK t && t.rows.all (rowOK t excluded) &&
    decide (1 ≤ w 3 ∧ 1 ≤ w 7 ∧ 1 ≤ w 31 ∧ 1 ≤ w 127) &&
    decide ((1 + 1/(2:ℚ)^24)*((1+257^2)/(257^2)) *
      ((w 3*w 7*w 31*w 127*(4096/4095*(32768/32767)))*((257^2/(257^2-3))*(4112/4110*((16448/16446)*(131584/131582))))) < 2)

private theorem impossible_table {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)*∏ p ∈ P, (p+1)=2^(m+1)*257^e*∏ p ∈ P, p)
    (hm : 24 ≤ m) (he : 2 ≤ e) (t : Table) (ht : passed t=true)
    (hy : ∀ q ∈ t.present, q ∈ P) (hn : ∀ q ∈ t.absent, q ∉ P) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257^e → c ∈ ({257}:Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨clos,_,unique,_,_,square,_,_⟩ := facts hP hK E
  simp only [passed, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨⟨⟨⟨heq,hfloor⟩,hrows⟩,hleaf⟩,hnum⟩ := ht
  have floor_bound : ∀ p ∈ P, p ∉ t.present → t.floor ≤ p := by
    intro p hp hout
    by_contra! hl
    have bad := List.all_eq_true.mp hfloor p (List.mem_range.mpr hl)
    have sy : t.present.toFinset ⊆ P := fun q hq => hy q (List.mem_toFinset.mp hq)
    have ha := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (by positivity : 0 < 257^e)
      (by omega : 257^e ≤ 1+257^e) E (Finset.insert_subset hp sy)
    have houts : p ∉ t.present.toFinset := by simpa using hout
    rw [Finset.prod_insert houts, Finset.prod_insert houts] at ha
    exact (not_le_of_gt ha) (of_decide_eq_true bad)
  have out := ban_sound t hy hn floor_bound
    (fun d pr h2 h257 => clos d pr h2 (by simpa using h257))
    (fun d pr h2 h257 => square d pr h2 (by simpa using h257))
    (fun d pr h2 h257 => unique d pr h2 (by simpa using h257))
    heq
  have allowed (p : ℕ) (hp : p ∈ P) : p ∉ t.excluded := fun h => out p h hp
  apply sharper_close hP E hm he (weight t.rows (t.excluded))
  · exact fun p hp => bounds hrows (hP _ hp).1.two_le (allowed p hp)
  · intro p hp c hc hd hmin hs
    exact edge hrows (allowed c hc) (hP p hp).1 (allowed p hp) hd
      (fun q hq h2 h257 hdiv => hmin q hq h2 (by simpa using h257) hdiv) hs
  · exact hleaf
  · exact hnum

set_option maxRecDepth 20000 in
private def table5 : Table :=
  { present := [3, 5, 7, 19, 31]
    absent := [2, 13, 223, 257, 433]
    floor := 152
    reasons := [(37,0,0), (113,0,0), (151,0,0), (227,3,5), (379,5,19), (569,3,5), (683,3,1), (29,0,0),
     (41,0,0), (83,0,0), (97,0,0), (139,0,0), (167,3,5), (181,13,0), (251,3,1), (293,7,1),
     (11,0,0), (307,11,0), (349,5,1), (419,3,5), (461,3,5), (503,3,1), (587,7,1), (43,0,0),
     (601,43,0), (23,0,0), (643,23,0), (727,13,0), (769,5,19), (797,3,5), (811,29,0), (839,3,5),
     (61,0,0), (853,61,0), (881,3,1), (67,0,0), (937,67,0), (73,0,0), (1021,73,0), (1049,5,1),
     (1091,3,5), (1217,3,5), (1231,11,0), (1259,3,1), (1301,3,5), (1399,5,1), (1427,3,5), (53,0,0),
     (1483,53,0), (1511,3,1), (1553,3,5), (1567,7,1), (1609,5,19), (1637,3,1), (1693,11,1), (1721,3,5),
     (127,0,0), (1777,127,0), (557,3,1), (619,5,19), (743,3,5), (929,3,5)]
    rows := [(3,1689058,4), (5,1266726,8), (7,1144143,255), (19,1055530,39), (31,1033722,46),
     (607,1002668,4), (991,1001331,7), (1063,1001046,18), (1213,1000929,16)]
    excluded := [929, 743, 619, 557, 1777, 127, 1721, 1693, 1637, 1609, 1567, 1553,
     1511, 1483, 53, 1427, 1399, 1301, 1259, 1231, 1217, 1091, 1049, 1021,
     73, 937, 67, 881, 853, 61, 839, 811, 797, 769, 727, 643,
     23, 601, 43, 587, 503, 461, 419, 349, 307, 11, 293, 251,
     181, 167, 139, 97, 83, 41, 29, 683, 569, 379, 227, 151,
     113, 37, 2, 13, 223, 257, 433]
    smaller := [7] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked5 : passed table5 = true := by decide +kernel

-- The alternative with 433 but without 223 is impossible.
set_option maxRecDepth 20000 in
private def table6 : Table :=
  { present := [3, 5, 7, 19, 31, 433]
    absent := [2, 13, 223, 257]
    floor := 235
    reasons := [(37,0,0), (113,0,0), (151,0,0), (227,0,0), (379,5,19), (569,3,5), (16981,7,433), (36389,3,5),
     (683,3,1), (29,0,0), (41,0,0), (83,0,0), (97,0,0), (139,0,0), (167,0,0), (181,0,0),
     (251,3,1), (293,7,1), (307,7,433), (349,5,1), (419,3,5), (48481,7,433), (461,3,5), (503,3,1),
     (587,7,1), (601,7,433), (643,7,433), (727,7,433), (61,0,0), (557,3,1), (619,5,19), (743,3,5),
     (929,3,5), (991,31,433), (1301,3,5), (1487,3,5), (1549,5,1), (2293,31,433), (2417,3,5), (2789,3,1),
     (2851,31,433), (3037,7,1), (3347,3,1), (3533,3,5), (3719,3,5), (3967,31,433), (4091,3,5), (4153,31,433),
     (4339,5,19), (4463,3,1), (4649,5,1), (5021,3,1), (5393,3,5), (5641,7,433), (5827,31,433), (6199,5,1),
     (6323,3,5), (6571,31,433), (7129,5,19), (7253,3,1), (7687,31,1), (7873,31,433), (8059,5,19), (8369,3,1),
     (8431,31,433), (8741,3,5), (8803,31,433), (9547,7,433), (9733,31,433), (9857,3,5), (10477,13,1), (10601,3,1),
     (10663,31,433), (10973,3,5), (11159,3,1), (11593,31,433), (11717,3,1), (11779,5,19), (11903,3,5), (12647,3,5),
     (13267,31,433), (13577,3,5), (13763,3,5), (14011,31,433), (14197,31,433), (14321,3,5), (14879,3,5), (15313,31,433),
     (15809,3,5), (16057,7,433), (16553,3,5), (16987,31,433), (17359,5,19), (17483,3,5), (17669,3,5), (18041,3,5),
     (18289,5,19), (18413,3,1), (18661,7,433), (19157,3,5), (19219,31,1), (19777,31,433), (19963,7,433), (20149,5,1),
     (20521,31,433), (20707,31,433), (21017,3,5), (22133,3,5), (22381,19,1), (22567,7,433), (22691,3,5), (22877,3,1),
     (23063,31,1), (23311,31,433), (23497,31,433), (23869,5,19), (23993,3,1), (24179,3,5), (24551,3,1), (24799,5,1),
     (24923,3,5), (25171,7,433), (25357,31,433), (25667,3,1), (26597,3,5), (26783,3,1), (27031,31,433), (27527,3,5),
     (27961,31,433), (28643,3,5), (29077,7,433), (29201,3,5), (29387,3,5), (29573,3,1), (29759,3,5), (30689,3,1),
     (30937,31,433), (31123,31,433), (31247,3,1), (31991,3,5), (32363,3,1), (32611,31,433), (32797,23,1), (32983,7,433),
     (33107,3,5), (33479,3,1), (33851,3,5), (34471,31,433), (34781,3,5), (34843,31,433), (35153,3,1), (35339,3,5),
     (35401,31,433), (35897,3,5), (36083,3,5), (36269,3,1), (37013,3,5), (37199,5,1), (37447,31,433), (37571,3,5),
     (37633,31,433), (38377,31,433), (38501,3,1), (38749,5,1), (38873,3,5), (39679,5,19), (39989,3,5), (40237,31,433),
     (40361,31,1), (40423,31,433), (40609,5,19), (41539,5,19), (41849,3,1), (41911,13,1), (42221,3,5), (42283,31,1),
     (42407,3,1), (42841,31,433), (43151,3,5), (43399,5,1), (44267,3,5), (44453,3,5), (44701,7,433), (44887,31,433),
     (45197,3,1), (45259,5,19), (45569,7,1), (45631,31,433), (45817,31,433), (46499,5,1), (46747,31,433), (46933,31,433),
     (47057,3,5), (47119,5,19), (47491,31,433), (48049,5,1), (48731,3,5), (49103,3,1), (49537,31,433), (50033,3,5),
     (50591,3,5), (50777,3,1), (50839,5,19), (51521,3,5), (127,0,0)]
    rows := [(3,1688585,4), (5,1266420,8), (7,1145928,107), (19,1055329,42), (31,1032298,1668),
     (433,1002665,14), (607,1002538,4), (1213,1000864,42), (3463,1000329,15)]
    excluded := [127, 51521, 50839, 50777, 50591, 50033, 49537, 49103, 48731, 48049, 47491, 47119,
     47057, 46933, 46747, 46499, 45817, 45631, 45569, 45259, 45197, 44887, 44701, 44453,
     44267, 43399, 43151, 42841, 42407, 42283, 42221, 41911, 41849, 41539, 40609, 40423,
     40361, 40237, 39989, 39679, 38873, 38749, 38501, 38377, 37633, 37571, 37447, 37199,
     37013, 36269, 36083, 35897, 35401, 35339, 35153, 34843, 34781, 34471, 33851, 33479,
     33107, 32983, 32797, 32611, 32363, 31991, 31247, 31123, 30937, 30689, 29759, 29573,
     29387, 29201, 29077, 28643, 27961, 27527, 27031, 26783, 26597, 25667, 25357, 25171,
     24923, 24799, 24551, 24179, 23993, 23869, 23497, 23311, 23063, 22877, 22691, 22567,
     22381, 22133, 21017, 20707, 20521, 20149, 19963, 19777, 19219, 19157, 18661, 18413,
     18289, 18041, 17669, 17483, 17359, 16987, 16553, 16057, 15809, 15313, 14879, 14321,
     14197, 14011, 13763, 13577, 13267, 12647, 11903, 11779, 11717, 11593, 11159, 10973,
     10663, 10601, 10477, 9857, 9733, 9547, 8803, 8741, 8431, 8369, 8059, 7873,
     7687, 7253, 7129, 6571, 6323, 6199, 5827, 5641, 5393, 5021, 4649, 4463,
     4339, 4153, 4091, 3967, 3719, 3533, 3347, 3037, 2851, 2789, 2417, 2293,
     1549, 1487, 1301, 991, 929, 743, 619, 557, 61, 727, 643, 601,
     587, 503, 461, 48481, 419, 349, 307, 293, 251, 181, 167, 139,
     97, 83, 41, 29, 683, 36389, 16981, 569, 379, 227, 151, 113,
     37, 2, 13, 223, 257]
    smaller := [7, 19] }

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private lemma checked6 : passed table6 = true := by decide +kernel


/-- The two support certificates exclude the absence of 223, independently of 433. -/
theorem no223 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (large : 24 ≤ padicValNat 2 n) (d5 : 5 ∣ n) (d19 : 19 ∣ n)
    (d7 : 7 ∣ n) (d31 : 31 ∣ n) (no223 : ¬ 223 ∣ n)
    (cut : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 257 → p ≤ 151 → p ∣ n →
      p ∈ ({3,5,7,19,31}:Finset ℕ)) : False := by
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({257} : Finset ℕ))
  obtain ⟨prime,_,sq⟩ := (rep 257).mpr rfl
  have he := (prime.pow_dvd_iff_le_factorization hn.2.ne').mp sq
  obtain ⟨zd, simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' rep
  obtain ⟨ordinary,bal⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨prime,zd,hn.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change ∀ p∈P,p.Prime ∧ p≠2 at ordinary
  change (2^(padicValNat 2 n)+1)*(1+257^(n.factorization 257))*(∏p∈P,(p+1)) =
    2^(padicValNat 2 n+1)*257^(n.factorization 257)*(∏p∈P,p) at bal
  have hmem {q : ℕ} (pq : q.Prime) (h2 : q≠2) (h257 : q≠257) (dv : q∣n) : q∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨pq,dv,hn.2.ne'⟩⟩,by simpa using h257⟩
  have hdvd {q : ℕ} (h : q∈P) : q∣n := Nat.dvd_of_mem_primeFactors (mem_erase.mp (mem_filter.mp h).1).2
  have m5 := hmem (by decide) (by decide) (by decide) d5
  have m7 := hmem (by decide) (by decide) (by decide) d7
  have m19 := hmem (by decide) (by decide) (by decide) d19
  have m31 := hmem (by decide) (by decide) (by decide) d31
  have core (c : ℕ) (pr : c.Prime) (hd : c∣257^(n.factorization 257)) : c∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pr prime).mp (pr.dvd_of_dvd_pow hd))
  have m3 := (facts ordinary core bal).1 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
  have n223 : 223∉P := fun h => no223 (hdvd h)
  have n13 : 13∉P := fun h =>
    (by decide : 13∉({3,5,7,19,31}:Finset ℕ)) (cut 13 (by decide) (by decide) (by decide) (by decide) (hdvd h))
  have n2 : 2∉P := fun h => (ordinary 2 h).2 rfl
  have n257 : 257∉P := by simp [P]
  by_cases h433 : 433∈P
  · apply impossible_table ordinary bal large he table6 checked6
    · intro q hq
      change q ∈ ([3,5,7,19,31,433] : List ℕ) at hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro q hq
      change q ∈ ([2,13,223,257] : List ℕ) at hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl <;> assumption
  · apply impossible_table ordinary bal large he table5 checked5
    · intro q hq
      change q ∈ ([3,5,7,19,31] : List ℕ) at hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
    · intro q hq
      change q ∈ ([2,13,223,257,433] : List ℕ) at hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
end No223Certificate

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R3.H2 := by
  refine ⟨23, ?_⟩
  intro n hn rep _ _ d5 d19 d7 _ d31 no223 cut
  by_contra! large
  exact No223Certificate.no223 hn rep (by omega) d5 d19 d7 d31 no223 cut
