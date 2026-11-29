import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1
import Mathlib.Data.Nat.Choose.Factorization

/-!
For a window of length m = k+1, write the endpoint as n = m! (t+1) - 1.
The first hypothesis asks for positive upper density of indices t that pass
the small-prime budget and have every larger prime divisor of the window
divide the central binomial coefficient at least once.

The second hypothesis concerns absolute endpoints. A deficit that survives
the first test must involve a repeated prime in a window term. If these
exceptional endpoints have density zero, their inverse image under the
fixed progression also has density zero. Taking one radical candidate
outside that inverse image supplies every prime with the required multiplicity.

Credit: @novnski. The fixed-prime digit estimates of @kaleidoKurt and the
square-divisor tail estimates of @yuka30240 are used to prove H2 below.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2
open Finset

/-- Positive upper density of admissible indices passing the radical test. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, ∃ T ≥ L, ∃ G : Finset ℕ,
    G ⊆ range T ∧ T < C * G.card ∧ ∀ t ∈ G,
      let m := k+1
      let n := m.factorial*(t+1)-1
      (∀ p : ℕ, p.Prime → p ≤ m →
        (n.descFactorial m).factorization p ≤ (n+1).factorization p) ∧
      (∀ p : ℕ, p.Prime → m < p → ∀ i ≤ k, p ∣ n-i → p ∣ n.centralBinom)

/-- The absolute endpoints with a multiplicity deficit at a repeated prime have density zero. -/
def H2 : Prop :=
  ∀ k C : ℕ, ∃ L : ℕ, ∀ X ≥ L, ∀ E : Finset ℕ, E ⊆ range X →
    (∀ n ∈ E, ∃ p : ℕ, p.Prime ∧ k+1 < p ∧ ∃ i ≤ k, p^2 ∣ n-i ∧
      n.centralBinom.factorization p < (n-i).factorization p) →
    C * E.card ≤ X


/- The following maximal-digit and floor-sum estimates are adapted from the
merged reductions by @kaleidoKurt (Erdos396.erdos_396.R1.H2.R1.H2.R2)
and @yuka30240 (Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R4).
They make the proof of H2 independent of any unproved statement. -/
theorem pred_mod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : a ∣ b) :
    (b-1) % a = a-1 := by
  have h := Nat.mod_add_mod (b-1) a 1
  rw [Nat.sub_add_cancel hb, Nat.dvd_iff_mod_eq_zero.mp hd] at h
  have hlt := Nat.mod_lt (b-1) ha
  by_contra hn
  rw [Nat.mod_eq_of_lt (show (b-1)%a+1 < a by omega)] at h
  omega

theorem maximal_block {p n T j : ℕ} (hp : p.Prime)
    (block : n / (p^T)^j % (p^T) = p^T - 1) :
    T ≤ n.centralBinom.factorization p := by
  let b := T*j
  let B := Nat.log p (n+n) + b + T + 1
  have hblock : n / p^b % (p^T) = p^T - 1 := by simpa only [b, pow_mul] using block
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (show Nat.log p (n+n) < B by dsimp [B]; omega)]
  rw [← card_range T]
  apply card_le_card_of_injOn (fun i : ℕ => b+(i+1))
  · intro i hi
    have hit := mem_range.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 1 ≤ b+(i+1); omega,
      by change b+(i+1) < B; dsimp [B]; omega⟩, ?_⟩
    have dv := Nat.pow_dvd_pow p (show i+1 ≤ T by omega)
    have hmod : n / p^b % p^(i+1) = p^(i+1)-1 := by
      rw [← Nat.mod_mod_of_dvd (n / p^b) dv, hblock]
      exact pred_mod (Nat.pow_pos hp.pos) (Nat.pow_pos hp.pos) dv
    have two : 2 ≤ p^(i+1) := by
      rw [pow_succ]
      exact hp.two_le.trans (Nat.le_mul_of_pos_left p (Nat.pow_pos hp.pos))
    have hscale := Nat.mul_le_mul_left (p^b)
      (show p^(i+1) ≤ (p^(i+1)-1) + (p^(i+1)-1) by omega)
    rw [Nat.mul_add] at hscale
    rw [pow_add, Nat.mod_mul, hmod]
    exact hscale.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro a _ b' _ h
    change b+(a+1) = b+(b'+1) at h
    omega

theorem power_gain (a j : ℕ) :
    a^(j+1)+(j+1)*a^j ≤ (a+1)^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [pow_succ (a+1) (j+1)]
    apply le_trans _ h
    rw [pow_succ a (j+1), pow_succ a j]
    nlinarith [Nat.zero_le ((j+1)*a^j)]

theorem double_bound {C N x a b : ℕ} (hx : x ≤ a+b)
    (ha : 2*C*a ≤ N) (hb : 2*C*b ≤ N) : C*x ≤ N := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    2*(C*x) ≤ (2*C)*(a+b) := by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (2*C) hx
    _ = 2*C*a + 2*C*b := Nat.mul_add _ _ _
    _ ≤ N+N := Nat.add_le_add ha hb
    _ = 2*N := (two_mul _).symm

lemma square_quotient_step (X b : ℕ) (hb : 0 < b) :
    X / (b + 1) ^ 2 + X / (b + 1) ≤ X / b := by
  let q := X / (b + 1)
  have hq : q * (b + 1) ≤ X := Nat.div_mul_le_self _ _
  have hs : (q / (b + 1)) * b ≤ q := calc
    _ ≤ (q / (b + 1)) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ q := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hb).2
  rw [pow_two, ← Nat.div_div_eq_div_mul]
  change (q / (b + 1) + q) * b ≤ X
  rw [Nat.add_mul]
  calc
    _ ≤ q + q * b := Nat.add_le_add_right hs _
    _ = q * (b + 1) := by ring
    _ ≤ X := hq

lemma square_quotient_tail (X B t : ℕ) (hB : 0 < B) :
    (∑ j ∈ range t, X / (B + j + 1) ^ 2) + X / (B + t) ≤ X / B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (square_quotient_step X (B + t) (by omega)) _).trans ih

lemma shifted_multiples_bound (X i q : ℕ) :
    ((range X).filter (fun n => i < n ∧ q ∣ n - i)).card ≤ X / q := by
  let multiples := (Icc 1 (X / q)).image (fun z => i + q * z)
  have hsub : (range X).filter (fun n => i < n ∧ q ∣ n - i) ⊆ multiples := by
    intro n hn
    obtain ⟨hnX, hin, hd⟩ := mem_filter.mp hn
    have hnlt := mem_range.mp hnX
    obtain ⟨z, hz⟩ := hd
    have hp : 0 < q * z := by omega
    have hq : 0 < q := Nat.pos_of_mul_pos_right hp
    have hz0 : 0 < z := Nat.pos_of_mul_pos_left hp
    apply mem_image.mpr
    refine ⟨z, mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hq).mpr ?_⟩, by omega⟩
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ multiples.card := card_le_card hsub
    _ ≤ (Icc 1 (X / q)).card := card_image_le
    _ = _ := by simp [Nat.card_Icc]

lemma square_window_count {X : ℕ} (F : ℕ → ℕ → Finset ℕ)
    (hF : ∀ i q, (F i q).card ≤ X / q) (w B : ℕ) (hB : 0 < B) :
    ((range w).biUnion (fun i =>
      (range X).biUnion (fun j => F i ((B + j + 1) ^ 2)))).card ≤ w * (X / B) := by
  apply (card_biUnion_le_card_mul _ _ (X / B) ?_).trans_eq (by rw [card_range])
  intro i hi
  calc
    _ ≤ ∑ j ∈ range X, (F i ((B + j + 1) ^ 2)).card := card_biUnion_le
    _ ≤ ∑ j ∈ range X, X / (B + j + 1) ^ 2 := sum_le_sum (fun j _ => hF _ _)
    _ ≤ X / B := (Nat.le_add_right _ _).trans (square_quotient_tail X B X hB)

/- Fixed-prime deficits are negligible by the maximal-digit count. Above a fixed
B every repeated prime gives a square divisor of a window term. Their union
has at most (k+1) times X/B endpoints below X. -/
set_option maxHeartbeats 4000000 in
lemma multiplicity_sparse : H2 := by
  classical
  let Rare (P : ℕ → Prop) : Prop :=
    ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter P).card ≤ N
  have rare_iff (P : ℕ → Prop) [DecidablePred P] :
      Rare P ↔ ∀ C : ℕ, ∃ L : ℕ, ∀ N ≥ L, C * ((range N).filter P).card ≤ N := by
    unfold Rare
    constructor <;> intro h C <;> obtain ⟨L,hL⟩ := h C <;> refine ⟨L, ?_⟩ <;> intro N hN
    · have z := hL N hN
      rw [filter_congr_decidable (range N) P (fun n => Classical.propDecidable (P n))] at z
      exact z
    · rw [filter_congr_decidable (range N) P (fun n => Classical.propDecidable (P n))]
      exact hL N hN


  have rareCarries {p : ℕ} (hp : p.Prime) (T : ℕ) :
      Rare (fun n : ℕ => n.centralBinom.factorization p < T) := by
    classical
    let Omits (q j n : ℕ) : Prop := ∀ i < j, n / q^i % q ≠ q-1

    have omitting_count {q : ℕ} (hq : 2 ≤ q) (j d : ℕ) :
        ((range (d*q^j)).filter (Omits q j)).card ≤ d*(q-1)^j := by
      induction j with
      | zero => simpa only [pow_zero, Nat.mul_one, card_range] using card_filter_le (range d) (Omits q 0)
      | succ j ih =>
        let prev := (range (d*q^j)).filter (Omits q j)
        have bound : ((range (d*q^(j+1))).filter (Omits q (j+1))).card ≤
            (prev ×ˢ range (q-1)).card := by
          apply card_le_card_of_injOn (fun n : ℕ => (n/q, n%q))
          · intro n hn
            obtain ⟨hr, missing⟩ := mem_filter.mp hn
            have nlt := mem_range.mp hr
            refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
            · apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
              simpa only [pow_succ, Nat.mul_assoc] using nlt
            · intro i hi
              simpa only [Nat.div_div_eq_div_mul, pow_succ', Nat.mul_comm q (q^i)] using
                (missing (i+1) (by omega))
            · have h := missing 0 (by omega)
              simp only [pow_zero, Nat.div_one] at h
              have := Nat.mod_lt n (show 0 < q by omega)
              change n%q < q-1
              omega
          · intro a _ b _ eq
            have e₁ : a/q=b/q := congrArg Prod.fst eq
            have e₂ : a%q=b%q := congrArg Prod.snd eq
            rw [← Nat.mod_add_div a q, e₁, e₂, Nat.mod_add_div]
        rw [card_product, card_range] at bound
        exact bound.trans (by simpa only [pow_succ, Nat.mul_assoc] using Nat.mul_le_mul_right (q-1) ih)

    have few_carries {p : ℕ} (hp : p.Prime) (T : ℕ) :
        Rare (fun n => n.centralBinom.factorization p < T) := by
      apply (rare_iff _).mpr
      intro C
      by_cases ht : T=0
      · subst T
        exact ⟨0, by simp⟩
      let q := p^T
      have hq : 2 ≤ q := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
        exact hp.two_le.trans (by simpa [q, pow_succ] using Nat.le_mul_of_pos_left p (Nat.pow_pos (n:=k) hp.pos))
      let j := 2*C*(q-1)+1
      have ratio : 2*C*(q-1)^j ≤ q^j := by
        have h := power_gain (q-1) (2*C*(q-1))
        rw [show q-1+1=q by omega] at h
        change 2*C*(q-1)^((2*C*(q-1))+1) ≤ _
        rw [pow_succ]
        have hh : 2*C*((q-1)^(2*C*(q-1))*(q-1)) =
            (2*C*(q-1))*(q-1)^(2*C*(q-1)) := by ring
        rw [hh]
        dsimp [j]
        rw [Nat.add_mul (2*C*(q-1)) 1, one_mul] at h
        omega
      refine ⟨q^j, ?_⟩
      intro N hN
      let d := N/q^j + 1
      have pos : 0 < q^j := Nat.pow_pos (by omega)
      have lim : N < d*q^j := by
        have h := Nat.mod_lt N pos
        have e := Nat.mod_add_div N (q^j)
        dsimp [d]
        rw [Nat.add_mul, one_mul, Nat.mul_comm (N / q^j)]
        omega
      have incl : (range N).filter (fun n => n.centralBinom.factorization p < T) ⊆
          (range (d*q^j)).filter (Omits q j) := by
        intro n hn
        obtain ⟨mem, low⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp mem).trans lim),
          fun i _ hi => (Nat.not_le_of_gt low) (maximal_block (T:=T) (j:=i) hp hi)⟩
      have count := (card_le_card incl).trans (omitting_count hq j d)
      have twice := Nat.mul_le_mul_left (2*C) count
      have scale : 2*C*(d*(q-1)^j) ≤ d*q^j := by
        simpa only [Nat.mul_left_comm, Nat.mul_assoc] using Nat.mul_le_mul_left d ratio
      have dd : d*q^j ≤ N+q^j := by
        dsimp [d]
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self N (q^j)) _
      have tot := twice.trans (scale.trans dd)
      rw [Nat.mul_assoc] at tot
      exact Nat.le_of_mul_le_mul_left (tot.trans (show N+q^j ≤ 2*N by omega)) (by decide : 0 < 2)

    exact few_carries hp T

  have rare_or {P Q : ℕ → Prop} (hp : Rare P) (hq : Rare Q) : Rare (fun n => P n ∨ Q n) := by
    classical
    apply (rare_iff _).mpr
    intro C
    obtain ⟨L₁,h₁⟩ := (rare_iff _).mp hp (2*C)
    obtain ⟨L₂,h₂⟩ := (rare_iff _).mp hq (2*C)
    refine ⟨max L₁ L₂, ?_⟩
    intro N hN
    apply double_bound _ (h₁ N ((le_max_left ..).trans hN)) (h₂ N ((le_max_right ..).trans hN))
    apply (card_le_card ?_).trans (card_union_le ((range N).filter P) ((range N).filter Q))
    intro n hn
    obtain ⟨hr, h | h⟩ := mem_filter.mp hn
    · exact mem_union_left _ (mem_filter.mpr ⟨hr,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,h⟩)

  have rare_mono {P Q : ℕ → Prop} (hq : Rare Q) (incl : ∀ n, P n → Q n) : Rare P := by
    classical
    apply (rare_iff _).mpr
    intro C
    obtain ⟨L,bound⟩ := (rare_iff _).mp hq C
    refine ⟨L,fun N h => (Nat.mul_le_mul_left C (card_le_card ?_)).trans (bound N h)⟩
    intro n hn
    obtain ⟨hr,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hr,incl n hp⟩

  have rareDeficit {p : ℕ} (hp : p.Prime) (i : ℕ) :
      Rare (fun n : ℕ => n.centralBinom.factorization p < (n-i).factorization p) := by
    classical
    apply (rare_iff _).mpr
    intro C
    let T := 2*C+1
    have hq : 2*C ≤ p^T := by
      have g := Nat.lt_pow_self hp.one_lt (n:=T)
      omega
    let q := p^T
    obtain ⟨L,hL⟩ := (rare_iff _).mp (rareCarries hp T) (2*C)
    refine ⟨L,fun N hN => ?_⟩
    let low := (range N).filter fun n => n.centralBinom.factorization p < T
    let high := (range N).filter fun n => i<n ∧ q ∣ n-i
    have cardBound : ((range N).filter fun n : ℕ =>
        n.centralBinom.factorization p < (n-i).factorization p).card ≤ low.card + high.card := by
      apply (card_le_card ?_).trans (card_union_le low high)
      intro n hn
      obtain ⟨ltN,hdef⟩ := mem_filter.mp hn
      by_cases h : n.centralBinom.factorization p < T
      · exact mem_union_left _ (mem_filter.mpr ⟨ltN,h⟩)
      · have hi : i<n := by
          by_contra! hle
          simp [Nat.sub_eq_zero_of_le hle] at hdef
        have hz : n-i ≠ 0 := by omega
        exact mem_union_right _ (mem_filter.mpr ⟨ltN,hi,(hp.pow_dvd_iff_le_factorization hz).mpr (by omega)⟩)
    apply double_bound cardBound (hL N hN)
    calc 2*C*high.card ≤ 2*C*(N/q) := Nat.mul_le_mul_left _ (shifted_multiples_bound N i q)
         _ ≤ q*(N/q) := Nat.mul_le_mul_right _ hq
         _ ≤ N := by simpa [Nat.mul_comm] using Nat.div_mul_le_self N q

  have rareFinite (s : Finset ℕ) (P : ℕ → ℕ → Prop) (hs : ∀ a ∈ s, Rare (P a)) :
      Rare (fun n => ∃ a ∈ s, P a n) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      apply (rare_iff _).mpr
      exact fun _ => ⟨0,by simp⟩
    | @insert a s fresh ih =>
      apply rare_mono (rare_or (hs a (mem_insert_self ..))
        (ih (fun i hi => hs i (mem_insert_of_mem hi))))
      intro n h
      simpa [exists_or] using h

  have finiteExceptions (m B : ℕ) :
      Rare (fun n : ℕ => ∃ p ∈ Nat.primesLE B, m < p ∧
        ∃ i ∈ range m, n.centralBinom.factorization p < (n-i).factorization p) := by
    apply rare_mono (rareFinite (Nat.primesLE B) (fun p n =>
        ∃ i ∈ range m, n.centralBinom.factorization p < (n-i).factorization p)
        (fun p hp => rareFinite (range m) _ (fun i _ => rareDeficit (Nat.mem_primesLE.mp hp).2 i)))
    rintro n ⟨p,hp,_,h⟩
    exact ⟨p,hp,h⟩
  let repeatedDeficit (k n : ℕ) : Prop :=
    ∃ p : ℕ, p.Prime ∧ k+1 < p ∧ ∃ i ≤ k, p^2 ∣ n-i ∧
      n.centralBinom.factorization p < (n-i).factorization p

  have repeatedSparse (k : ℕ) : Rare (repeatedDeficit k) := by
    classical
    apply (rare_iff _).mpr
    intro C
    let w := k+1
    let B := (2*C+1)*w
    have wpos : 0 < w := Nat.succ_pos _
    have bpos : 0 < B := Nat.mul_pos (by omega) wpos
    obtain ⟨L,low⟩ := (rare_iff _).mp (finiteExceptions w B) (2*C)
    refine ⟨L,fun X hX => ?_⟩
    let small := (range X).filter fun n : ℕ =>
      ∃ p ∈ Nat.primesLE B, w<p ∧ ∃ i ∈ range w,
        n.centralBinom.factorization p < (n-i).factorization p
    let F (i q : ℕ) := (range X).filter fun n => i<n ∧ q ∣ n-i
    let far := (range w).biUnion fun i => (range X).biUnion fun j => F i ((B+j+1)^2)
    have incl : (range X).filter (repeatedDeficit k) ⊆ small ∪ far := by
      intro n hn
      obtain ⟨hr,p,hp,hwp,i,hi,sq,gap⟩ := mem_filter.mp hn
      have hin : i<n := by by_contra! h; simp [Nat.sub_eq_zero_of_le h] at gap
      have hwin : i ∈ range w := mem_range.mpr (by dsimp [w]; omega)
      by_cases hb : p ≤ B
      · exact mem_union_left _ (mem_filter.mpr ⟨hr,p,Nat.mem_primesLE.mpr ⟨hb,hp⟩,hwp,i,hwin,gap⟩)
      · have divisor : p ∣ n-i := (dvd_pow_self p (by decide : 2≠0)).trans sq
        have pbound := Nat.le_of_dvd (Nat.sub_pos_of_lt hin) divisor
        have nx := mem_range.mp hr
        have hj : p-B-1 ∈ range X := mem_range.mpr (by omega)
        have rep : B+(p-B-1)+1=p := by omega
        refine mem_union_right _ (mem_biUnion.mpr ⟨i,hwin,mem_biUnion.mpr ⟨p-B-1,hj,?_⟩⟩)
        exact mem_filter.mpr ⟨hr,hin,by simpa [rep] using sq⟩
    have hfar : far.card ≤ w*(X/B) :=
      square_window_count F (fun i q => shifted_multiples_bound X i q) w B bpos
    have coeff : 2*C*w ≤ B := Nat.mul_le_mul_right w (by omega)
    apply double_bound ((card_le_card incl).trans (card_union_le small far)) (low X hX)
    calc 2*C*far.card ≤ 2*C*(w*(X/B)) := Nat.mul_le_mul_left _ hfar
         _ = (2*C*w)*(X/B) := by ring
         _ ≤ B*(X/B) := Nat.mul_le_mul_right _ coeff
         _ ≤ X := by simpa [Nat.mul_comm] using Nat.div_mul_le_self X B
  intro k C
  obtain ⟨L,bound⟩ := (rare_iff _).mp (repeatedSparse k) C
  refine ⟨L,?_⟩
  intro X hX E sub all
  have incl : E ⊆ (range X).filter (repeatedDeficit k) :=
    fun n hn => mem_filter.mpr ⟨sub hn,all n hn⟩
  exact (Nat.mul_le_mul_left C (card_le_card incl)).trans (bound X hX)

lemma carry_valuation {p n : ℕ} (hp : p.Prime) :
    n.centralBinom.factorization p =
      ((Icc 1 (Nat.log p (2*n))).filter fun j => p^j ≤ 2*(n%p^j)).card := by
  have e : Ico 1 (Nat.log p (n+n)+1) = Icc 1 (Nat.log p (n+n)) := by
    ext i
    simp only [mem_Ico, mem_Icc]
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n+n))), e]
  simp [two_mul]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1.H2 := by
  classical
  intro radical sparse k hk
  let m := k+1
  let A := m.factorial
  let endpoint (t : ℕ) := A*(t+1)-1
  have hA : 0<A := Nat.factorial_pos m
  have length (t : ℕ) : m ≤ endpoint t := by
    have hfac := Nat.lt_factorial_self (by dsimp [m]; omega : 3 ≤ m)
    have hprod : A ≤ A*(t+1) := Nat.le_mul_of_pos_right A (Nat.succ_pos t)
    dsimp [endpoint,A] at *
    omega
  obtain ⟨C,_,many⟩ := radical k hk
  obtain ⟨L,bound⟩ := sparse k (C*A)
  obtain ⟨T,hT,G,hG,positive,localTests⟩ := many L
  have inject : Function.Injective endpoint := by
    intro x y e
    change A*(x+1)-1=A*(y+1)-1 at e
    have hx : 0<A*(x+1) := Nat.mul_pos hA (Nat.succ_pos x)
    have hy : 0<A*(y+1) := Nat.mul_pos hA (Nat.succ_pos y)
    have em : A*(x+1)=A*(y+1) := by omega
    have := Nat.eq_of_mul_eq_mul_left hA em
    omega
  have good : ∃ t ∈ G, ∀ p : ℕ, p.Prime → m < p → ∀ i ≤ k, p ∣ endpoint t-i →
      (endpoint t-i).factorization p ≤ (endpoint t).centralBinom.factorization p := by
    by_contra none
    let E := G.image endpoint
    have inside : E ⊆ range (A*T) := by
      intro n hn
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
      have high := Nat.mul_le_mul_left A (show t+1 ≤ T from mem_range.mp (hG ht))
      have nonzero : 0<A*(t+1) := Nat.mul_pos hA (Nat.succ_pos t)
      exact mem_range.mpr (by change A*(t+1)-1 < A*T; omega)
    have exceptional : ∀ n ∈ E, ∃ p : ℕ, p.Prime ∧ k+1 < p ∧ ∃ i ≤ k,
        p^2 ∣ n-i ∧ n.centralBinom.factorization p < (n-i).factorization p := by
      intro n hn
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
      have bad : ¬ ∀ p : ℕ, p.Prime → m < p → ∀ i ≤ k, p ∣ endpoint t-i →
          (endpoint t-i).factorization p ≤ (endpoint t).centralBinom.factorization p :=
        fun holds => none ⟨t,ht,holds⟩
      push Not at bad
      obtain ⟨p,hp,hmp,i,hi,hit,gap⟩ := bad
      have one := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero _)).mp
        ((localTests t ht).2 p hp hmp i hi hit)
      change 1 ≤ (endpoint t).centralBinom.factorization p at one
      have enough : 2 ≤ (endpoint t-i).factorization p := by omega
      have nz : endpoint t-i ≠ 0 := by have := length t; dsimp [m] at this; omega
      exact ⟨p,hp,hmp,i,hi,(hp.pow_dvd_iff_le_factorization nz).mpr enough,gap⟩
    have hbig : L ≤ A*T := hT.trans (Nat.le_mul_of_pos_left T hA)
    have few := bound (A*T) hbig E inside exceptional
    have card : E.card = G.card := card_image_of_injective _ inject
    rw [card] at few
    have contra : C*G.card ≤ T := Nat.le_of_mul_le_mul_left
      (show A*(C*G.card) ≤ A*T by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using few) hA
    omega
  obtain ⟨t,ht,allPrimes⟩ := good
  refine ⟨endpoint t,length t,⟨fun p => (endpoint t+1).factorization p,?_⟩,?_⟩
  · intro p hp hm
    refine ⟨Nat.ordProj_dvd _ _,?_⟩
    have h := (localTests t ht).1 p hp hm
    change ((endpoint t).descFactorial m).factorization p ≤ (endpoint t+1).factorization p at h
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorization_mul (Nat.factorial_ne_zero _)
      (Nat.choose_pos (length t)).ne', Finsupp.add_apply] at h
    exact h
  · intro p hp hm i hi hd
    rw [← carry_valuation hp]
    exact allPrimes p hp hm i hi hd

/-- Positive upper density of the admissible radical candidates alone suffices. -/
lemma radical_suffices : H1 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1.H2 :=
  fun h => main h multiplicity_sparse

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R2
