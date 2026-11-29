import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1
import Mathlib

/-!
# The short gaps between second-digit obstructions

Following @proxical (#53630), use the eighteen offsets of a single obstructing multiple as one interval. A one-variable density estimate and a separate positive estimate for gaps of length at most seventeen suffice. The proof sums the exact overlap and accounts for at most 34 endpoints at the two boundaries. The middle prime range was emphasized by @usjpin and @dongbei-vb.
-/
namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
open Finset

/-- The one-variable frequency of obstructing multiples stabilizes on dyadic intervals. -/
def H1 : Prop :=
    let B (k : ℕ) : Finset ℕ := (Ico (2^k-17) (2*2^k)).filter (fun m =>
      (m.primeFactors.filter (fun p => 34<p ∧ 2*m<p^3 ∧ 2*((m/p)%p)<p)).Nonempty)
    let f (k : ℕ) : ℚ := ((B k).card:ℚ)/(2:ℚ)^k
    ∀ε : ℚ,0<ε → ∃K : ℕ,∀i≥K,∀j≥K,f i≤f j+ε

/-- Short gaps between consecutive obstructing multiples save a positive fraction of the interval.
The scale used for the frequency and the scale used for the gap count may be chosen independently. -/
def H2 : Prop :=
    let B (k : ℕ) : Finset ℕ := (Ico (2^k-17) (2*2^k)).filter (fun m =>
      (m.primeFactors.filter (fun p => 34<p ∧ 2*m<p^3 ∧ 2*((m/p)%p)<p)).Nonempty)
    let f (k : ℕ) : ℚ := ((B k).card:ℚ)/(2:ℚ)^k
    let g (k : ℕ) : ℚ := (↑(∑b∈B k,(b+18-
      (insert (b+18) ((B k).filter (b<·))).min' (insert_nonempty ..))):ℚ)/(2:ℚ)^k
    ∃δ : ℚ,0<δ ∧ ∀L : ℕ,∃j≥L,∃k≥L,18*f j+δ≤1+g k

section
private def faults (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => 34<p ∧ 2*m<p^3 ∧ 2*((m/p)%p)<p)

private def events (n : ℕ) : Finset (ℕ×ℕ) :=
  (range 18).biUnion (fun i => (faults (n-i)).image (fun p => (i,p)))

private theorem event_iff {n i p : ℕ} : (i,p)∈events n ↔ i<18 ∧ p∈faults (n-i) := by
  simp [events]

private theorem clear_iff {n : ℕ} : events n=∅ ↔ ∀i<18,∀p∈(n-i).primeFactors,34<p → 2*(n-i)<p^3 →
    p≤2*(((n-i)/p)%p) := by
  constructor
  · intro no i hi p hp large cube
    by_contra! fail
    have m:=(event_iff (n:=n)).mpr ⟨hi,mem_filter.mpr ⟨hp,large,cube,fail⟩⟩
    simp [no] at m
  · intro good
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨i,p⟩ m
    obtain ⟨hi,hm⟩:=event_iff.mp m
    obtain ⟨hp,h,c,f⟩:=mem_filter.mp hm
    exact f.not_ge (good i hi p hp h c)

private def window (X : ℕ) := Ico X (2*X)
private def survivors (X : ℕ) := (window X).filter (fun n => events n=∅)

private def good (N : ℕ) := (range N).filter (fun n => 18≤n ∧ events n=∅)
private abbrev Target := OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1
private theorem target_eq : Target ↔ ∃C : ℕ,∀L : ℕ,∃N≥L,N<C*(good N).card := by
  simp only [Target,OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1,good,clear_iff]
private theorem step (x : ℕ) : (good (2*x)).card≤(good x).card+(survivors x).card := by
  apply (card_le_card (t:=good x∪survivors x) ?_).trans (card_union_le _ _)
  intro n h
  obtain ⟨m,le,ok⟩:=mem_filter.mp h
  by_cases sm : n<x
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr sm,le,ok⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp m⟩,ok⟩)

private theorem block_iff : Target ↔ ∃C : ℕ,∀L : ℕ,∃k≥L,2^k<C*(survivors (2^k)).card := by
  rw [target_eq]
  constructor
  · rintro ⟨C,h⟩
    refine ⟨4*C,?_⟩
    intro L
    by_contra! no
    have inc (j : ℕ) : 4*C*(good (2^(L+j))).card≤4*C*(good (2^L)).card+2^(L+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have b:=no (L+j) (by omega)
        have h:=Nat.mul_le_mul_left (4*C) (step (2^(L+j)))
        rw [Nat.mul_add] at h
        rw [show L+(j+1)=L+j+1 by omega,pow_succ'] <;> omega
    obtain ⟨N,large,dense⟩:=h (4*C*(good (2^L)).card+2^L+1)
    let e:=Nat.log 2 N
    have np : N≠0 := by intro zero;subst N;simp at large
    have low : 2^e≤N := Nat.pow_log_le_self 2 np
    have high : N<2^(e+1) := Nat.lt_pow_succ_log_self (by decide) N
    have le : L≤e+1 := by
      by_contra! bad
      have gs:=Nat.pow_le_pow_right (by decide : 0<2) bad.le
      omega
    have endp:=inc (e+1-L)
    rw [Nat.add_sub_of_le le] at endp
    have inclusion : good N ⊆ good (2^(e+1)) := filter_subset_filter _ (range_mono high.le)
    have sz:=Nat.mul_le_mul_left (4*C) (card_le_card inclusion)
    have cap:=Nat.mul_le_mul_left 2 low
    have pow : (2:ℕ)^(e+1)=2*2^e := pow_succ' ..
    have budget : 4*C*(good (2^L)).card≤N := (Nat.le_add_right _ (2^L)).trans ((Nat.le_succ _).trans large)
    have finalBound:= (sz.trans endp).trans (Nat.add_le_add budget (show 2^(e+1)≤2*N from pow ▸ cap))
    rw [Nat.mul_assoc 4 C (good N).card] at finalBound
    omega
  · rintro ⟨C,h⟩
    refine ⟨2*C,?_⟩
    intro L
    obtain ⟨k,kl,hit⟩:=h (L+18)
    have big : k<2^k := Nat.lt_two_pow_self
    have sub : survivors (2^k)⊆good (2*2^k) := by
      intro n hn
      obtain ⟨mem,ok⟩:=mem_filter.mp hn
      obtain ⟨l,u⟩:=mem_Ico.mp mem
      exact mem_filter.mpr ⟨mem_range.mpr u,by omega,ok⟩
    refine ⟨2*2^k,by omega,?_⟩
    have le:=Nat.mul_le_mul_left C (card_le_card sub)
    rw [Nat.mul_assoc];omega

private def cover (B : Finset ℕ) := B.biUnion (fun b => Ico b (b+18))
private def nextSet (B : Finset ℕ) (b : ℕ) := insert (b+18) (B.filter (b<·))
private def nextBase (B : Finset ℕ) (b : ℕ) := (nextSet B b).min' (insert_nonempty ..)
private def rebate (B : Finset ℕ) := ∑b∈B,(b+18-nextBase B b)
private def baseSet (X : ℕ) := (Ico (X-17) (2*X)).filter (fun b => (faults b).Nonempty)

private theorem next_bounds (B : Finset ℕ) (b : ℕ) : b<nextBase B b ∧ nextBase B b≤b+18 := by
  constructor
  · have m : nextBase B b∈nextSet B b := min'_mem .. 
    rcases mem_insert.mp m with eq|h
    · omega
    · exact (mem_filter.mp h).2
  · exact min'_le _ _ (mem_insert_self ..)

private theorem before_next {B : Finset ℕ} {b c : ℕ} (m : c∈B) (gt : b<c) : nextBase B b≤c :=
  min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨m,gt⟩))

private theorem partition_cover (B : Finset ℕ) : cover B=B.biUnion (fun b => Ico b (nextBase B b)) := by
  ext n
  constructor
  · intro m
    obtain ⟨a,ma,h⟩:=mem_biUnion.mp m
    obtain ⟨an,na⟩:=mem_Ico.mp h
    let C:=B.filter (·≤n)
    have non : C.Nonempty := ⟨a,mem_filter.mpr ⟨ma,an⟩⟩
    let b:=C.max' non
    have bm : b∈C:=max'_mem .. 
    obtain ⟨mb,bn⟩:=mem_filter.mp bm
    have ab : a≤b:=le_max' _ _ (mem_filter.mpr ⟨ma,an⟩)
    refine mem_biUnion.mpr ⟨b,mb,mem_Ico.mpr ⟨bn,?_⟩⟩
    have mm : nextBase B b∈nextSet B b:=min'_mem .. 
    rcases mem_insert.mp mm with eq|h
    · omega
    · obtain ⟨mt,bt⟩:=mem_filter.mp h
      by_contra! small
      exact bt.not_ge (le_max' C _ (mem_filter.mpr ⟨mt,small⟩))
  · intro h
    obtain ⟨b,mb,hn⟩:=mem_biUnion.mp h
    obtain ⟨bn,nb⟩:=mem_Ico.mp hn
    exact mem_biUnion.mpr ⟨b,mb,mem_Ico.mpr ⟨bn,nb.trans_le (next_bounds B b).2⟩⟩

private theorem short_gap_identity (B : Finset ℕ) : (cover B).card+rebate B=18*B.card := by
  have disj : (↑B : Set ℕ).PairwiseDisjoint (fun b => Ico b (nextBase B b)) := by
    intro b mb c mc ne
    apply Finset.disjoint_left.mpr
    intro n hn hc
    obtain ⟨l,h⟩:=mem_Ico.mp hn
    obtain ⟨j,t⟩:=mem_Ico.mp hc
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact h.not_ge ((before_next mc lt).trans j)
    · exact t.not_ge ((before_next mb gt).trans l)
  rw [partition_cover,card_biUnion disj,rebate,←sum_add_distrib]
  calc
    _=∑_b∈B,18 := sum_congr rfl (fun b _ => by rw [Nat.card_Ico];have:=next_bounds B b;omega)
    _=_ := by simp [Nat.mul_comm]

private theorem covered_iff {X n : ℕ} (scale : 34≤X) (hn : n∈window X) :
    n∈cover (baseSet X) ↔ (events n).Nonempty := by
  obtain ⟨lo,hi⟩:=mem_Ico.mp hn
  constructor
  · intro h
    obtain ⟨b,mb,hb⟩:=mem_biUnion.mp h
    obtain ⟨bn,nb⟩:=mem_Ico.mp hb
    obtain ⟨p,mp⟩:=(mem_filter.mp mb).2
    exact ⟨(n-b,p),event_iff.mpr ⟨by omega,by simpa [show n-(n-b)=b by omega] using mp⟩⟩
  · rintro ⟨⟨i,p⟩,m⟩
    obtain ⟨i18,hp⟩:=event_iff.mp m
    exact mem_biUnion.mpr ⟨n-i,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,⟨p,hp⟩⟩,mem_Ico.mpr ⟨by omega,by omega⟩⟩

private theorem block_gaps {X : ℕ} (scale : 34≤X) :
    let B:=baseSet X
    X+rebate B≤(survivors X).card+18*B.card ∧
      (survivors X).card+18*B.card≤X+rebate B+34 := by
  let B:=baseSet X
  let U:=window X
  let V:=cover B
  have clear : survivors X=U\V := by
    ext n
    rw [show survivors X=U.filter (fun n => events n=∅) from rfl,mem_filter] 
    simp only [mem_sdiff]
    exact and_congr_right (fun hu => by rw [covered_iff scale hu,not_nonempty_iff_eq_empty])
  have parts : (survivors X).card+(U∩V).card=X := by
    rw [clear,card_sdiff_add_card_inter]
    dsimp [U,window];rw [Nat.card_Ico];omega
  have vdecomp := card_sdiff_add_card_inter V U
  have shores : V\U ⊆ Ico (X-17) X ∪ Ico (2*X) (2*X+17) := by
    intro n h
    obtain ⟨mv,nu⟩:=mem_sdiff.mp h
    obtain ⟨b,mb,hb⟩:=mem_biUnion.mp mv
    obtain ⟨l,t⟩:=mem_Ico.mp (mem_filter.mp mb).1
    obtain ⟨bn,nb⟩:=mem_Ico.mp hb
    change n∉Ico X (2*X) at nu
    simp only [mem_Ico,mem_union] at nu ⊢
    omega
  have shore:=(card_le_card shores).trans (card_union_le _ _)
  simp only [Nat.card_Ico] at shore
  rw [inter_comm V U] at vdecomp
  have exactCount:=short_gap_identity B
  change V.card+rebate B=18*B.card at exactCount
  change X+rebate B≤(survivors X).card+18*B.card ∧ (survivors X).card+18*B.card≤X+rebate B+34
  omega

private def baseRate (k : ℕ) : ℚ := ((baseSet (2^k)).card:ℚ)/(2:ℚ)^k
private def gapRate (k : ℕ) : ℚ := (rebate (baseSet (2^k)):ℚ)/(2:ℚ)^k
private def liveRate (k : ℕ) : ℚ := ((survivors (2^k)).card:ℚ)/(2:ℚ)^k

private theorem normalized {k : ℕ} (big : 34≤2^k) :
    1+gapRate k≤liveRate k+18*baseRate k ∧
      liveRate k+18*baseRate k≤1+gapRate k+34/(2:ℚ)^k := by
  obtain ⟨l,h⟩:=block_gaps big
  have l' : (2:ℚ)^k+rebate (baseSet (2^k))≤(survivors (2^k)).card+18*((baseSet (2^k)).card:ℚ) := by exact_mod_cast l
  have h' : ((survivors (2^k)).card:ℚ)+18*((baseSet (2^k)).card:ℚ)≤(2:ℚ)^k+rebate (baseSet (2^k))+34 := by exact_mod_cast h
  unfold gapRate liveRate baseRate
  constructor <;> field_simp <;> linarith

private def baseCauchy : Prop := ∀ε : ℚ,0<ε → ∃K : ℕ,∀i≥K,∀j≥K,baseRate i≤baseRate j+ε
private def gapSurplus : Prop := ∃δ : ℚ,0<δ ∧ ∀L : ℕ,∃j≥L,∃k≥L,18*baseRate j+δ≤1+gapRate k

private theorem of_gap (stability : baseCauchy) (gain : gapSurplus) : Target := by
  obtain ⟨δ,pos,cof⟩:=gain
  obtain ⟨K,osc⟩:=stability (δ/36) (by positivity)
  obtain ⟨C,great⟩:=exists_nat_gt (2/δ)
  apply block_iff.mpr
  refine ⟨C,?_⟩
  intro L
  obtain ⟨j,jl,k,kl,gap⟩:=cof (K+L+34)
  have big:=Nat.lt_two_pow_self (n:=k)
  have lo:=(normalized (k:=k) (by omega)).1
  have osc':=osc k (by omega) j (by omega)
  have h : δ/2≤liveRate k := by linarith
  have cg:=(div_lt_iff₀ pos).mp great
  have s : (1:ℚ)<C*liveRate k := by
    have m:=mul_le_mul_of_nonneg_left h (show 0≤(C:ℚ) by positivity)
    nlinarith only [cg,m]
  unfold liveRate at s
  rw [←mul_div_assoc] at s
  have fin:=(lt_div_iff₀ (by positivity)).mp s
  refine ⟨k,by omega,?_⟩
  simp only [one_mul] at fin
  exact_mod_cast fin

end

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1.H1 := of_gap
end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R1_H1_R1
