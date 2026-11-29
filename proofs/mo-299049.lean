import OMAStatements.S_mo_299049
import Mathlib

-- Credit: @RoaringRagnar
-- Adapted from the Haight–Ruzsa construction as described by M. B. Nathanson, arXiv:1604.03015.
open Finset
namespace ThickTranslate

noncomputable def count {n : ℕ} {G : Type} (x : Fin n → G) : ℕ :=
  by classical exact (Finset.univ.image x).card

theorem count_le {n : ℕ} {G : Type} (x : Fin n → G) : count x ≤ n := by
  classical
  unfold count
  exact Finset.card_image_le.trans (by simp)

theorem count_pos {n : ℕ} {G : Type} (x : Fin n → G) (hn : 0 < n) : 0 < count x := by
  classical
  unfold count
  exact Finset.card_pos.mpr ⟨x ⟨0,hn⟩, Finset.mem_image_of_mem x (mem_univ _)⟩

theorem count_proj {n : ℕ} {G H : Type} (f : G → H) (x : Fin n → G) :
    count (f ∘ x) ≤ count x := by
  classical
  unfold count
  rw [← Finset.image_image]
  exact Finset.card_image_le

theorem eq_of_count {n : ℕ} {G H : Type} (f : G → H) (x : Fin n → G)
    (h : count x ≤ count (f ∘ x)) {i j : Fin n} (he : f (x i) = f (x j)) : x i = x j := by
  classical
  have hx := le_antisymm (count_proj f x) h
  unfold count at hx
  rw [← Finset.image_image] at hx
  exact Finset.injOn_of_card_image_eq hx (Finset.mem_image_of_mem x (mem_univ i))
    (Finset.mem_image_of_mem x (mem_univ j)) he

noncomputable def adjust {n m p : ℕ} {H : Type} [DecidableEq H] (q : Fin n → H)
    (a : Fin n → Fin m) (h : H) (y : Fin m → ZMod p) [Fact p.Prime] : ZMod p :=
  let I := Finset.univ.filter (fun j => q j = h)
  1 - (∑ j ∈ I, y (a j)) / (I.card : ZMod p)

theorem cancellation {n m p : ℕ} [Fact p.Prime] (hp : n < p) {H : Type} [DecidableEq H]
    (q : Fin n → H) (a : Fin n → Fin m) (v : Fin n → Fin m → ZMod p)
    (hc : ∀ i j, q i = q j → v i = v j) :
    ∑ i, (adjust q a (q i) (v i) + v i (a i)) = (n : ZMod p) := by
  classical
  let S := Finset.univ.image q
  have hS : ∀ i ∈ (Finset.univ : Finset (Fin n)), q i ∈ S := fun i hi => mem_image_of_mem q hi
  have H0 (h : H) (hh : h ∈ S) :
      (∑ i ∈ Finset.univ.filter (fun i => q i=h), (adjust q a (q i) (v i)+v i (a i))) =
      ∑ _i ∈ Finset.univ.filter (fun i => q i=h), (1:ZMod p) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
    let I := Finset.univ.filter (fun i => q i=q j)
    have hne : I.Nonempty := ⟨j, by simp [I]⟩
    have hlt : I.card < p := lt_of_le_of_lt (by simpa [I] using
      (Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => q i=q j))) hp
    have hnz : (I.card : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Finset.card_pos.mpr hne) hlt
    change (∑ i ∈ I, _) = ∑ _i ∈ I, _
    calc
      _ = ∑ i ∈ I, ((1 - (∑ t ∈ I, v j (a t))/(I.card:ZMod p)) + v j (a i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have he := (Finset.mem_filter.mp hi).2
        rw [hc i j he, he]
        rfl
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring
  calc
    _ = ∑ h ∈ S, ∑ i ∈ Finset.univ.filter (fun i => q i = h), _ :=
      (Finset.sum_fiberwise_of_maps_to hS _).symm
    _ = ∑ h ∈ S, ∑ _i ∈ Finset.univ.filter (fun i => q i = h), (1:ZMod p) := Finset.sum_congr rfl H0
    _ = _ := by rw [Finset.sum_fiberwise_of_maps_to hS]; simp

abbrev Pattern (n m N : ℕ) := (Fin n → Fin m → ZMod N) × (Fin n → Fin m)

def total {n m K : ℕ} (F : (Fin m → ZMod K) → ZMod K)
    (x : Fin n → Fin m → ZMod K) (a : Fin n → Fin m) := ∑ i, (F (x i) + x i (a i))

def Safe (n m k K : ℕ) (F : (Fin m → ZMod K) → ZMod K) :=
  ∀ (x : Fin n → Fin m → ZMod K) (a : Fin n → Fin m), count x ≤ k → total F x a ≠ 0

def Protect {n m N : ℕ} (k K : ℕ) (D : Finset (Pattern n m N))
    (π : ZMod K →+ ZMod N) (F : (Fin m → ZMod K) → ZMod K) :=
  ∀ (x : Fin n → Fin m → ZMod K) (a : Fin n → Fin m), count x ≤ k+1 → total F x a = 0 →
    let q := fun i j => π (x i j)
    k < count q ∧ (q,a) ∉ D

theorem extend {n m N k : ℕ} (hn : 0<n) (hN : 0<N)
    (F₀ : (Fin m → ZMod N) → ZMod N) (h₀ : Safe n m k N F₀) (D : Finset (Pattern n m N)) :
    ∃ K, 0<K ∧ ∃ π : ZMod K →+ ZMod N, ∃ F, Protect k K D π F := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨N,hN,AddMonoidHom.id _,F₀,?_⟩
    intro x a _ h
    exact ⟨lt_of_not_ge (fun hk => h₀ x a hk h),by simp⟩
  | @insert P D _ ih =>
    obtain ⟨K,hK,π,F,hF⟩ := ih
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max K n + 1)
    have hkp : K < p := by omega
    have hnp : n < p := by omega
    letI : Fact p.Prime := ⟨hprime⟩
    let e := ZMod.chineseRemainder ((hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hK hkp)).symm)
    let l : ZMod (K*p) →+ ZMod K := (AddMonoidHom.fst _ _).comp e.toAddMonoidHom
    let r : ZMod (K*p) →+ ZMod p := (AddMonoidHom.snd _ _).comp e.toAddMonoidHom
    let π' := π.comp l
    let F' (u : Fin m → ZMod (K*p)) := e.symm (F (l ∘ u), adjust P.1 P.2 (π' ∘ u) (r ∘ u))
    have hl (u) : l (F' u) = F (l ∘ u) := congrArg Prod.fst (e.apply_symm_apply _)
    have hr (u) : r (F' u) = adjust P.1 P.2 (π' ∘ u) (r ∘ u) := congrArg Prod.snd (e.apply_symm_apply _)
    refine ⟨K*p,Nat.mul_pos hK hprime.pos,π',F',?_⟩
    intro x a hc ht
    let y := fun i => l ∘ x i
    let q := fun i => π' ∘ x i
    have hy : total F y a = 0 := by
      have he := congrArg l ht
      simpa only [total,y,Function.comp_apply,map_sum,map_add,hl,map_zero] using he
    have cy : count y ≤ count x := count_proj (fun u => l ∘ u) x
    obtain ⟨hq,hD⟩ := hF y a (cy.trans hc) hy
    change k < count q at hq
    change (q,a) ∉ D at hD
    refine ⟨hq,?_⟩
    intro hins
    rcases Finset.mem_insert.mp hins with heq | hd
    · change (q,a) = P at heq
      have hfiber (i j : Fin n) (he : q i=q j) : r ∘ x i = r ∘ x j := by
        have hx : x i = x j := eq_of_count (fun u => π' ∘ u) x (by change count x ≤ count q; omega) he
        rw [hx]
      have he := congrArg r ht
      simp only [total,map_sum,map_add,hr,map_zero] at he
      rw [← heq] at he
      have hsum := cancellation hnp q a (fun i => r ∘ x i) hfiber
      have hz : (n : ZMod p) = 0 := hsum.symm.trans he
      exact Nat.not_dvd_of_pos_of_lt hn hnp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    · exact hD hd

theorem stages (n m : ℕ) (hn : 0<n) (k : ℕ) :
    ∃ N, 0<N ∧ ∃ F, Safe n m k N F := by
  classical
  induction k with
  | zero =>
    refine ⟨1,by decide,fun _ => 0,?_⟩
    intro x a h
    exact False.elim (Nat.not_le_of_lt (count_pos x hn) h)
  | succ k ih =>
    obtain ⟨N,hN,F,hF⟩ := ih
    letI : NeZero N := ⟨hN.ne'⟩
    obtain ⟨K,hK,π,F',h'⟩ := extend hn hN F hF (Finset.univ : Finset (Pattern n m N))
    exact ⟨K,hK,F',fun x a hc he => (h' x a hc he).2 (Finset.mem_univ _)⟩

theorem answer (n m : ℕ) (hn : 0<n) (_hm : 0 < m) :
    ∃ N : ℕ, 0<N ∧ ∃ A : Set (ZMod N),
      OMA.S_mo_299049.nfoldSum N n A ≠ Set.univ ∧ OMA.S_mo_299049.Thick N m A := by
  classical
  obtain ⟨N,hN,F,hF⟩ := stages n m hn n
  let A : Set (ZMod N) := {z | ∃ (u : Fin m → ZMod N) (j : Fin m), z=F u + u j}
  refine ⟨N,hN,A,?_,?_⟩
  · intro hall
    have hz : (0 : ZMod N) ∈ OMA.S_mo_299049.nfoldSum N n A := hall.symm ▸ Set.mem_univ 0
    obtain ⟨v,hv,hz⟩ := hz
    change ∀ i, ∃ (u : Fin m → ZMod N) (j : Fin m), v i = F u + u j at hv
    choose u j he using hv
    have hcnt := count_le u
    apply hF u j hcnt
    simpa only [total,← he] using hz.symm
  · intro B hB
    let u : Fin m → ZMod N := fun i =>
      if hi : (i:ℕ) < B.card then (B.equivFin.symm ⟨i,hi⟩ : B) else 0
    refine ⟨F u,?_⟩
    intro b hb
    let j := B.equivFin ⟨b,hb⟩
    refine ⟨u,Fin.castLE hB j,?_⟩
    have hu : u (Fin.castLE hB j) = b := by
      simp [u,Fin.castLE,j,j.isLt]
    rw [hu]

end ThickTranslate

theorem OMA.solution : type_of% @OMA.S_mo_299049.main := ThickTranslate.answer
