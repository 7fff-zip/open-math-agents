import OMAStatements.S_mo_129414
import Mathlib

open OMA.S_mo_129414

private abbrev C4 := Multiplicative (ZMod 4)
private abbrev C2 := Multiplicative (ZMod 2)
private abbrev S3 := Equiv.Perm (Fin 3)
private def reduction : C4 →* C2 :=
  (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
private def projection : S3 × C4 →* C2 := reduction.comp (MonoidHom.snd S3 C4)

theorem OMA.solution : type_of% @OMA.S_mo_129414.main := by
  refine ⟨S3 × C4, C2, inferInstance, inferInstance, projection, ?_, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨v, hv⟩ := ZMod.castHom_surjective (by decide : 2 ∣ 4) (Multiplicative.toAdd g)
    refine ⟨(1, Multiplicative.ofAdd v), ?_⟩
    change Multiplicative.ofAdd ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) v) = g
    rw [hv]
    rfl
  · intro e
    refine ⟨(e.1, 1), ?_, ?_⟩
    · simp [projection, reduction]
    · intro n hn
      ext i <;> simp [mul_assoc]
  · intro h
    let a : S3 := Equiv.swap 0 1
    let b : S3 := Equiv.swap 1 2
    have ha : (a, (1 : C4)) ∈ projection.ker := by simp [projection, reduction]
    have hab := h (a, 1) ha (b, 1)
    have hh := congrArg (fun z : S3 × C4 => z.1 0) hab
    simp [a, b, Equiv.swap_apply_def] at hh
  · rintro ⟨s, hs⟩
    let g : C2 := Multiplicative.ofAdd 1
    have hg : g * g = 1 := by decide
    have heq : s g * s g = 1 := by rw [← map_mul, hg, map_one]
    have hr := hs g
    have hh : ∀ v : C4, v * v = 1 → reduction v ≠ g := by decide
    exact hh (s g).2 (congrArg Prod.snd heq) hr