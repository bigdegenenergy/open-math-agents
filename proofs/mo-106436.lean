import OMAStatements.S_mo_106436

open OMA.S_mo_106436

namespace OMA.P_mo_106436

universe u

def Good (M : CrossedModule.{u}) : Prop :=
  (∀ a b : M.G ⧸ M.d.range, a * b = b * a) ∧
  (∀ (q : M.G ⧸ M.d.range) (x : M.d.ker), pi1Act M q x = x)

lemma natural {A B : CrossedModule.{u}} (f : Hom A B)
    (q : A.G ⧸ A.d.range) (x : A.d.ker) :
    kerMap f (pi1Act A q x) = pi1Act B (cokerMap f q) (kerMap f x) := by
  refine QuotientGroup.induction_on q fun g => ?_
  apply Subtype.ext
  change f.toFunF (A.act x.val g) = B.act (f.toFunF x.val) (f.toFunG g)
  exact f.equivariant x.val g

lemma good_iff {A B : CrossedModule.{u}} (f : Hom A B) (hf : IsQuasiIso f) :
    Good A ↔ Good B := by
  obtain ⟨hk, hq⟩ := hf
  constructor
  · rintro ⟨hc, ht⟩
    constructor
    · intro a b
      obtain ⟨a', rfl⟩ := hq.2 a
      obtain ⟨b', rfl⟩ := hq.2 b
      rw [← map_mul, hc a' b', map_mul]
    · intro q x
      obtain ⟨q', rfl⟩ := hq.2 q
      obtain ⟨x', rfl⟩ := hk.2 x
      rw [← natural f, ht q' x']
  · rintro ⟨hc, ht⟩
    constructor
    · intro a b
      apply hq.1
      rw [map_mul, map_mul, hc]
    · intro q x
      apply hk.1
      rw [natural f, ht]

lemma good_center (M : CrossedModule.{u}) : Good (centerCrossedModule M) := by
  constructor
  · intro a b
    refine QuotientGroup.induction_on a fun g => ?_
    refine QuotientGroup.induction_on b fun h => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    congr 1
    apply Subtype.ext
    exact h.2.1 g.val
  · intro q x
    refine QuotientGroup.induction_on q fun g => ?_
    apply Subtype.ext
    rfl

lemma good_related {A B : CrossedModule.{u}} (h : QuasiIsoRelated A B) :
    Good A ↔ Good B := by
  unfold QuasiIsoRelated at h
  induction h with
  | rel a b hab =>
    obtain ⟨f, hf⟩ := hab
    exact good_iff f hf
  | refl a => rfl
  | symm a b hab ih => exact ih.symm
  | trans a b c hab hbc iha ihb => exact iha.trans ihb

end OMA.P_mo_106436

theorem OMA.solution : type_of% @OMA.S_mo_106436.main := by
  intro M₁ M₂ h h₂
  open OMA.P_mo_106436 in
  exact (good_related h).mpr ((good_iff (centerIncl M₂) h₂).mp (good_center M₂))
