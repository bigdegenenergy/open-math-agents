import OMAStatements.S_mo_377302
import Mathlib.Tactic

open OMA.S_mo_377302

namespace OMA.P_mo_377302

def numerator (x : Chart) (u v w : ℂ) : Numerator :=
  ⟨-u, w * (1 - x.val) + u - v * x.val, v * x.val⟩

lemma residues (x : Chart) (u v w t : ℂ) (h : u + v + w + t = 0) :
    HasResidues x (numerator x u v w) u v w t := by
  refine ⟨neg_neg u, rfl, ?_, ?_⟩
  · simp only [numerator, eval, one_pow, mul_one]
    ring
  · simp only [numerator, eval]
    linear_combination -(x.val * (x.val - 1)) * h

lemma unique_numerator {x : Chart} {p q : Numerator} {u v w t : ℂ}
    (hp : HasResidues x p u v w t) (hq : HasResidues x q u v w t) :
    p = q := by
  rcases p with ⟨pa, pb, pc⟩
  rcases q with ⟨qa, qb, qc⟩
  simp only [HasResidues, eval, one_pow, mul_one] at hp hq
  have ha : pa = qa := by linear_combination hq.1 - hp.1
  have hc : pc = qc := hp.2.1.trans hq.2.1.symm
  have hb : pb = qb := by
    linear_combination hp.2.2.1 - hq.2.2.1 - ha - hc
  simp only [ha, hb, hc]

lemma bijective_forget (u v w t : ℂ) (h : u + v + w + t = 0) :
    Function.Bijective (forget u v w t) := by
  constructor
  · rintro ⟨⟨x, p⟩, hp⟩ ⟨⟨y, q⟩, hq⟩ hxy
    change x = y at hxy
    subst y
    apply Subtype.ext
    exact congrArg (fun n => (x, n)) (unique_numerator hp hq)
  · intro x
    exact ⟨⟨(x, numerator x u v w), residues x u v w t h⟩, rfl⟩

end OMA.P_mo_377302

open OMA.P_mo_377302

theorem OMA.solution : type_of% @OMA.S_mo_377302.main := by
  have h₁ : (3 : ℂ) + (-1) + (-1) + (-1) = 0 := by norm_num
  have h₂ : (1 : ℂ) + 1 + (-1) + (-1) = 0 := by norm_num
  refine ⟨bijective_forget, bijective_forget _ _ _ _ h₁,
    bijective_forget _ _ _ _ h₂, ?_⟩
  intro x
  have hp := residues x 3 (-1) (-1) (-1) h₁
  have hq := residues x 1 1 (-1) (-1) h₂
  refine ⟨_, _, hp, hq, ?_⟩
  intro heq
  have h := hp.1
  rw [heq, hq.1] at h
  norm_num at h
