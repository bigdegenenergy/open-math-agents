import OMAStatements.S_mo_351055
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_351055

namespace OMA.P_mo_351055

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem cohSym {d : M → M} (D : M →+ M) (hd : ∀ x, D x = d x)
    {a b : M} (h : Cohomologous d a b) : Cohomologous d b a := by
  obtain ⟨w, hw⟩ := h
  exact ⟨-w, by rw [← hd, map_neg, hd, ← hw, neg_sub]⟩

theorem cohTrans {d : M → M} (D : M →+ M) (hd : ∀ x, D x = d x)
    {a b c : M} (h : Cohomologous d a b) (k : Cohomologous d b c) :
    Cohomologous d a c := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := k
  refine ⟨u + v, ?_⟩
  rw [← hd, map_add, hd, hd, ← hu, ← hv, sub_add_sub_cancel]

theorem mapClosed {d : M → M} {e : N → N} (F : M →+ N)
    (comm : ∀ x, e (F x) = F (d x)) {x : M} (hx : IsCocycle d x) :
    IsCocycle e (F x) := by
  show e (F x) = 0
  rw [comm, show d x = 0 from hx, map_zero]

theorem mapCoh {d : M → M} {e : N → N} (F : M →+ N)
    (comm : ∀ x, e (F x) = F (d x)) {x y : M} (h : Cohomologous d x y) :
    Cohomologous e (F x) (F y) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨F w, by rw [← map_sub, hw, comm]⟩

end OMA.P_mo_351055

open OMA.P_mo_351055

theorem OMA.solution : type_of% @OMA.S_mo_351055.main := by
  intro R ObA ObB _ HomA HomB _ _ _ _ m1A m2A m3A σA eA m1B m2B m3B σB eB
    F0 F1 F2 G0 G1 G2 Φ Ψ catA catB funF funG adj
  unfold IsAInfCat at catA catB
  unfold IsAInfFunctor at funF funG
  unfold IsAInfAdjunction at adj
  rcases catA with ⟨da, _, addL, addR, diff, invol, sign, assoc, z₁, z₂, z₃, ea, leftA, rightA⟩
  rcases catB with ⟨db, _, _, _, _, _, _, _, _, _, _, eb, leftB, rightB⟩
  rcases funF with ⟨af, cf, comp, fz₁, fz₂⟩
  rcases funG with ⟨ag, cg, _⟩
  rcases adj with ⟨ap, cp, aq, cq, invB, invA, preP, postP, preQ, postQ⟩
  let DA X Y := AddMonoidHom.mk' (m1A X Y) (da X Y)
  let DB X Y := AddMonoidHom.mk' (m1B X Y) (db X Y)
  let FF X Y := AddMonoidHom.mk' (F1 X Y) (af X Y)
  let GG X Y := AddMonoidHom.mk' (G1 X Y) (ag X Y)
  let P X Y := AddMonoidHom.mk' (Φ X Y) (ap X Y)
  let Q X Y := AddMonoidHom.mk' (Ψ X Y) (aq X Y)
  have symA {X Y} := @cohSym _ _ (m1A X Y) (DA X Y) (fun _ => rfl)
  have symB {X Y} := @cohSym _ _ (m1B X Y) (DB X Y) (fun _ => rfl)
  have transA {X Y} := @cohTrans _ _ (m1A X Y) (DA X Y) (fun _ => rfl)
  have transB {X Y} := @cohTrans _ _ (m1B X Y) (DB X Y) (fun _ => rfl)
  have closedF X Y {f} (hf : IsCocycle (m1A X Y) f) := mapClosed (FF X Y) (cf X Y) hf
  have closedG X Y {g} (hg : IsCocycle (m1B X Y) g) := mapClosed (GG X Y) (cg X Y) hg
  have unitClosed X := mapClosed (P X (F0 X)) (cp X (F0 X)) (eb (F0 X))
  have counitClosed Y := mapClosed (Q (G0 Y) Y) (cq (G0 Y) Y) (ea (G0 Y))
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro X Y Z g f hg hf
    show m1A X Z (m2A X Y Z g f) = 0
    let L := AddMonoidHom.mk' (fun v => m2A X Y Z v f) (fun a b => addL X Y Z a b f)
    let S := AddMonoidHom.mk' (m2A X Y Z (σA Y Z g)) (addR X Y Z (σA Y Z g))
    rw [diff, show m1A Y Z g = 0 from hg, show m1A X Y f = 0 from hf]
    change L 0 + S 0 = 0
    simp
  · intro X Y Z g g' f f' hg hf hgg hff
    obtain ⟨u, hu⟩ := hgg
    obtain ⟨v, hv⟩ := hff
    let L := AddMonoidHom.mk' (fun w => m2A X Y Z w f') (fun a b => addL X Y Z a b f')
    let S := AddMonoidHom.mk' (m2A X Y Z g) (addR X Y Z g)
    apply transA (b := m2A X Y Z g f')
    · refine ⟨m2A X Y Z (σA Y Z g) v, ?_⟩
      rw [diff, sign, show m1A Y Z g = 0 from hg, neg_zero]
      let K := AddMonoidHom.mk' (fun w => m2A X Y Z w v) (fun a b => addL X Y Z a b v)
      change S f - S f' = K 0 + m2A X Y Z (σA Y Z (σA Y Z g)) (m1A X Y v)
      rw [map_zero, zero_add, invol, ← hv]
      exact (map_sub S f f').symm
    · refine ⟨m2A X Y Z u f', ?_⟩
      rw [diff, show m1A X Y f' = 0 from hf]
      let K := AddMonoidHom.mk' (m2A X Y Z (σA Y Z u)) (addR X Y Z (σA Y Z u))
      change L g - L g' = L (m1A Y Z u) + K 0
      rw [map_zero, add_zero, ← hu, map_sub]
  · intro W X Y Z h g f hh hg hf
    refine ⟨m3A W X Y Z h g f, ?_⟩
    rw [assoc, show m1A Y Z h = 0 from hh, show m1A X Y g = 0 from hg,
      show m1A W X f = 0 from hf, z₁, z₂, z₃, add_zero, add_zero, add_zero]
  · exact fun X Y f hf => closedF X Y hf
  · exact fun X Y f f' h => mapCoh (FF X Y) (cf X Y) h
  · intro X Y Z g f hg hf
    refine ⟨F2 X Y Z g f, ?_⟩
    rw [comp, show m1A Y Z g = 0 from hg, show m1A X Y f = 0 from hf,
      fz₁, fz₂, add_zero, add_zero]
  dsimp only
  have reconstructP X Y u (hu : IsCocycle (m1B (F0 X) Y) u) :=
    transA (symA (mapCoh (P X Y) (cp X Y) (rightB (F0 X) Y u hu)))
      (postP X (F0 X) Y u (eB (F0 X)) hu (eb (F0 X)))
  have reconstructQ X Y v (hv : IsCocycle (m1A X (G0 Y)) v) :=
    transB (symB (mapCoh (Q X Y) (cq X Y) (leftA X (G0 Y) v hv)))
      (preQ X (G0 Y) Y v (eA (G0 Y)) hv (ea (G0 Y)))
  refine ⟨unitClosed, counitClosed, reconstructP, reconstructQ, ?_, ?_, ?_, ?_⟩
  · intro X X' f hf
    have hF := closedF X X' hf
    exact transA (symA (reconstructP X (F0 X') (F1 X X' f) hF))
      (transA (symA (mapCoh (P X (F0 X')) (cp X (F0 X'))
        (leftB (F0 X) (F0 X') (F1 X X' f) hF)))
        (preP X X' (F0 X') f (eB (F0 X')) hf (eb (F0 X'))))
  · intro Y Y' g hg
    have hG := closedG Y Y' hg
    exact transB (symB (postQ (G0 Y) Y Y' g (eA (G0 Y)) hg (ea (G0 Y))))
      (transB (mapCoh (Q (G0 Y) Y') (cq (G0 Y) Y')
        (rightA (G0 Y) (G0 Y') (G1 Y Y' g) hG))
        (reconstructQ (G0 Y) Y' (G1 Y Y' g) hG))
  · intro X
    exact transB (symB (reconstructQ X (F0 X) _ (unitClosed X)))
      (invB X (F0 X) (eB (F0 X)) (eb (F0 X)))
  · intro Y
    exact transA (symA (reconstructP (G0 Y) Y _ (counitClosed Y)))
      (invA (G0 Y) Y (eA (G0 Y)) (ea (G0 Y)))
