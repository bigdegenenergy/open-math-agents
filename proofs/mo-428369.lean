import OMAStatements.S_mo_428369

open OMA.S_mo_428369
open CategoryTheory CategoryTheory.Limits Simplicial SSet Opposite MonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace OMA.P_mo_428369

def X : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → Bool
  map f := ↾fun x i => x (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

def labels {Y : SSet.{0}} (v : Y _⦋0⦌ → Bool) : Y ⟶ X where
  app m := ↾fun y i => v (Y.map (SimplexCategory.const ⦋0⦌ m.unop i).op y)
  naturality m n f := by
    ext y
    funext i
    change v (Y.map (SimplexCategory.const ⦋0⦌ n.unop i).op (Y.map f y)) =
      v (Y.map (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i)).op y)
    rw [← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl

lemma eval_labels {Y : SSet.{0}} (v : Y _⦋0⦌ → Bool) (y : Y _⦋0⦌) :
    (labels v).app (op ⦋0⦌) y 0 = v y := by
  change v (Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y) = _
  simp [SimplexCategory.const_eq_id]

lemma ext_vertex {Y : SSet.{0}} {f g : Y ⟶ X}
    (h : ∀ y : Y _⦋0⦌, f.app (op ⦋0⦌) y 0 = g.app (op ⦋0⦌) y 0) : f = g := by
  ext m y
  funext i
  let j := (SimplexCategory.const ⦋0⦌ m.unop i).op
  have hf := ConcreteCategory.congr_hom (f.naturality j) y
  have hg := ConcreteCategory.congr_hom (g.naturality j) y
  change f.app (op ⦋0⦌) (Y.map j y) = fun k => f.app m y i at hf
  change g.app (op ⦋0⦌) (Y.map j y) = fun k => g.app m y i at hg
  have he := h (Y.map j y)
  rw [hf, hg] at he
  exact he

lemma extend_map {A B : SSet.{0}} (i : A ⟶ B) [Mono i] (f : A ⟶ X) :
    ∃ g : B ⟶ X, i ≫ g = f := by
  classical
  have hi : Function.Injective (i.app (op ⦋0⦌)) :=
    (CategoryTheory.mono_iff_injective _).mp inferInstance
  let v := fun y : A _⦋0⦌ => f.app (op ⦋0⦌) y 0
  let w := Function.extend (i.app (op ⦋0⦌)) v (fun _ => false)
  refine ⟨labels w, ext_vertex fun y => ?_⟩
  change (labels w).app (op ⦋0⦌) (i.app (op ⦋0⦌) y) 0 = v y
  rw [eval_labels]
  exact hi.extend_apply v (fun _ => false) y

lemma kanX : KanComplex X := by
  change Fibration (terminal.from X)
  rw [fibration_iff]
  intro A B i hi
  haveI : Mono i := J_le_monomorphisms i hi
  refine ⟨fun {t b} sq => ?_⟩
  obtain ⟨g, hg⟩ := extend_map i t
  exact ⟨⟨{ l := g, fac_left := hg, fac_right := by subsingleton }⟩⟩

lemma contract (c : Bool) :
    Nonempty (Homotopy (SSet.const (X := X) (Y := X) (fun _ => c)) (𝟙 X)) := by
  let v : (X ⊗ Δ[1]) _⦋0⦌ → Bool := fun y =>
    if y.2 0 = 0 then c else y.1 0
  refine ⟨{ h := labels v, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · apply ext_vertex
    intro y
    change (labels v).app (op ⦋0⦌) (ι₀.app (op ⦋0⦌) y) 0 = c
    rw [eval_labels]
    rfl
  · apply ext_vertex
    intro y
    change (labels v).app (op ⦋0⦌) (ι₁.app (op ⦋0⦌) y) 0 = y 0
    rw [eval_labels]
    rfl
  · ext m y
    exact y.1.2.elim

end OMA.P_mo_428369

open OMA.P_mo_428369

theorem OMA.solution : type_of% @OMA.S_mo_428369.main := by
  let P := ⊤_ SSet.{0}
  let a : P ⟶ X := SSet.const (fun _ => false)
  let b : P ⟶ X := SSet.const (fun _ => true)
  let q : X ⟶ P := terminal.from X
  have hP : IsTerminal P := terminalIsTerminal
  have hk : KanComplex P := by
    change Fibration (terminal.from P)
    have he : terminal.from P = 𝟙 P := Subsingleton.elim _ _
    rw [he]
    infer_instance
  refine ⟨P, X, a, b, q, ⟨hP⟩, hk, kanX, Subsingleton.elim _ _,
    Subsingleton.elim _ _, ?_, ?_, ?_, ?_⟩
  · change Nonempty (Homotopy (q ≫ SSet.const (fun _ => false)) (𝟙 X))
    exact contract false
  · change Nonempty (Homotopy (q ≫ SSet.const (fun _ => true)) (𝟙 X))
    exact contract true
  · refine ⟨PullbackCone.mk (𝟙 P) (𝟙 P) (rfl : 𝟙 P ≫ a = 𝟙 P ≫ a), rfl, ⟨?_⟩⟩
    exact PullbackCone.IsLimit.mk _ (fun s => hP.from s.pt)
      (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
      (fun _ _ _ _ => Subsingleton.elim _ _)
  · rintro Y ⟨y⟩ f g h
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) y
    have he' := congrFun he 0
    exact Bool.noConfusion he'
