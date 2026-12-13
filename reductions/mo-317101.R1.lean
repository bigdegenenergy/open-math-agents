import OMAStatements.S_mo_317101
import Mathlib.Data.Fintype.EquivFin

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_317101_R1

open OMA.S_mo_317101

/-- A map from the constant two-point presheaf to a finite-set-valued sheaf on
    discrete `ℕ` must identify the two points at some singleton. -/
def H1 : Prop :=
  ∀ (G : Sheaf discreteNatTop FinSetCat) (a : PresheafHom constBoolFinPsh G.psh),
    ∃ n : ℕ, a.app ⟨fun m => m = n, trivial⟩ false = a.app ⟨fun m => m = n, trivial⟩ true

/-- Local separators: for each point there is a finite-set-valued sheaf and a
    map to it that distinguishes the two constants at that singleton. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ (K : Sheaf discreteNatTop FinSetCat) (f : PresheafHom constBoolFinPsh K.psh),
    f.app ⟨fun m => m = n, trivial⟩ false ≠ f.app ⟨fun m => m = n, trivial⟩ true

/-- The classical Set-valued construction, including its sheafification units. -/
def H3 : Prop :=
  ∀ X : TopSpace,
    ∃ (Et : S_mo_317101.Functor (PshCat X SetCat) (EtCat X))
      (Gamma : S_mo_317101.Functor (EtCat X) (ShCat X SetCat)),
      compFunctor Gamma (shInclusion X SetCat) = sectFunctor X ∧
      Nonempty (IsEquiv Gamma) ∧
      ∀ F : Presheaf X SetCat,
        ∃ a : PresheafHom F (Gamma.obj (Et.obj F)).psh,
          IsSheafification F (Gamma.obj (Et.obj F)) a

/-- Categorical liftings: the representable equivalence and the existence of
    abelian sheafifications whose units remain universal after forgetting.
    The latter condition does not prescribe an étalé space. -/
def H4 : Prop :=
  (∀ (X : TopSpace) (C : Cat.{0}),
    ∃ F : S_mo_317101.Functor (ShCat X C) (RepEtCat X C),
      Nonempty (IsEquiv F) ∧
      ∀ (S : Sheaf X C) (U : OpenSet X), (F.obj S).repObj U = S.psh.obj U) ∧
  (∀ (X : TopSpace) (F : Presheaf X AbCat),
    ∃ (G : Sheaf X AbCat) (a : PresheafHom F G.psh)
      (aSet : PresheafHom (compPresheaf abForget F) (compPresheaf abForget G.psh)),
      IsSheafification F G a ∧ (∀ U : OpenSet X, aSet.app U = (a.app U).toFun) ∧
      ∃ hG : IsSheaf (compPresheaf abForget G.psh),
        IsSheafification (compPresheaf abForget F) ⟨compPresheaf abForget G.psh, hG⟩ aSet)

theorem hom_eq_on_empty (G : Sheaf discreteNatTop FinSetCat)
    (U : OpenSet discreteNatTop) (hU : ∀ x, ¬ U.mem x) (T : FinSetObj)
    (f g : FinSetCat.Hom T (G.psh.obj U)) : f = g := by
  let cov : OpenCover U :=
    { Idx := Empty
      sets := Empty.elim
      sub := fun i => Empty.elim i
      cover := fun x hx => (hU x hx).elim }
  obtain ⟨s, _, hs⟩ := G.isSheaf U cov T (fun i => Empty.elim i) (fun i => Empty.elim i)
  exact (hs f (fun i => Empty.elim i)).trans (hs g (fun i => Empty.elim i)).symm

/-- If every singleton distinguished the constants, the binary families that
    are true at exactly one point would glue to infinitely many global sections. -/
theorem singleton_collapse : H1 := by
  intro G a
  by_contra h
  let U : OpenSet discreteNatTop := ⟨fun _ => True, trivial⟩
  let cov : OpenCover U :=
    { Idx := ℕ
      sets := fun n => ⟨fun m => m = n, trivial⟩
      sub := fun _ _ _ => trivial
      cover := fun x _ => ⟨x, rfl⟩ }
  let g (n : ℕ) (i : cov.Idx) : FinSetCat.Hom finBool (G.psh.obj (cov.sets i)) :=
    fun _ => a.app (cov.sets i) (if n = i then true else false)
  have hg (n : ℕ) : IsMatchingFamily G.psh cov finBool (g n) := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · apply hom_eq_on_empty G
      intro x hx
      change x = i ∧ x = j at hx
      exact hij (hx.1.symm.trans hx.2)
  let s (n : ℕ) := Classical.choose (G.isSheaf U cov finBool (g n) (hg n))
  have hs (n i : ℕ) : G.psh.res (cov.sub i) (s n false) =
      a.app (cov.sets i) (if n = i then true else false) :=
    congrFun ((Classical.choose_spec (G.isSheaf U cov finBool (g n) (hg n))).1 i) false
  have hinj : Function.Injective (fun n : ℕ => s n false) := by
    intro n m e
    by_contra hn
    have he : G.psh.res (cov.sub n) (s n false) = G.psh.res (cov.sub n) (s m false) :=
      congrArg (G.psh.res (cov.sub n)) e
    rw [hs n n, hs m n] at he
    have ht : (if n = n then true else false) = true := if_pos rfl
    have hf : (if m = n then true else false) = false := if_neg (Ne.symm hn)
    exact h ⟨n, (congrArg (a.app (cov.sets n)) hf).symm.trans
      (he.symm.trans (congrArg (a.app (cov.sets n)) ht))⟩
  let Z := G.psh.obj U
  have hz : Function.Injective Z.toFin := fun x y e =>
    (Z.left_inv x).symm.trans ((congrArg Z.ofFin e).trans (Z.left_inv y))
  exact not_injective_infinite_finite _ (hz.comp hinj)

/-- Two sheafification units of the same presheaf give mutually inverse
    comparisons commuting with the units. -/
private theorem compare_units {X : TopSpace} {C : Cat.{0}} {F : Presheaf X C}
    {A B : Sheaf X C} {a : PresheafHom F A.psh} {b : PresheafHom F B.psh}
    (ha : IsSheafification F A a) (hb : IsSheafification F B b) :
    ∃ (f : PresheafHom A.psh B.psh) (g : PresheafHom B.psh A.psh),
      (PshCat X C).comp g f = (PshCat X C).id A.psh ∧
      (PshCat X C).comp f g = (PshCat X C).id B.psh ∧
      ∀ U : OpenSet X, C.comp (f.app U) (a.app U) = b.app U := by
  obtain ⟨f, hf, _⟩ := ha B b
  obtain ⟨g, hg, _⟩ := hb A a
  refine ⟨f, g, ?_, ?_, hf⟩
  · obtain ⟨u, _, hu⟩ := ha A a
    have hgf : (PshCat X C).comp g f = u := hu _ (by
      intro U
      change C.comp (C.comp (g.app U) (f.app U)) (a.app U) = a.app U
      rw [C.comp_assoc, hf, hg])
    exact hgf.trans (hu ((PshCat X C).id A.psh) (fun _ => C.id_comp _)).symm
  · obtain ⟨v, _, hv⟩ := hb B b
    have hfg : (PshCat X C).comp f g = v := hv _ (by
      intro U
      change C.comp (C.comp (f.app U) (g.app U)) (b.app U) = b.app U
      rw [C.comp_assoc, hg, hf])
    exact hfg.trans (hv ((PshCat X C).id B.psh) (fun _ => C.id_comp _)).symm

-- Use the classical construction for the Set-valued target, and compare its
-- unit with the forgotten abelian unit. For FinSet, a local separator cannot
-- factor through a unit that collapses the two constants at its singleton.
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_317101.main := by
  intro h1 h2 h3 h4
  rcases h4 with ⟨hRep, hAb⟩
  refine ⟨h3, hRep, ?_, ?_⟩
  · intro X F
    obtain ⟨G, a, aSet, ha, haSet, hG, hAs⟩ := hAb X F
    obtain ⟨Et, Gamma, hGamma, _, hall⟩ := h3 X
    let E := Et.obj (compPresheaf abForget F)
    have hObj : (Gamma.obj E).psh = sectPresheaf E :=
      congrArg (fun K : S_mo_317101.Functor (EtCat X) (PshCat X SetCat) => K.obj E) hGamma
    have hExists : ∃ hE : IsSheaf (sectPresheaf E),
        ∃ b : PresheafHom (compPresheaf abForget F) (sectPresheaf E),
          IsSheafification (compPresheaf abForget F) ⟨sectPresheaf E, hE⟩ b := by
      rw [← hObj]
      exact ⟨(Gamma.obj E).isSheaf, hall (compPresheaf abForget F)⟩
    obtain ⟨hE, b, hb⟩ := hExists
    obtain ⟨f, g, hgf, hfg, hf⟩ := compare_units hAs hb
    refine ⟨G, a, E, ha, b, hb, f, g, hgf, hfg, ?_⟩
    intro U
    rw [← haSet U]
    exact hf U
  · rintro ⟨G, a, hu⟩
    obtain ⟨n, he⟩ := h1 G a
    obtain ⟨K, f, hf⟩ := h2 n
    obtain ⟨u, huf, _⟩ := hu K f
    let V : OpenSet discreteNatTop := ⟨fun m => m = n, trivial⟩
    apply hf
    change f.app V false = f.app V true
    calc
      f.app V false = u.app V (a.app V false) := (congrFun (huf V) false).symm
      _ = u.app V (a.app V true) := congrArg (u.app V) he
      _ = f.app V true := congrFun (huf V) true

end OMA.R_mo_317101_R1
