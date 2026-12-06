import OMAStatements.S_mo_122378

open OMA.S_mo_122378

namespace OMA.P_mo_122378

def go {X : Type} (f : X → ℝ × X × X) : List Bool → X → ℝ
  | [], x => (f x).1
  | false :: bs, x => go f bs (f x).2.1
  | true :: bs, x => go f bs (f x).2.2

end OMA.P_mo_122378

theorem OMA.solution : type_of% @OMA.S_mo_122378.main := by
  intro X f
  refine ⟨fun x l => OMA.P_mo_122378.go f l x, ?_, ?_⟩
  · intro x
    rfl
  · intro g hg
    funext x l
    induction l generalizing x with
    | nil =>
      exact congrArg (fun p : ℝ × adouble2Tree × adouble2Tree => p.1) (hg x)
    | cons b bs ih =>
      cases b with
      | false =>
        have h1 : g x (false :: bs) = g (f x).2.1 bs :=
          congrFun (congrArg (fun p : ℝ × adouble2Tree × adouble2Tree => p.2.1) (hg x)) bs
        exact h1.trans (ih _)
      | true =>
        have h2 : g x (true :: bs) = g (f x).2.2 bs :=
          congrFun (congrArg (fun p : ℝ × adouble2Tree × adouble2Tree => p.2.2) (hg x)) bs
        exact h2.trans (ih _)
