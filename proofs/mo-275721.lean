import OMAStatements.S_mo_275721

open OMA.S_mo_275721

namespace OMA.P_mo_275721

theorem agree (D : ChartData) (test : FrameTest D) (i j : D.I) (V : D.O)
    (hi : D.sub V (D.chart i)) (hj : D.sub V (D.chart j)) (x : D.E V) :
    D.eval i hi x = D.eval j hj x := by
  refine D.spans i V hi (fun x => D.eval i hi x = D.eval j hj x) ?_ ?_ ?_ ?_ x
  · rw [D.evalZero, D.evalZero]
  · intro b
    have h := congrArg (D.res (D.both hi hj)) (test i j b)
    simpa only [D.natural, D.pullComp] using h
  · intro u v hu hv
    rw [D.evalAdd, D.evalAdd, hu, hv]
  · intro a u hu
    rw [D.evalSmul, D.evalSmul, hu]

end OMA.P_mo_275721

open OMA.P_mo_275721

theorem OMA.solution : type_of% @OMA.S_mo_275721.main := by
  classical
  intro D
  constructor
  · constructor
    · intro test
      let row (V : D.O) (x : D.E V) (i : D.I) :=
        D.eval i (D.right V i) (D.pull (D.left V i) x)
      have gl (V : D.O) (x : D.E V) :=
        D.glue V (row V x) (by
          intro i j W hi hj
          dsimp [row]
          rw [D.natural, D.natural, D.pullComp, D.pullComp]
          exact agree D test i j W _ _ _)
      let f (V : D.O) (x : D.E V) := (gl V x).choose
      have cut_eq (V : D.O) (x : D.E V) (i : D.I) :
          D.res (D.left V i) (f V x) = row V x i :=
        (gl V x).choose_spec i
      have local_eq (i : D.I) (V : D.O) (h : D.sub V (D.chart i)) (x : D.E V) :
          f V x = D.eval i h x := by
        apply D.separated
        intro j
        rw [cut_eq, D.natural]
        exact agree D test j i _ _ _ _
      have compatible : ∀ W V (h : D.sub W V) x,
          D.res h (f V x) = f W (D.pull h x) := by
        intro W V h x
        apply D.separated
        intro i
        let k := D.both (D.trans (D.left W i) h) (D.right W i)
        calc
          D.res (D.left W i) (D.res h (f V x)) =
              D.res k (D.res (D.left V i) (f V x)) := by
                rw [D.resComp, D.resComp]
          _ = D.res (D.left W i) (f W (D.pull h x)) := by
                rw [cut_eq, cut_eq]
                dsimp [row]
                rw [D.natural, D.pullComp, D.pullComp]
      refine ⟨f, ⟨local_eq, compatible, ?_, ?_⟩, ?_⟩
      · intro V x y
        apply D.separated
        intro i
        rw [cut_eq, D.resPlus, cut_eq, cut_eq]
        dsimp [row]
        rw [D.pullAdd, D.evalAdd]
      · intro V a x
        apply D.separated
        intro i
        rw [cut_eq, D.resMul, cut_eq]
        dsimp [row]
        rw [D.pullSmul, D.evalSmul]
      · intro g hg
        funext V x
        apply D.separated
        intro i
        rw [hg.2.1, compatible, hg.1 i _ (D.right V i), local_eq i _ (D.right V i)]
    · rintro ⟨f, hf, _⟩ i j b
      exact (hf.1 i _ _ _).symm.trans (hf.1 j _ _ _)
  · intro unit f hf V a i
    obtain ⟨x, hx⟩ := unit i _ (D.right V i)
    refine ⟨D.smul (D.res (D.left V i) a) x, ?_⟩
    rw [hf.1 i _ (D.right V i), D.evalSmul, hx, D.mulOne]
