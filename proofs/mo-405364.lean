import OMAStatements.S_mo_405364

open OMA.S_mo_405364

namespace OMA.P_mo_405364

lemma cycle_iff {i j : Interval} (f : HomZero i j) :
    f ∈ Cycles i j ↔ ∀ (k : Interval) (x : Kernel i k),
      ((f.2 k x : Kernel j k) : Stalk) = f.1 • (x : Stalk) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h k x
    have h' := congrArg (fun q : HomOne i j => q k x) h
    change ((f.2 k x : Kernel j k) : Stalk) - f.1 • (x : Stalk) = 0 at h'
    exact sub_eq_zero.mp h'
  · intro h
    funext k
    apply LinearMap.ext
    intro x
    change ((f.2 k x : Kernel j k) : Stalk) - f.1 • (x : Stalk) = 0
    exact sub_eq_zero.mpr (h k x)

lemma off_diagonal {i j : Interval} (hij : i ≠ j) (f : HomZero i j)
    (hf : f ∈ Cycles i j) : f = 0 := by
  let v : Stalk := fun t => if t = 0 then 1 else 0
  have hv : augmentation j j v = 1 := by
    simp [augmentation, v]
  let x : Kernel i j := ⟨v, by simp [LinearMap.mem_ker, augmentation, hij]⟩
  have hzero : augmentation j j (f.2 j x : Stalk) = 0 := (f.2 j x).property
  rw [(cycle_iff f).mp hf j x, map_smul] at hzero
  change f.1 • augmentation j j v = 0 at hzero
  have ha : f.1 = 0 := by simpa [hv, smul_eq_mul] using hzero
  apply Prod.ext ha
  funext k
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change ((f.2 k y : Kernel j k) : Stalk) = 0
  rw [(cycle_iff f).mp hf k y, ha, zero_smul]

lemma diagonal_apply {i : Interval} (f : HomZero i i) (hf : f ∈ Cycles i i)
    (k : Interval) (x : Kernel i k) : f.2 k x = f.1 • x :=
  Subtype.ext ((cycle_iff f).mp hf k x)

lemma identity_cycle (i : Interval) : identity i ∈ Cycles i i := by
  apply (cycle_iff _).mpr
  intro k x
  change (x : Stalk) = (1 : ℂ) • (x : Stalk)
  rw [one_smul]

lemma comp_cycle {i j k : Interval} (g : HomZero j k) (f : HomZero i j)
    (hg : g ∈ Cycles j k) (hf : f ∈ Cycles i j) : compZero g f ∈ Cycles i k := by
  apply (cycle_iff _).mpr
  intro l x
  change ((g.2 l (f.2 l x) : Kernel k l) : Stalk) = (g.1 * f.1) • (x : Stalk)
  rw [(cycle_iff g).mp hg l (f.2 l x), (cycle_iff f).mp hf l x, smul_smul]

lemma formal_model : HasFormalModel := by
  classical
  have complements (i j : Interval) := Submodule.exists_isCompl (Boundaries i j)
  choose reps hreps using complements
  refine ⟨reps, hreps, identity_cycle, fun _ _ _ => comp_cycle, ?_, ?_⟩
  · intro i j k g f hg hf
    by_cases hjk : j = k
    · subst k
      exact (reps i j).smul_mem g.1 hf
    · rw [off_diagonal hjk g hg]
      simpa [compLeft] using (reps i k).zero_mem
  · intro i j k g f hg hf
    by_cases hij : i = j
    · subst j
      have hcomp : compRight (k := k) g f = f.1 • g := by
        funext l
        apply LinearMap.ext
        intro x
        change g l (f.2 l x) = f.1 • g l x
        rw [diagonal_apply f hf l x, map_smul]
      rw [hcomp]
      exact (reps i k).smul_mem f.1 hg
    · rw [off_diagonal hij f hf]
      have hcomp : compRight (k := k) g (0 : HomZero i j) = 0 := by
        funext l
        apply LinearMap.ext
        intro x
        change g l 0 = 0
        exact map_zero (g l)
      rw [hcomp]
      exact (reps i k).zero_mem

end OMA.P_mo_405364

theorem OMA.solution : type_of% @OMA.S_mo_405364.main :=
  OMA.P_mo_405364.formal_model
