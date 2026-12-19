import OMAStatements.S_mo_269590

/-!
# MathOverflow 269590, Question 2 (size issues)

Proof credit: @bigdegenenergy.
Cantor's theorem applied to the constant simplicial set on `(Σ i, (X i).obj 0) → Prop`.
-/

namespace OMA.P_mo_269590

open OMA.S_mo_269590

theorem cantor_aux (T : Type) (f : (T → Prop) → T)
    (hf : ∀ a b, f a = f b → a = b) : False := by
  let D : T → Prop := fun t => ∃ s, f s = t ∧ ¬ s t
  have h1 : ¬ D (f D) := by
    intro h
    obtain ⟨s, hs, hns⟩ := h
    have hsD : s = D := hf _ _ hs
    apply hns
    rw [hsD]
    exact ⟨s, hs, hns⟩
  exact h1 ⟨D, rfl, h1⟩

def constS (S : Type) : SSet :=
  ⟨fun _ => S, fun _ x => x, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem part1 (I : Type) (X : I → SSet) : ∃ Y : SSet,
      ∀ i, ¬ ∃ f : Y.obj 0 → (X i).obj 0, ∀ a b, f a = f b → a = b := by
  refine ⟨constS ((Σ i, (X i).obj 0) → Prop), ?_⟩
  intro i ⟨f, hf⟩
  apply cantor_aux (Σ i, (X i).obj 0) (fun s => ⟨i, f s⟩)
  intro a b h
  injection h with h1 h2
  exact hf a b h2

end OMA.P_mo_269590

open OMA.S_mo_269590 in
theorem OMA.solution : type_of% @OMA.S_mo_269590.main := by
  refine ⟨OMA.P_mo_269590.part1, ?_, ?_⟩
  · intro J obj hobj I p hp
    obtain ⟨Y, hY⟩ := OMA.P_mo_269590.part1 I (fun i => obj (p i))
    obtain ⟨j, hj⟩ := hobj Y
    obtain ⟨i, hi⟩ := hp j
    subst hi
    subst hj
    exact hY i ⟨id, fun _ _ h => h⟩
  · intro w
    let R : Relative :=
      { Obj := SSet, Hom := MapS, ident := idS, mul := compS,
        left := fun _ => rfl, right := fun _ => rfl,
        assoc := fun _ _ _ => rfl,
        W := w.mem, ids := w.ids, closed := w.comp }
    exact ⟨R, rfl, fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩
