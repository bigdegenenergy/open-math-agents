import OMAStatements.S_mo_463703

open OMA.S_mo_463703

namespace OMA.P_mo_463703

lemma trivial_range {G H : Type*} [Group G] [Group H] (f : G →* H)
    (e : PUnit ≃* f.range) (g : G) : f g = 1 := by
  let x : f.range := ⟨f g, ⟨g, rfl⟩⟩
  have hx : x = 1 := e.symm.injective (Subsingleton.elim _ _)
  exact congrArg Subtype.val hx

lemma not_burau : ¬ IsBurauImage 4 PUnit := by
  rintro ⟨p, hp, t, f, hf, ⟨e⟩⟩
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  let i : Fin (4 - 1) := ⟨0, by decide⟩
  let c : Fin (4 - 1) := ⟨1, by decide⟩
  have he := hf i
  rw [trivial_range f e (braidGenerator i)] at he
  have hh := congrArg (fun m : Matrix (Fin (4 - 1)) (Fin (4 - 1)) (ZMod p) =>
    m i c) he
  have hne : i ≠ c := by decide
  change (1 : Matrix (Fin (4 - 1)) (Fin (4 - 1)) (ZMod p)) i c =
    burauMatrix (n := 4) t.val i i c at hh
  have hz : (0 : ZMod p) = 1 := by
    simpa [Matrix.one_apply, hne, burauMatrix, i, c] using hh
  exact zero_ne_one hz

lemma not_lk : ¬ IsLawrenceKrammerImage 4 PUnit := by
  rintro ⟨p, hp, q, t, f, hf, ⟨e⟩⟩
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  let i : Fin (4 - 1) := ⟨0, by decide⟩
  let r : PairIndex 4 := ⟨(1, 2), by decide⟩
  let c : PairIndex 4 := ⟨(0, 2), by decide⟩
  have he := hf i
  rw [trivial_range f e (braidGenerator i)] at he
  have hh := congrArg (fun m : Matrix (PairIndex 4) (PairIndex 4) (ZMod p) =>
    m r c) he
  have hne : r ≠ c := by decide
  change (1 : Matrix (PairIndex 4) (PairIndex 4) (ZMod p)) r c =
    lawrenceKrammerMatrix (n := 4) q.val t.val i r c at hh
  have hz : (0 : ZMod p) = 1 := by
    simpa [Matrix.one_apply, hne, lawrenceKrammerMatrix, i, r, c] using hh
  exact zero_ne_one hz

end OMA.P_mo_463703

theorem OMA.solution : type_of% @OMA.S_mo_463703.main := by
  intro h
  have he : Even (4 : ℕ) := ⟨2, by decide⟩
  have hq : ∃ f : BraidGroup 4 →* PUnit, Function.Surjective f :=
    ⟨1, fun y => ⟨1, Subsingleton.elim _ _⟩⟩
  rcases h 4 (by decide) he PUnit hq with hb | hl
  · exact OMA.P_mo_463703.not_burau hb
  · exact OMA.P_mo_463703.not_lk hl
