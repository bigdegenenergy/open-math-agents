import OMAStatements.S_mo_258788

open OMA.S_mo_258788
open Nat.Partrec (Code)

theorem OMA.solution : type_of% @OMA.S_mo_258788.main := by
  intro g hg
  have hzero : Computable (fun m : ℕ => decide (m = 0)) :=
    (Primrec.eq.comp Primrec.id (Primrec.const 0)).decide.to_comp
  have he : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      Code.eval (Denumerable.ofNat Code p.1.1) (Nat.pair p.1.2 p.2)) :=
    Code.eval_part.comp
      ((Computable.ofNat Code).comp (Computable.fst.comp Computable.fst))
      (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  have hp : Partrec₂ (fun p : ℕ × ℕ => fun y =>
      (Code.eval (Denumerable.ofNat Code p.1) (Nat.pair p.2 y)).map
        (fun m => decide (m = 0))) :=
    (he.map (g := fun (_ : (ℕ × ℕ) × ℕ) m => decide (m = 0))
      (hzero.comp₂ Computable.snd)).to₂
  have hh : Partrec₂ (fun e x => Phi g (Code.eval (Denumerable.ofNat Code e)) x) := by
    have hm := (Partrec.rfind hp).map (g := fun (_ : ℕ × ℕ) m => g m)
      (hg.comp₂ Computable.snd)
    exact hm
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hh)
  refine ⟨fun e => Encodable.encode (Code.curry c e), ?_, ?_⟩
  · exact Computable.encode.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id)
  · intro e
    funext x
    rw [Denumerable.ofNat_encode, Code.eval_curry, hc]
    simp [Nat.unpaired]
