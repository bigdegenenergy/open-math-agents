import OMAStatements.S_mo_83468

open OMA.S_mo_83468

namespace OMA.P_mo_83468

theorem finitePrefix (p : ℕ → Prop) [DecidablePred p] (N : ℕ) :
    Primrec (fun n => if n < N then decide (p n) else false) := by
  induction N with
  | zero => simpa using (Primrec.const false : Primrec (fun _ : ℕ => false))
  | succ N ih =>
      refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const N))
        (Primrec.const (decide (p N))) ih).of_eq ?_
      intro n
      by_cases h : n = N
      · subst n
        simp
      · have hl : n < N + 1 ↔ n < N := by omega
        simp [h, hl]

end OMA.P_mo_83468

theorem OMA.solution : type_of% @OMA.S_mo_83468.main := by
  classical
  intro truth check hc hs hn
  by_contra hi
  have hf : ({n | ∀ k, check (n, k) = none} : Set ℕ).Finite := by simpa using hi
  obtain ⟨N, hN⟩ := hf.bddAbove
  let f (n k : ℕ) : Option Bool :=
    if n ≤ N then some (if n < N + 1 then decide (truth n) else false)
    else check (n, k)
  have hlow : Computable (fun n => if n < N + 1 then decide (truth n) else false) :=
    (OMA.P_mo_83468.finitePrefix truth (N + 1)).to_comp
  have hb : Computable₂ f := by
    have hle := (Primrec.nat_le.comp (Primrec.fst : Primrec (Prod.fst : ℕ × ℕ → ℕ))
      (Primrec.const N)).decide.to_comp
    exact (hle.cond (Computable.option_some.comp (hlow.comp Computable.fst)) hc).of_eq
      (fun ⟨n, k⟩ => by simp [f, Bool.cond_decide])
  have hspec : ∀ n k b, f n k = some b → (b = true ↔ truth n) := by
    intro n k b h
    by_cases hle : n ≤ N
    · have hlt : n < N + 1 := by omega
      have he : decide (truth n) = b := by simpa [f, hle, hlt] using h
      rw [← he]
      simp
    · exact hs n k b (by simpa [f, hle] using h)
  have hdom (n : ℕ) : (Nat.rfindOpt (f n)).Dom := by
    apply Nat.rfindOpt_dom.mpr
    by_cases hle : n ≤ N
    · exact ⟨0, if n < N + 1 then decide (truth n) else false, by simp [f, hle]⟩
    · have hnot : ¬ ∀ k, check (n, k) = none := fun h => hle (hN h)
      obtain ⟨k, hk⟩ := not_forall.mp hnot
      cases he : check (n, k) with
      | none => exact (hk he).elim
      | some b => exact ⟨k, b, by simp [f, hle, he]⟩
  let out (n : ℕ) : Bool := (Nat.rfindOpt (f n)).get (hdom n)
  have hm (n : ℕ) : out n ∈ Nat.rfindOpt (f n) := Part.get_mem (hdom n)
  apply hn
  refine ComputablePred.computable_iff.mpr ⟨out, (Partrec.rfindOpt hb).of_eq_tot hm, ?_⟩
  funext n
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (hm n)
  exact propext (hspec n k (out n) (by simpa using hk)).symm
