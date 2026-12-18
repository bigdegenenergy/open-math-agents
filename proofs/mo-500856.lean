import OMAStatements.S_mo_500856

open OMA.S_mo_500856
open Denumerable Encodable
open Nat.Partrec.Code

namespace OMA.P_mo_500856

lemma partrec_program : Partrec₂ program :=
  eval_part.comp₂ (Computable.ofNat _ |>.comp Computable.fst) Computable.snd

lemma specialize {step : ℕ → ℕ →. ℕ} (hs : Partrec₂ step) :
    ∃ index : ℕ → ℕ, Computable index ∧ ∀ n, program (index n) = step n := by
  obtain ⟨c, hc⟩ := exists_code.mp (Partrec₂.unpaired'.mpr hs)
  refine ⟨fun n => encode (curry c n), Computable.encode.comp
    (primrec₂_curry.to_comp.comp (Computable.const c) Computable.id), ?_⟩
  intro n
  funext x
  simp [program, ofNat_encode, eval_curry, hc, Nat.unpaired]

lemma translated_partrec {ρ : ℕ →. ℕ} (hr : Partrec ρ)
    {index : ℕ → ℕ} (hi : Computable index) :
    Partrec₂ (fun n h => (ρ (index n)).bind (fun d => program d h)) := by
  exact ((hr.comp (hi.comp Computable.fst)).bind
    (partrec_program.comp (α := (ℕ × ℕ) × ℕ) Computable.snd
      (Computable.snd.comp Computable.fst)).to₂).to₂

end OMA.P_mo_500856

open OMA.P_mo_500856

theorem OMA.solution : type_of% @OMA.S_mo_500856.main := by
  classical
  intro A B hA _
  constructor
  · rintro ⟨ρ, hρ, hsim⟩ P ⟨step, hs, hstep⟩
    obtain ⟨index, hi, heval⟩ := specialize hs
    refine ⟨fun n h => (ρ (index n)).bind (fun d => program d h),
      translated_partrec hρ hi, ?_⟩
    intro n hn
    obtain ⟨hterm, hres⟩ := hstep n hn
    obtain ⟨d, hd, ht, hr⟩ := hsim (index n) (by rwa [heval])
    simp only [Part.bind_of_mem hd]
    exact ⟨ht, hr.trans (by rwa [heval])⟩
  · intro h
    let P := fun e => if Terminates A (program e) then Results A (program e) else ∅
    have hP : BelowConstant P A := by
      refine ⟨program, partrec_program, ?_⟩
      intro e he
      by_cases ht : Terminates A (program e)
      · exact ⟨ht, by simp [P, ht]⟩
      · simp [P, ht] at he
    obtain ⟨step, hs, hstep⟩ := h P hP
    obtain ⟨index, hi, heval⟩ := specialize hs
    refine ⟨fun e => Part.some (index e), hi, ?_⟩
    intro e ht
    have he : (P e).Nonempty := by
      obtain ⟨f, hf⟩ := hA
      obtain ⟨y, hy⟩ := ht f hf
      rw [show P e = Results A (program e) by simp [P, ht]]
      exact ⟨y, f, hf, hy⟩
    obtain ⟨hterm, hres⟩ := hstep e he
    refine ⟨index e, Part.mem_some _, ?_⟩
    rw [heval]
    exact ⟨hterm, by simpa [P, ht] using hres⟩
