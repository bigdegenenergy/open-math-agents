import OMAStatements.S_mo_303293
import Mathlib.Tactic

open OMA.S_mo_303293

namespace OMA.P_mo_303293

variable {C : CatData}
@[local simp] theorem assoc {W X Y Z : C.Obj} (h : C.Hom Y Z) (g : C.Hom X Y)
    (f : C.Hom W X) : C.comp (C.comp h g) f = C.comp h (C.comp g f) := C.comp_assoc h g f
@[local simp] theorem id_left {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.id Y) f = f := C.id_comp f
@[local simp] theorem id_right {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp f (C.id X) = f := C.comp_id f

theorem iso_right {A B X Y : C.Obj} {e : C.Hom A B} {m : C.Hom X Y}
    (hm : IsIso C m) : Ortho C e m := by
  obtain ⟨s, sm, ms⟩ := hm
  intro u v sq
  refine ⟨C.comp s v, ⟨?_, ?_⟩, ?_⟩
  · rw [assoc, ← sq, ← assoc, sm, id_left]
  · rw [← assoc, ms, id_left]
  · intro k _ mk
    rw [← mk, ← assoc, sm, id_left]

theorem iso_left {A B X Y : C.Obj} {e : C.Hom A B} {m : C.Hom X Y}
    (he : IsIso C e) : Ortho C e m := by
  obtain ⟨s, se, es⟩ := he
  intro u v sq
  refine ⟨C.comp u s, ⟨?_, ?_⟩, ?_⟩
  · rw [assoc, se, id_right]
  · rw [← assoc, sq, assoc, es, id_right]
  · intro k ke _
    rw [← ke, assoc, es, id_right]

theorem self_iso {X Y : C.Obj} {f : C.Hom X Y} (h : Ortho C f f) : IsIso C f := by
  obtain ⟨s, hs, _⟩ := h (C.id X) (C.id Y) (by simp)
  exact ⟨s, hs⟩

theorem split_eff {A B K : C.Obj} {e : C.Hom A B} {p q : C.Hom K A}
    (he : IsSplitEpi C e) (pb : IsPullback C p q e e) : IsEffectiveEpi C e := by
  obtain ⟨s, es⟩ := he
  obtain ⟨w, ⟨pw, qw⟩, _⟩ := pb.2 (C.comp s e) (C.id A)
    (by rw [← assoc, es, id_left, id_right])
  refine ⟨K, p, q, pb, pb.1, ?_⟩
  intro T a ha
  refine ⟨C.comp a s, ?_, ?_⟩
  · rw [assoc, ← pw, ← assoc, ha, assoc, qw, id_right]
  · intro k hk
    rw [← hk, assoc, es, id_right]

theorem eff_epi {A B : C.Obj} {e : C.Hom A B}
    (he : IsEffectiveEpi C e) : IsEpi C e := by
  obtain ⟨K, p, q, _, coeq⟩ := he
  intro T a b ab
  obtain ⟨k, _, hk⟩ := coeq.2 (C.comp b e) (by simp [coeq.1])
  exact (hk a ab).trans (hk b rfl).symm

theorem mono_eff {X Y : C.Obj} {m : C.Hom X Y} (hm : IsMono C m) :
    RightOrtho C (IsEffectiveEpi C) m := by
  intro A B e he u v sq
  have epi : IsEpi C e := eff_epi he
  obtain ⟨K, p, q, _, coeq⟩ := he
  obtain ⟨h, hu, uniq⟩ := coeq.2 u (hm _ _ (by
    rw [← assoc, ← assoc, sq, assoc, assoc, coeq.1]))
  exact ⟨h, ⟨hu, epi _ _ (by rw [assoc, hu, sq])⟩, fun k hk _ => uniq k hk⟩

theorem split_mono (cp : HasBinCoprod C) {X Y : C.Obj} {m : C.Hom X Y}
    (hm : RightOrtho C (IsSplitEpi C) m) : IsMono C m := by
  intro T a b ab
  obtain ⟨S, i, j, cop⟩ := cp T T
  obtain ⟨e, ⟨ei, ej⟩, _⟩ := cop (C.id T) (C.id T)
  obtain ⟨u, ⟨ui, uj⟩, _⟩ := cop a b
  obtain ⟨_, _, hy⟩ := cop (C.comp m a) (C.comp m b)
  have sq : C.comp m u = C.comp (C.comp m a) e := by
    exact (hy _ (by simp [ui]) (by simp [uj])).trans
      (hy _ (by simp [ei]) (by simp [ej, ab])).symm
  obtain ⟨h, ⟨hu, _⟩, _⟩ := hm e ⟨i, ei⟩ u (C.comp m a) sq
  have hi : h = a := by rw [← ui, ← hu, assoc, ei, id_right]
  have hj : h = b := by rw [← uj, ← hu, assoc, ej, id_right]
  exact hi.symm.trans hj

theorem closure (C : CatData) (L : ∀ {A B : C.Obj}, C.Hom A B → Prop) :
    (∀ {X Y : C.Obj} (f : C.Hom X Y), IsIso C f → RightOrtho C L f) ∧
    (∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
      RightOrtho C L f → RightOrtho C L g → RightOrtho C L (C.comp g f)) ∧
    (∀ {P A B Y : C.Obj} (p q) (f : C.Hom A Y) (g : C.Hom B Y),
      @IsPullback C P A B Y p q f g → RightOrtho C L g → RightOrtho C L p) ∧
    (∀ {A B X Y : C.Obj} (f : C.Hom A B) (g : C.Hom X Y),
      IsRetract C f g → RightOrtho C L g → RightOrtho C L f) ∧
    (∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
      RightOrtho C L (C.comp g f) → IsMono C g → RightOrtho C L f) := by
  refine ⟨fun f hf _ _ _ _ => iso_right hf, ?_, ?_, ?_, ?_⟩
  · intro X Y Z f g hf hg A B e he u v sq
    obtain ⟨k, ⟨ke, gk⟩, uk⟩ := hg e he (C.comp f u) v (by simpa using sq)
    obtain ⟨h, ⟨hu, fh⟩, uh⟩ := hf e he u k ke.symm
    refine ⟨h, ⟨hu, by simp [fh, gk]⟩, fun j je gj => uh j je ?_⟩
    exact uk _ (by simp [je]) (by simpa using gj)
  · intro P A B Y p q f g pb hg U V e he u v sq
    obtain ⟨k, ⟨ke, gk⟩, uk⟩ := hg e he (C.comp q u) (C.comp f v)
      (by rw [← assoc, ← pb.1, assoc, sq, assoc])
    obtain ⟨h, ⟨ph, qh⟩, uh⟩ := pb.2 v k gk.symm
    obtain ⟨_, _, ue⟩ := pb.2 (C.comp p u) (C.comp q u)
      (by rw [← assoc, pb.1, assoc])
    refine ⟨h, ⟨(ue _ (by rw [← assoc, ph, ← sq]) (by rw [← assoc, qh, ke])).trans (ue _ rfl rfl).symm,
      ph⟩, fun j je pj => uh j pj ?_⟩
    exact uk _ (by simp [je]) (by rw [← assoc, ← pb.1, assoc, pj])
  · intro A B X Y f g ret hg U V e he u v sq
    obtain ⟨i, r, j, s, ri, sj, gi, fr⟩ := ret
    obtain ⟨k, ⟨ke, gk⟩, uk⟩ := hg e he (C.comp i u) (C.comp j v)
      (by rw [← assoc, gi, assoc, sq, assoc])
    refine ⟨C.comp r k, ⟨by rw [assoc, ke, ← assoc, ri, id_left],
      by rw [← assoc, fr, assoc, gk, ← assoc, sj, id_left]⟩, ?_⟩
    intro h hu fh
    have hk := uk (C.comp i h) (by simp [hu]) (by rw [← assoc, gi, assoc, fh])
    rw [← hk, ← assoc, ri, id_left]
  · intro X Y Z f g hf hg A B e he u v sq
    obtain ⟨h, ⟨hu, gh⟩, uh⟩ := hf e he u (C.comp g v) (by simpa using congrArg (C.comp g) sq)
    refine ⟨h, ⟨hu, hg _ _ (by simpa using gh)⟩, fun j je fj => uh j je (by simp [fj])⟩

theorem reg_mono {X Y : C.Obj} {m : C.Hom X Y} (reg : IsRegMono C m) :
    RightOrtho C (IsEpi C) m := by
  obtain ⟨Z, f, g, fg, eqz⟩ := reg
  intro A B e he u v sq
  obtain ⟨h, mh, uh⟩ := eqz v (he _ _ (by rw [assoc, assoc, ← sq, ← assoc, ← assoc, fg]))
  refine ⟨h, ⟨?_, mh⟩, fun j _ mj => uh j mj⟩
  obtain ⟨_, _, uq⟩ := eqz (C.comp m u) (by rw [← assoc, ← assoc, fg])
  exact (uq _ (by rw [← assoc, mh, ← sq])).trans (uq _ rfl).symm

theorem ph_ext {A B : FinPoset} {f g : PosetHom A B} (h : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases h
  rfl

theorem witness_mono : IsMono finPosetCat discToChain := by
  intro Z a b h
  have eq := congrArg (fun f : PosetHom _ _ => f.toFun) h
  exact ph_ext eq

theorem witness_epi : IsEpi finPosetCat discToChain := by
  intro Z a b h
  have eq := congrArg (fun f : PosetHom _ _ => f.toFun) h
  exact ph_ext eq

theorem witness_not_iso : ¬ IsIso finPosetCat discToChain := by
  rintro ⟨s, sd, _⟩
  have hs := congrArg PosetHom.toFun sd
  have h : s.toFun (0 : Fin 2) = s.toFun (1 : Fin 2) := s.monotone (show boolChain.le (0 : Fin 2) (1 : Fin 2) by change 0 ≤ 1; decide)
  change s.toFun = id at hs
  rw [hs] at h
  exact (by decide : (0 : Fin 2) ≠ 1) h

end OMA.P_mo_303293

open OMA.P_mo_303293

theorem OMA.solution : type_of% @OMA.S_mo_303293.main := by
  refine ⟨closure, ?_, ?_, ?_⟩
  · intro C
    refine ⟨fun _ _ _ => split_eff, fun _ => eff_epi, fun _ => reg_mono, fun _ => mono_eff,
      (by intro cp X Y m; exact split_mono cp), ?_⟩
    intro kp cp X Y m
    exact ⟨fun hm => split_mono cp (fun e he => by
      obtain ⟨K, p, q, pb⟩ := kp e
      exact hm e (split_eff he pb)), mono_eff⟩
  · intro C L R ofs
    have both {X Y : C.Obj} (f : C.Hom X Y) : (L f ∧ R f) ↔ IsIso C f :=
      ⟨fun h => self_iso ((ofs.1 f).mp h.2 f h.1),
        fun h => ⟨(ofs.2.1 f).mpr (by intro A B m hm; exact iso_left h),
          (ofs.1 f).mpr (by intro A B e he; exact iso_right h)⟩⟩
    refine ⟨both, fun cp se => ⟨fun m hm => split_mono cp (fun e he => (ofs.1 m).mp hm e (se e he)), ?_⟩⟩
    constructor
    · intro eqr A B l hl ml
      exact (both l).mp ⟨hl, (eqr l).mpr ml⟩
    · intro hl X Y m
      refine ⟨fun hm => split_mono cp (fun e he => (ofs.1 m).mp hm e (se e he)), fun mm => ?_⟩
      obtain ⟨M, l, r, ll, rr, rl⟩ := ofs.2.2 m
      have lm : IsMono C l := fun a b eq => mm a b (by
        rw [← rl, C.comp_assoc, C.comp_assoc, eq])
      exact (ofs.1 m).mpr (rl ▸ (closure C L).2.1 l r
        ((closure C L).1 l (hl l ll lm)) ((ofs.1 r).mp rr))
  · have orth : RightOrtho finPosetCat (IsEffectiveEpi finPosetCat) discToChain := mono_eff witness_mono
    exact ⟨witness_mono, witness_epi, witness_not_iso,
      fun h => witness_not_iso (self_iso (h _ witness_epi)), orth,
      fun h => witness_not_iso (self_iso (orth _ h))⟩
