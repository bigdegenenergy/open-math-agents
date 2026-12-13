import OMAStatements.S_mo_152703
import Mathlib

open OMA.S_mo_152703

namespace OMA.P_mo_152703

variable {Atom ι : Type} {Idx : ι → Type}
def Inc (S T : Form Atom Idx → Prop) := ∀ x, S x → T x

theorem weaken {L R Γ Δ : Form Atom Idx → Prop} (h : CFProof Atom Idx L R) :
    Inc L Γ → Inc R Δ → CFProof Atom Idx Γ Δ := by
  induction h generalizing Γ Δ <;> intro g d
  case ax p lp rp => exact .ax p (g _ lp) (d _ rp)
  case negL B hp q ih => exact .negL B (g _ hp) (ih g (by ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)))
  case negR B hp q ih => exact .negR B (d _ hp) (ih (by ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)) d)
  case conjL i f k hp q ih => exact .conjL i f k (g _ hp) (ih (by ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)) d)
  case conjR i f hp q ih => exact .conjR i f (d _ hp) (fun k => ih k g (by ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)))
  case disjL i f hp q ih => exact .disjL i f (g _ hp) (fun k => ih k (by ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)) d)
  case disjR i f k hp q ih => exact .disjR i f k (d _ hp) (ih g (by ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)))

def Child (B A : Form Atom Idx) : Prop :=
  match A with
  | .atom _ => False
  | .neg C => B = C
  | .conj _ f => ∃ k, B = f k
  | .disj _ f => ∃ k, B = f k

theorem mixStep (A : Form Atom Idx)
    (lower : ∀ {B}, Child B A → ∀ {Γ Δ},
      CFProof Atom Idx Γ (seqInsert B Δ) → CFProof Atom Idx (seqInsert B Γ) Δ →
      CFProof Atom Idx Γ Δ)
    {L R : Form Atom Idx → Prop} (h : CFProof Atom Idx L R) :
    ∀ {Γ Δ U V}, Inc L Γ → Inc R (seqInsert A Δ) → CFProof Atom Idx U V →
      Inc U (seqInsert A Γ) → Inc V Δ → CFProof Atom Idx Γ Δ := by
  induction h with
  | ax p hp hq =>
    intro Γ Δ U V g d q u v
    rcases d _ hq with e | hd
    · subst A
      exact weaken q (by ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)) v
    · exact .ax p (g _ hp) hd
  | negL B hp h ih =>
    intro Γ Δ U V g d q u v
    refine CFProof.negL B (g _ hp) (ih ?_ ?_ q ?_ ?_) <;>
      ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
  | negR B hp h ih =>
    intro Γ Δ U V g d q u v
    rcases d _ hp with e | hd
    · subst A
      have hs := And.intro g (And.intro d (And.intro u v))
      clear g d u v
      revert Γ Δ
      induction q with
      | ax p lp rp =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · exact .ax p hg (v _ rp)
      | negL C lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
          have q0 := CFProof.negL B lp qp
          apply lower (show Child B (.neg B) from rfl)
          · refine jh ⟨?_, ?_, ?_, ?_⟩ <;> ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
          · refine ih ?_ ?_ q0 ?_ ?_ <;> ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
        · refine CFProof.negL C (hg) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | negR C lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.negR C (v _ lp) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | conjL j t m lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · refine CFProof.conjL j t m (hg) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | conjR j t lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.conjR j t (v _ lp) (fun m => jh m ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | disjL j t lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · refine CFProof.disjL j t (hg) (fun m => jh m ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | disjR j t m lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.disjR j t m (v _ lp) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
    · refine CFProof.negR B (hd) (ih ?_ ?_ q ?_ ?_) <;>
      ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
  | conjL i f k hp h ih =>
    intro Γ Δ U V g d q u v
    refine CFProof.conjL i f k (g _ hp) (ih ?_ ?_ q ?_ ?_) <;>
      ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
  | conjR i f hp h ih =>
    intro Γ Δ U V g d q u v
    rcases d _ hp with e | hd
    · subst A
      have hs := And.intro g (And.intro d (And.intro u v))
      clear g d u v
      revert Γ Δ
      induction q with
      | ax p lp rp =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · exact .ax p hg (v _ rp)
      | negL C lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · refine CFProof.negL C (hg) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | negR C lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.negR C (v _ lp) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | conjL j t m lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
          have q0 := CFProof.conjL i f m lp qp
          apply lower (show Child (f m) (.conj i f) from ⟨m, rfl⟩)
          · refine ih m ?_ ?_ q0 ?_ ?_  <;> ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
          · refine jh ⟨?_, ?_, ?_, ?_⟩ <;> ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
        · refine CFProof.conjL j t m (hg) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | conjR j t lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.conjR j t (v _ lp) (fun m => jh m ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | disjL j t lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · refine CFProof.disjL j t (hg) (fun m => jh m ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | disjR j t m lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.disjR j t m (v _ lp) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
    · refine CFProof.conjR i f (hd) (fun k => ih k ?_ ?_ q ?_ ?_) <;>
      ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
  | disjL i f hp h ih =>
    intro Γ Δ U V g d q u v
    refine CFProof.disjL i f (g _ hp) (fun k => ih k ?_ ?_ q ?_ ?_) <;>
      ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
  | disjR i f k hp h ih =>
    intro Γ Δ U V g d q u v
    rcases d _ hp with e | hd
    · subst A
      have hs := And.intro g (And.intro d (And.intro u v))
      clear g d u v
      revert Γ Δ
      induction q with
      | ax p lp rp =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · exact .ax p hg (v _ rp)
      | negL C lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · refine CFProof.negL C (hg) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | negR C lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.negR C (v _ lp) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | conjL j t m lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
        · refine CFProof.conjL j t m (hg) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | conjR j t lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.conjR j t (v _ lp) (fun m => jh m ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | disjL j t lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        rcases u _ lp with e | hg
        · cases e
          have q0 := CFProof.disjL i f lp qp
          apply lower (show Child (f k) (.disj i f) from ⟨k, rfl⟩)
          · refine ih ?_ ?_ q0 ?_ ?_  <;> ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
          · refine jh k ⟨?_, ?_, ?_, ?_⟩ <;> ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
        · refine CFProof.disjL j t (hg) (fun m => jh m ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
      | disjR j t m lp qp jh =>
        intro Γ Δ hs
        rcases hs with ⟨g, d, u, v⟩
        refine CFProof.disjR j t m (v _ lp) (jh ⟨?_, ?_, ?_, ?_⟩) <;>
          ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)
    · refine CFProof.disjR i f k (hd) (ih ?_ ?_ q ?_ ?_) <;>
      ((try clear lower); (try clear ih); (try clear jh); simp only [Inc, seqInsert] at *; grind only)

theorem cut (A : Form Atom Idx) {Γ Δ : Form Atom Idx → Prop}
    (h : CFProof Atom Idx Γ (seqInsert A Δ)) (q : CFProof Atom Idx (seqInsert A Γ) Δ) :
    CFProof Atom Idx Γ Δ := by
  suffices ∀ A : Form Atom Idx, ∀ {Γ Δ : Form Atom Idx → Prop},
      CFProof Atom Idx Γ (seqInsert A Δ) → CFProof Atom Idx (seqInsert A Γ) Δ →
      CFProof Atom Idx Γ Δ from this A h q
  intro A
  induction A <;> intro Γ Δ h q <;>
    refine mixStep _ ?_ h (fun _ hx => hx) (fun _ hx => hx) q (fun _ hx => hx) (fun _ hx => hx)
  case atom => exact fun h => False.elim h
  case neg A ih =>
    intro B e
    change B = A at e
    subst B
    exact @ih
  case conj i f ih =>
    intro B e
    change ∃ k, B = f k at e
    obtain ⟨k, rfl⟩ := e
    exact fun {_ _} h q => ih k h q
  case disj i f ih =>
    intro B e
    change ∃ k, B = f k at e
    obtain ⟨k, rfl⟩ := e
    exact fun {_ _} h q => ih k h q

theorem ident {Γ Δ : Form Atom Idx → Prop} (A : Form Atom Idx) :
    Γ A → Δ A → CFProof Atom Idx Γ Δ := by
  induction A generalizing Γ Δ with
  | atom p => exact CFProof.ax p
  | neg B ih =>
    intro g d
    exact .negL B g (.negR B (Or.inr d) (ih (Or.inl rfl) (Or.inl rfl)))
  | conj i f ih =>
    intro g d
    exact .conjR i f d (fun k => .conjL i f k g (ih k (Or.inl rfl) (Or.inl rfl)))
  | disj i f ih =>
    intro g d
    exact .disjL i f g (fun k => .disjR i f k d (ih k (Or.inl rfl) (Or.inl rfl)))

theorem feed {L Γ Γ' Δ Δ' : Form Atom Idx → Prop}
    (h : ∀ x, L x → CFProof Atom Idx Γ (seqInsert x Δ))
    (g : Inc Γ Γ') (d : Inc Δ Δ') (x : Form Atom Idx) (hx : L x ∨ Γ' x) :
    CFProof Atom Idx Γ' (seqInsert x Δ') := by
  rcases hx with hx | hx
  · exact weaken (h x hx) g (by (simp only [Inc, seqInsert] at *; grind only))
  · exact ident x hx (Or.inl rfl)

theorem multiFrom {L R : Form Atom Idx → Prop} (q : CFProof Atom Idx L R) :
    ∀ {Γ Δ}, (∀ x, L x → CFProof Atom Idx Γ (seqInsert x Δ)) → Inc R Δ →
      CFProof Atom Idx Γ Δ := by
  induction q with
  | ax p lp rp =>
    intro Γ Δ h d
    exact weaken (h _ lp) (fun _ hx => hx) (by (simp only [Inc, seqInsert] at *; grind only))
  | negL B lp q ih =>
    intro Γ Δ h d
    refine cut _ (h _ lp) (.negL B (Or.inl rfl) (ih ?_ ?_))
    · intro x hx
      exact feed h (by (simp only [Inc, seqInsert] at *; grind only)) (by (simp only [Inc, seqInsert] at *; grind only)) x (Or.inl hx)
    · (simp only [Inc, seqInsert] at *; grind only)
  | negR B rp q ih =>
    intro Γ Δ h d
    refine .negR B (d _ rp) (ih ?_ d)
    intro x hx
    exact feed h (by (simp only [Inc, seqInsert] at *; grind only)) (fun _ hx => hx) x (by (simp only [seqInsert] at *; grind only))
  | conjL i f k lp q ih =>
    intro Γ Δ h d
    refine cut _ (h _ lp) (.conjL i f k (Or.inl rfl) (ih ?_ d))
    intro x hx
    exact feed h (by (simp only [Inc, seqInsert] at *; grind only)) (fun _ hx => hx) x (by (simp only [seqInsert] at *; grind only))
  | conjR i f rp q ih =>
    intro Γ Δ h d
    refine .conjR i f (d _ rp) (fun k => ih k ?_ (by (simp only [Inc, seqInsert] at *; grind only)))
    intro x hx
    exact feed h (fun _ hx => hx) (by (simp only [Inc, seqInsert] at *; grind only)) x (Or.inl hx)
  | disjL i f lp q ih =>
    intro Γ Δ h d
    refine cut _ (h _ lp) (.disjL i f (Or.inl rfl) (fun k => ih k ?_ d))
    intro x hx
    exact feed h (by (simp only [Inc, seqInsert] at *; grind only)) (fun _ hx => hx) x (by (simp only [seqInsert] at *; grind only))
  | disjR i f k rp q ih =>
    intro Γ Δ h d
    refine .disjR i f k (d _ rp) (ih ?_ (by (simp only [Inc, seqInsert] at *; grind only)))
    intro x hx
    exact feed h (fun _ hx => hx) (by (simp only [Inc, seqInsert] at *; grind only)) x (Or.inl hx)

theorem simultaneous {Γ Δ Θ Λ : Form Atom Idx → Prop} {J : Type} (A : J → Form Atom Idx)
    (h : ∀ k, CFProof Atom Idx Γ (seqInsert (A k) Δ))
    (q : CFProof Atom Idx (seqUnion (seqRange A) Θ) Λ) :
    CFProof Atom Idx (seqUnion Γ Θ) (seqUnion Δ Λ) := by
  apply multiFrom q
  · intro x hx
    rcases hx with ⟨k, rfl⟩ | hx
    · exact weaken (h k) (by (simp only [Inc, seqUnion] at *; grind only)) (by (simp only [Inc, seqUnion, seqInsert] at *; grind only))
    · exact ident x (Or.inr hx) (Or.inl rfl)
  · exact fun _ hx => Or.inr hx

theorem elimCut {Γ Δ : Form Atom Idx → Prop} (h : Proof Atom Idx Γ Δ) :
    CFProof Atom Idx Γ Δ := by
  induction h with
  | ax p g d => exact .ax p g d
  | negL B hp h ih => exact .negL B hp ih
  | negR B hp h ih => exact .negR B hp ih
  | conjL i f k hp h ih => exact .conjL i f k hp ih
  | conjR i f hp h ih => exact .conjR i f hp ih
  | disjL i f hp h ih => exact .disjL i f hp ih
  | disjR i f k hp h ih => exact .disjR i f k hp ih
  | simCut A h q ih jh => exact simultaneous A ih jh

theorem addCut {Γ Δ : Form Atom Idx → Prop} (h : CFProof Atom Idx Γ Δ) :
    Proof Atom Idx Γ Δ := by
  induction h with
  | ax p g d => exact .ax p g d
  | negL B hp h ih => exact .negL B hp ih
  | negR B hp h ih => exact .negR B hp ih
  | conjL i f k hp h ih => exact .conjL i f k hp ih
  | conjR i f hp h ih => exact .conjR i f hp ih
  | disjL i f hp h ih => exact .disjL i f hp ih
  | disjR i f k hp h ih => exact .disjR i f k hp ih

theorem subtrans {A B C : Form Atom Idx} (bc : Subform B C) :
    Subform A B → Subform A C := by
  induction bc with
  | refl => exact id
  | neg h ih => exact fun ab => .neg (ih ab)
  | conj k h ih => exact fun ab => .conj k (ih ab)
  | disj k h ih => exact fun ab => .disj k (ih ab)

theorem closeChild {A B : Form Atom Idx} (h : Child A B) : Subform A B := by
  cases B with
  | atom p => exact False.elim h
  | neg B =>
    change A = B at h
    subst A
    exact .neg (.refl B)
  | conj i f =>
    change ∃ k, A = f k at h
    obtain ⟨k, rfl⟩ := h
    exact .conj k (.refl _)
  | disj i f =>
    change ∃ k, A = f k at h
    obtain ⟨k, rfl⟩ := h
    exact .disj k (.refl _)

theorem push {P S : Form Atom Idx → Prop} {A : Form Atom Idx}
    (a : P A) (s : Inc S P) : Inc (seqInsert A S) P := by
  intro x hx
  rcases hx with rfl | hx
  · exact a
  · exact s x hx

theorem annotate {P Γ Δ : Form Atom Idx → Prop}
    (close : ∀ {A B}, Child A B → P B → P A) (h : CFProof Atom Idx Γ Δ) :
    Inc Γ P → Inc Δ P → CFProofIn Atom Idx P Γ Δ := by
  induction h <;> intro g d
  case ax p lp rp => exact .ax p (g _ lp) lp rp
  case negL B hp q ih =>
    have hb := close (show Child B (.neg B) from rfl) (g _ hp)
    exact .negL B (g _ hp) hb hp (ih g (push hb d))
  case negR B hp q ih =>
    have hb := close (show Child B (.neg B) from rfl) (d _ hp)
    exact .negR B (d _ hp) hb hp (ih (push hb g) d)
  case conjL i f k hp q ih =>
    have hk := close (show Child (f k) (.conj i f) from ⟨k, rfl⟩) (g _ hp)
    exact .conjL i f k (g _ hp) hk hp (ih (push hk g) d)
  case conjR i f hp q ih =>
    have hk := fun k => close (show Child (f k) (.conj i f) from ⟨k, rfl⟩) (d _ hp)
    exact .conjR i f (d _ hp) hk hp (fun k => ih k g (push (hk k) d))
  case disjL i f hp q ih =>
    have hk := fun k => close (show Child (f k) (.disj i f) from ⟨k, rfl⟩) (g _ hp)
    exact .disjL i f (g _ hp) hk hp (fun k => ih k (push (hk k) g) d)
  case disjR i f k hp q ih =>
    have hk := close (show Child (f k) (.disj i f) from ⟨k, rfl⟩) (d _ hp)
    exact .disjR i f k (d _ hp) hk hp (ih g (push hk d))

end OMA.P_mo_152703

open OMA.P_mo_152703

theorem OMA.solution : type_of% @OMA.S_mo_152703.main := by
  intro Atom ι Idx
  refine ⟨fun _ _ => ⟨elimCut, addCut⟩, ?_, fun _ _ => ident, ?_, ?_⟩
  · intro Γ Δ Θ Λ J A
    exact simultaneous A
  · intro Γ Δ h
    refine annotate (fun {A B} ab hb => ?_) (elimCut h)
      (fun x hx => ⟨x, Or.inl hx, .refl x⟩) (fun x hx => ⟨x, Or.inr hx, .refl x⟩)
    obtain ⟨C, hc, bc⟩ := hb
    exact ⟨C, hc, subtrans bc (closeChild ab)⟩
  · intro h
    have q := elimCut h
    cases q <;> assumption
