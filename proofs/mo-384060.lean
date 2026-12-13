import OMAStatements.S_mo_384060
import Mathlib.Tactic

open OMA.S_mo_384060

namespace OMA.P_mo_384060

variable {T : TriCat} {S : T.Obj → Prop}

lemma left_eq (t : TStructure T) (X : T.Obj) :
    t.U X ↔ ∀ Y, t.V Y → T.HomZero X (T.unshift Y) := by
  refine ⟨fun hx Y hy => t.orth X Y hx hy, fun h => ?_⟩
  obtain ⟨A, B, ha, hb, tr⟩ := t.trunc X
  have hz := T.tri_hom_left X (T.unshift B) (T.shift A) (T.unshift B)
    (T.tri_rot A X (T.unshift B) tr) (h B hb) (t.orth _ _ (t.U_shift A ha) hb)
  exact T.tri_eq_of_zero_right A X (T.unshift B) tr hz ▸ ha

lemma right_test (t : TStructure T) {Y A B : T.Obj} (ha : t.U A) (hb : t.V B)
    (tr : T.DistTri A (T.unshift Y) (T.unshift B))
    (h : T.HomZero (T.shift A) Y) : t.V Y := by
  have hx : T.HomZero A (T.unshift Y) := (T.hom_shift _ _).mp (by simpa [T.shift_unshift] using h)
  have hz := T.tri_hom_right (T.unshift (T.unshift B)) A (T.unshift Y) A
    (T.tri_rot_inv A (T.unshift Y) (T.unshift B) tr)
    (t.orth _ _ ha (t.V_unshift B hb)) hx
  have he := congrArg T.shift (T.tri_eq_of_zero_left A (T.unshift Y) (T.unshift B) tr hz)
  rw [T.shift_unshift, T.shift_unshift] at he
  exact he.symm ▸ hb

lemma right_eq (t : TStructure T) (Y : T.Obj) :
    t.V Y ↔ ∀ X, t.U X → T.HomZero (T.shift X) Y := by
  refine ⟨fun hy X hx => ?_, fun h => ?_⟩
  · simpa [T.shift_unshift] using (T.hom_shift X (T.unshift Y)).mpr (t.orth X Y hx hy)
  · obtain ⟨A, B, ha, hb, tr⟩ := t.trunc (T.unshift Y)
    exact right_test t ha hb tr (h A ha)

lemma agrees (t : TStructure T) (s : SubTStructure T S)
    (hs : ∀ C, S C → S (T.unshift C)) :
    Extends t s ↔ ∀ C, S C → ∀ A B, s.U₀ A → s.V₀ B →
      T.DistTri A C (T.unshift B) → t.U A ∧ t.V B := by
  refine ⟨fun h C hc A B ha hb _ => ⟨(h.1 A (s.U₀_sub A ha)).mpr ha,
    (h.2 B (s.V₀_sub B hb)).mpr hb⟩, fun h => ⟨?_, ?_⟩⟩
  · intro C hc
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨A, B, ha, hb, tr⟩ := s.trunc₀ C hc
      obtain ⟨hua, hvb⟩ := h C hc A B ha hb tr
      have hz := T.tri_hom_left C (T.unshift B) (T.shift A) (T.unshift B)
        (T.tri_rot A C (T.unshift B) tr) (t.orth _ _ hu hvb)
        (t.orth _ _ (t.U_shift A hua) hvb)
      exact T.tri_eq_of_zero_right A C (T.unshift B) tr hz ▸ ha
    · obtain ⟨A, B, ha, hb, tr⟩ := s.trunc₀ C hc
      have hz := T.tri_hom_left C (T.unshift B) (T.shift A) (T.unshift B)
        (T.tri_rot A C (T.unshift B) tr) (s.orth₀ _ _ hu hb)
        (s.orth₀ _ _ (s.U₀_shift A ha) hb)
      exact T.tri_eq_of_zero_right A C (T.unshift B) tr hz ▸ (h C hc A B ha hb tr).1
  · intro C hc
    obtain ⟨A, B, ha, hb, tr⟩ := s.trunc₀ (T.unshift C) (hs C hc)
    obtain ⟨hua, hvb⟩ := h _ (hs C hc) A B ha hb tr
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have hz := T.tri_hom_right (T.unshift (T.unshift B)) A (T.unshift C) A
        (T.tri_rot_inv _ _ _ tr)
        (s.orth₀ _ _ ha (s.V₀_unshift B hb)) (t.orth _ _ hua hv)
      have he := congrArg T.shift (T.tri_eq_of_zero_left _ _ _ tr hz)
      rw [T.shift_unshift, T.shift_unshift] at he
      exact he.symm ▸ hb
    · exact right_test t hua hvb tr (by
        simpa [T.shift_unshift] using (T.hom_shift A (T.unshift C)).mpr (s.orth₀ _ _ ha hv))

lemma upper (s : SubTStructure T S) (t : TStructure T) (he : Extends t s)
    {Y : T.Obj} (hy : t.V Y) : Vcg s Y :=
  fun C hc => (right_eq t Y).mp hy C ((he.1 C (s.U₀_sub C hc)).mpr hc)

lemma lower (s : SubTStructure T S) (t : TStructure T) (ht : IsSmashing t)
    (he : Extends t s) {Y : T.Obj} (hy : Vmin s Y) : t.V Y := by
  induction hy with
  | of_base h => exact (he.2 _ (s.V₀_sub _ h)).mpr h
  | of_unshift _ ih => exact t.V_unshift _ ih
  | of_ext tr _ _ hA hC =>
    exact (right_eq t _).mpr fun X hx =>
      T.tri_hom_right _ _ _ _ tr ((right_eq t _).mp hA X hx) ((right_eq t _).mp hC X hx)
  | of_coprod _ ih => exact ht _ _ ih

lemma unique (s : SubTStructure T S) (h : ∀ Y, Vcg s Y → Vmin s Y)
    (t₁ t₂ : TStructure T) (hs₁ : IsSmashing t₁) (he₁ : Extends t₁ s)
    (hs₂ : IsSmashing t₂) (he₂ : Extends t₂ s) : TStructEq t₁ t₂ := by
  have hv : ∀ Y, t₁.V Y ↔ t₂.V Y := fun Y =>
    ⟨fun hy => lower s t₂ hs₂ he₂ (h Y (upper s t₁ he₁ hy)),
     fun hy => lower s t₁ hs₁ he₁ (h Y (upper s t₂ he₂ hy))⟩
  exact ⟨fun X => ⟨fun hx => (left_eq t₂ X).mpr fun Y hy => t₁.orth X Y hx ((hv Y).mpr hy),
    fun hx => (left_eq t₁ X).mpr fun Y hy => t₂.orth X Y hx ((hv Y).mp hy)⟩, hv⟩

def H (x y : Fin 3) : Prop := x = 0 ∨ y = 0 ∨ (x = 1 ∧ y = 2)
def D (a b c : Fin 3) : Prop :=
  (a = b ∧ c = 0) ∨ (b = c ∧ a = 0) ∨ (c = a ∧ b = 0)

noncomputable def cp (I : Type) (f : I → Fin 3) : Fin 3 := by
  classical
  exact if ∃ i, f i = 2 then 2 else if ∃ i, f i = 1 then 1 else 0

lemma cp_cases {I : Type} (f : I → Fin 3) :
    (cp I f = 2 ∧ (∃ i, f i = 2)) ∨
    (cp I f = 1 ∧ (∃ i, f i = 1) ∧ (∀ i, f i ≠ 2)) ∨
    (cp I f = 0 ∧ ∀ i, f i = 0) := by
  classical
  unfold cp
  split_ifs with h₂ h₁
  · exact Or.inl ⟨rfl, h₂⟩
  · exact Or.inr (Or.inl ⟨rfl, h₁, fun i hi => h₂ ⟨i, hi⟩⟩)
  · exact Or.inr (Or.inr ⟨rfl, fun i => by
      have h1 : f i ≠ 1 := fun hi => h₁ ⟨i, hi⟩
      have h2 : f i ≠ 2 := fun hi => h₂ ⟨i, hi⟩
      omega⟩)

noncomputable abbrev toy : TriCat where
  Obj := Fin 3
  zero := 0
  shift := id
  unshift := id
  HomZero := H
  DistTri := D
  Coprod := cp
  shift_unshift := fun _ => rfl
  unshift_shift := fun _ => rfl
  shift_zero := rfl
  hom_zero_left := fun _ => Or.inl rfl
  hom_zero_right := fun _ => Or.inr (Or.inl rfl)
  hom_shift := fun _ _ => Iff.rfl
  tri_rot := by intro a b c; dsimp [id, D]; grind
  tri_rot_inv := by intro a b c; dsimp [id, D]; grind
  tri_triv_l := fun _ => Or.inl ⟨rfl, rfl⟩
  tri_triv_r := fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)
  tri_hom_left := by intro a b c w; unfold D H; grind
  tri_hom_right := by intro a b c w; unfold D H; grind
  tri_eq_of_zero_right := by intro a b c; unfold D H; grind
  tri_eq_of_zero_left := by intro a b c; unfold D H; grind
  hom_coprod_left := by
    intro I f w
    rcases cp_cases f with ⟨e, i, hi⟩ | ⟨e, ⟨i, hi⟩, hn⟩ | ⟨e, hz⟩
    · rw [e]
      simp [H]
      exact ⟨fun h j => by simp [h], fun h => by simpa [hi] using h i⟩
    · rw [e]
      exact ⟨fun h j => by
        have hj : f j = 0 ∨ f j = 1 := by have := hn j; omega
        rcases hj with hj | hj
        · simp [H, hj]
        · simpa [hj] using h, fun h => by simpa [hi] using h i⟩
    · simp [e, H, hz]

def base (x : toy.Obj) : Prop := x = 0 ∨ x = 2

lemma generated : IsCompactlyGenerated toy base := by
  constructor
  · intro C hc I f
    change H C (cp I f) ↔ ∀ i, H C (f i)
    rcases hc with hc | hc
    · simp [H, hc]
    · rcases cp_cases f with ⟨e, i, hi⟩ | ⟨e, ⟨i, hi⟩, _⟩ | ⟨e, hz⟩
      · simp [H, hc, e]; exact ⟨i, by simp [hi]⟩
      · simp [H, hc, e]; exact ⟨i, by simp [hi]⟩
      · simp [H, hc, e, hz]
  · intro Y hy
    have h := hy 2 (Or.inr rfl)
    change H 2 Y at h
    have hz : Y = 0 := by simpa [H] using h
    exact Or.inr (Or.inl hz)

noncomputable abbrev posSub : SubTStructure toy base where
  U₀ := base
  V₀ := fun x => x = 0
  U₀_sub := fun _ h => h
  V₀_sub := fun _ h => Or.inl h
  U₀_shift := fun _ h => h
  V₀_unshift := fun _ h => h
  orth₀ := fun _ _ _ h => Or.inr (Or.inl h)
  trunc₀ := fun x h => ⟨x, 0, h, rfl, toy.tri_triv_l x⟩

noncomputable abbrev pos : TStructure toy where
  U := fun _ => True
  V := fun x => x = 0
  U_shift := fun _ h => h
  V_unshift := fun _ h => h
  orth := fun _ _ _ h => Or.inr (Or.inl h)
  trunc := fun x => ⟨x, 0, trivial, rfl, toy.tri_triv_l x⟩

noncomputable abbrev negSub : SubTStructure toy base where
  U₀ := fun x => x = 0
  V₀ := base
  U₀_sub := fun _ h => Or.inl h
  V₀_sub := fun _ h => h
  U₀_shift := fun _ h => h
  V₀_unshift := fun _ h => h
  orth₀ := fun _ _ h _ => Or.inl h
  trunc₀ := fun x h => ⟨0, x, rfl, h, toy.tri_triv_r x⟩

noncomputable abbrev neg₁ : TStructure toy where
  U := fun x => x = 0
  V := fun _ => True
  U_shift := fun _ h => h
  V_unshift := fun _ h => h
  orth := fun _ _ h _ => Or.inl h
  trunc := fun x => ⟨0, x, rfl, trivial, toy.tri_triv_r x⟩

noncomputable abbrev neg₂ : TStructure toy where
  U := fun x => x = 0 ∨ x = 1
  V := base
  U_shift := fun _ h => h
  V_unshift := fun _ h => h
  orth := by
    intro x y hx hy
    change H x y
    unfold base at hy
    unfold H
    grind
  trunc := by
    intro x
    change Fin 3 at x
    by_cases h : x = 2
    · exact ⟨0, x, Or.inl rfl, Or.inr h, toy.tri_triv_r x⟩
    · have hx : x = 0 ∨ x = 1 := by change x ≠ (2 : Fin 3) at h; omega
      exact ⟨x, 0, hx, Or.inl rfl, toy.tri_triv_l x⟩

end OMA.P_mo_384060

open OMA.P_mo_384060

theorem OMA.solution : type_of% @OMA.S_mo_384060.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T t
    refine ⟨left_eq t, right_eq t, ?_, ?_⟩
    · intro I f hf
      exact (left_eq t _).mpr fun Y hy =>
        (T.hom_coprod_left I f _).mpr fun i => t.orth _ _ (hf i) hy
    · intro S s hs
      exact agrees t s hs
  · intro T S s hc hs
    constructor
    · intro I f hf C hC
      exact (hc _ (hs _ (s.U₀_sub _ hC)) I f).mpr fun i => hf i C hC
    · intro t ht he
      exact ⟨fun X hx => (left_eq t X).mpr fun Y hy => hx Y (upper s t he hy),
        fun X hx Y hy => t.orth X Y hx (lower s t ht he hy),
        fun _ => lower s t ht he, fun _ => upper s t he⟩
  · intro T S s
    refine ⟨unique s, ?_⟩
    intro tc tm hc hm hsc hec hsm hem
    exact ⟨fun hu Y => (hc Y).symm.trans (((hu tc tm hsc hec hsm hem).2 Y).trans (hm Y)),
      fun h => unique s (fun Y => (h Y).mp)⟩
  · refine ⟨toy, base, posSub, pos, generated, ?_, ?_, ?_⟩
    · intro I f hf
      change cp I f = 0
      change ∀ i, f i = 0 at hf
      rcases cp_cases f with ⟨_, i, hi⟩ | ⟨_, ⟨i, hi⟩, _⟩ | ⟨h, _⟩
      · have h : (2 : Fin 3) = 0 := hi.symm.trans (hf i)
        contradiction
      · have h : (1 : Fin 3) = 0 := hi.symm.trans (hf i)
        contradiction
      · exact h
    · exact ⟨fun _ h => ⟨fun _ => h, fun _ => trivial⟩, fun _ _ => Iff.rfl⟩
    · intro t ht he
      have hv : ∀ Y, t.V Y ↔ pos.V Y := by
        intro Y
        refine ⟨fun hy => ?_, fun hy => ?_⟩
        · have hh := upper posSub t he hy 2 (Or.inr rfl)
          change H 2 Y at hh
          simpa [H] using hh
        · exact (he.2 Y (Or.inl hy)).mpr hy
      exact ⟨fun X => ⟨fun _ => trivial, fun _ => (left_eq t X).mpr fun Y hy =>
        pos.orth _ _ trivial ((hv Y).mp hy)⟩, hv⟩
  · refine ⟨toy, base, negSub, neg₁, neg₂, generated, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun _ _ _ => trivial
    · exact ⟨fun _ _ => Iff.rfl, fun _ h => ⟨fun _ => h, fun _ => trivial⟩⟩
    · intro I f hf
      change base (cp I f)
      rcases cp_cases f with ⟨e, _⟩ | ⟨e, ⟨i, hi⟩, _⟩ | ⟨e, _⟩
      · exact Or.inr e
      · have h := hf i
        change base (f i) at h
        simp [base, hi] at h
      · exact Or.inl e
    · refine ⟨fun X h => ⟨fun hu => ?_, Or.inl⟩, fun _ _ => Iff.rfl⟩
      change X = 0 ∨ X = 2 at h
      change X = 0 ∨ X = 1 at hu
      change X = 0
      grind
    · intro he
      have h := (he.1 1).mpr (Or.inr rfl)
      change (1 : Fin 3) = 0 at h
      omega
