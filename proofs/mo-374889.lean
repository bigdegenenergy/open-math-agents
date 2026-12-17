import OMAStatements.S_mo_374889

open OMA.S_mo_374889

namespace OMA.P_mo_374889

theorem qexact {α : Type} {r : α → α → Prop} (hrefl : ∀ a, r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c) (hsymm : ∀ a b, r a b → r b a)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  have key : r a a = r a b :=
    congrArg (Quot.lift (fun x => r a x) (fun x y hxy => propext
      ⟨fun h1 => htrans _ _ _ h1 hxy, fun h1 => htrans _ _ _ h1 (hsymm _ _ hxy)⟩)) h
  exact key ▸ hrefl a

theorem diffeo_refl (S : SmoothingSystem) (s : S.Smooth) : Diffeo S s s :=
  ⟨S.one, S.one_act s⟩

theorem diffeo_symm (S : SmoothingSystem) {s t : S.Smooth} (h : Diffeo S s t) :
    Diffeo S t s := by
  obtain ⟨g, hg⟩ := h
  exact ⟨S.inv g, by rw [← hg, ← S.mul_act, S.inv_mul, S.one_act]⟩

theorem diffeo_trans (S : SmoothingSystem) {a b c : S.Smooth} (h1 : Diffeo S a b)
    (h2 : Diffeo S b c) : Diffeo S a c := by
  obtain ⟨g, hg⟩ := h1
  obtain ⟨h, hh⟩ := h2
  exact ⟨S.mul h g, by rw [S.mul_act, hg, hh]⟩

theorem diffeo_exact (S : SmoothingSystem) {a b : S.Smooth}
    (h : Quot.mk (Diffeo S) a = Quot.mk (Diffeo S) b) : Diffeo S a b :=
  qexact (diffeo_refl S) (fun _ _ _ h1 h2 => diffeo_trans S h1 h2)
    (fun _ _ h1 => diffeo_symm S h1) h

theorem conc_exact (S : SmoothingSystem) {a b : S.Smooth}
    (h : Quot.mk S.Concordant a = Quot.mk S.Concordant b) : S.Concordant a b :=
  qexact S.conc_refl S.conc_trans S.conc_symm h

theorem conc_of_diffeo (S : SmoothingSystem) (htriv : TrivialTopMCG S) {a b : S.Smooth}
    (h : Diffeo S a b) : S.Concordant a b := by
  obtain ⟨g, hg⟩ := h
  subst hg
  exact S.conc_of_topConc g a (htriv g)

theorem rev_d (S : SmoothingSystem) (R : OrientationReversal S) {a b : S.Smooth}
    (h : Diffeo S a b) : Diffeo S (R.rev a) (R.rev b) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := R.rev_diffeo g a
  exact ⟨g', by rw [hg', hg]⟩

theorem ud_refl (S : SmoothingSystem) (R : OrientationReversal S) (a : S.Smooth) :
    UnorientedDiffeo S R a a := Or.inl (diffeo_refl S a)

theorem ud_symm (S : SmoothingSystem) (R : OrientationReversal S) (a b : S.Smooth)
    (h : UnorientedDiffeo S R a b) : UnorientedDiffeo S R b a := by
  rcases h with h | h
  · exact Or.inl (diffeo_symm S h)
  · have h2 := rev_d S R h
    rw [R.rev_involution] at h2
    exact Or.inr (diffeo_symm S h2)

theorem ud_trans (S : SmoothingSystem) (R : OrientationReversal S) (a b c : S.Smooth)
    (h1 : UnorientedDiffeo S R a b) (h2 : UnorientedDiffeo S R b c) :
    UnorientedDiffeo S R a c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (diffeo_trans S h1 h2)
  · exact Or.inr (diffeo_trans S (rev_d S R h1) h2)
  · exact Or.inr (diffeo_trans S h1 h2)
  · have h3 := rev_d S R h1
    rw [R.rev_involution] at h3
    exact Or.inl (diffeo_trans S h3 h2)

theorem ud_exact (S : SmoothingSystem) (R : OrientationReversal S) {a b : S.Smooth}
    (h : Quot.mk (UnorientedDiffeo S R) a = Quot.mk (UnorientedDiffeo S R) b) :
    UnorientedDiffeo S R a b :=
  qexact (ud_refl S R) (ud_trans S R) (ud_symm S R) h

def concOfDiffeo (S : SmoothingSystem) (htriv : TrivialTopMCG S) :
    DiffeoClasses S → ConcClasses S :=
  Quot.lift (fun s => Quot.mk S.Concordant s)
    (fun _ _ h => Quot.sound (conc_of_diffeo S htriv h))

theorem part1 (S : SmoothingSystem) (hHC : HCobordism S) :
    (∀ d : DiffeoClasses S, ∃ c : ConcClasses S, concToDiffeo S hHC c = d) ∧
      (∀ c₁ c₂ : ConcClasses S,
        concToDiffeo S hHC c₁ = concToDiffeo S hHC c₂ ↔
          ∃ m : TopMCG S, mcgAct S m c₁ = c₂) := by
  refine ⟨?_, ?_⟩
  · intro d
    obtain ⟨s, rfl⟩ := Quot.exists_rep d
    exact ⟨Quot.mk _ s, rfl⟩
  · intro c₁ c₂
    obtain ⟨s₁, rfl⟩ := Quot.exists_rep c₁
    obtain ⟨s₂, rfl⟩ := Quot.exists_rep c₂
    constructor
    · intro h
      obtain ⟨g, hg⟩ := diffeo_exact S (a := s₁) (b := s₂) h
      refine ⟨Quot.mk _ g, ?_⟩
      show Quot.mk S.Concordant (S.act g s₁) = Quot.mk S.Concordant s₂
      rw [hg]
    · rintro ⟨m, hm⟩
      obtain ⟨g, rfl⟩ := Quot.exists_rep m
      have hc : S.Concordant (S.act g s₁) s₂ := conc_exact S (a := S.act g s₁) (b := s₂) hm
      obtain ⟨g', hg'⟩ := hHC _ _ hc
      have hd : Diffeo S s₁ s₂ := ⟨S.mul g' g, by rw [S.mul_act]; exact hg'⟩
      exact Quot.sound hd

theorem conc_iff (S : SmoothingSystem) (hHC : HCobordism S) (htriv : TrivialTopMCG S) :
    ∀ s₁ s₂ : S.Smooth, S.Concordant s₁ s₂ ↔ Diffeo S s₁ s₂ :=
  fun _ _ => ⟨hHC _ _, conc_of_diffeo S htriv⟩

theorem left_inv (S : SmoothingSystem) (hHC : HCobordism S) (htriv : TrivialTopMCG S)
    (d : DiffeoClasses S) : concToDiffeo S hHC (concOfDiffeo S htriv d) = d := by
  obtain ⟨s, rfl⟩ := Quot.exists_rep d
  rfl

theorem right_inv (S : SmoothingSystem) (hHC : HCobordism S) (htriv : TrivialTopMCG S)
    (c : ConcClasses S) : concOfDiffeo S htriv (concToDiffeo S hHC c) = c := by
  obtain ⟨s, rfl⟩ := Quot.exists_rep c
  rfl

theorem bij (S : SmoothingSystem) (hHC : HCobordism S) (htriv : TrivialTopMCG S) :
    IsBijective (concToDiffeo S hHC) := by
  refine ⟨fun x y h => ?_, (part1 S hHC).1⟩
  have := congrArg (concOfDiffeo S htriv) h
  rwa [right_inv, right_inv] at this

theorem part3a (S : SmoothingSystem) (hHC : HCobordism S) (htriv : TrivialTopMCG S)
    (k : Nat) (hk : HasCard (DiffeoClasses S) k) : HasCard (ConcClasses S) k := by
  obtain ⟨e, he_inj, he_surj⟩ := hk
  refine ⟨fun i => concOfDiffeo S htriv (e i), fun x y hxy => he_inj x y ?_, fun c => ?_⟩
  · have := congrArg (concToDiffeo S hHC) hxy
    rwa [left_inv, left_inv] at this
  · obtain ⟨x, hx⟩ := he_surj (concToDiffeo S hHC c)
    refine ⟨x, ?_⟩
    show concOfDiffeo S htriv (e x) = c
    rw [hx, right_inv]

theorem part3b (S : SmoothingSystem) (htriv : TrivialTopMCG S)
    (R : OrientationReversal S) (k : Nat)
    (hk : IsFiniteCovered (UnorientedDiffeoClasses S R) k) :
    IsFiniteCovered (ConcClasses S) (2 * k) := by
  obtain ⟨f, hf⟩ := hk
  let rep : Fin k → S.Smooth := fun i => Classical.choose (Quot.exists_rep (f i))
  have hrep : ∀ i, Quot.mk (UnorientedDiffeo S R) (rep i) = f i :=
    fun i => Classical.choose_spec (Quot.exists_rep (f i))
  refine ⟨fun j => if h : j.val < k then Quot.mk S.Concordant (rep ⟨j.val, h⟩)
      else Quot.mk S.Concordant (R.rev (rep ⟨j.val - k, by have := j.isLt; omega⟩)), ?_⟩
  intro c
  obtain ⟨s, rfl⟩ := Quot.exists_rep c
  obtain ⟨i, hi⟩ := hf (Quot.mk _ s)
  have hu : UnorientedDiffeo S R (rep i) s := ud_exact S R ((hrep i).trans hi)
  rcases hu with hd | hd
  · refine ⟨⟨i.val, by have := i.isLt; omega⟩, ?_⟩
    refine (dif_pos i.isLt).trans ?_
    exact Quot.sound (conc_of_diffeo S htriv hd)
  · refine ⟨⟨k + i.val, by have := i.isLt; omega⟩, ?_⟩
    refine (dif_neg (show ¬ (k + i.val < k) by omega)).trans ?_
    · have key : ∀ t : Fin k, t = i →
          Quot.mk S.Concordant (R.rev (rep t)) = Quot.mk S.Concordant s := by
        intro t ht
        subst ht
        exact Quot.sound (conc_of_diffeo S htriv hd)
      exact key _ (Fin.ext (by simp))

abbrev S4 : SmoothingSystem where
  Smooth := Fin 28
  Homeo := Unit
  one := ()
  mul _ _ := ()
  inv _ := ()
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul _ := rfl
  mul_inv _ := rfl
  act _ s := s
  one_act _ := rfl
  mul_act _ _ _ := rfl
  IsTopConcordant _ := True
  topConc_one := trivial
  topConc_mul _ _ _ _ := trivial
  topConc_inv _ _ := trivial
  topConc_conj _ _ _ := trivial
  Concordant a b := a = b
  conc_refl _ := rfl
  conc_symm _ _ h := h.symm
  conc_trans _ _ _ h1 h2 := h1.trans h2
  conc_of_topConc _ _ _ := rfl
  conc_act _ _ _ h := h

abbrev R4 : OrientationReversal S4 where
  rev := fun s => Fin.rev s
  rev_involution := fun s => Fin.rev_rev s
  rev_conc _ _ h := congrArg Fin.rev h
  rev_diffeo _ _ := ⟨(), rfl⟩

abbrev S5 : SmoothingSystem where
  Smooth := Bool
  Homeo := Bool
  one := false
  mul a b := xor a b
  inv a := a
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul a := by cases a <;> rfl
  mul_inv a := by cases a <;> rfl
  act g s := xor g s
  one_act s := by cases s <;> rfl
  mul_act g h s := by cases g <;> cases h <;> cases s <;> rfl
  IsTopConcordant g := g = false
  topConc_one := rfl
  topConc_mul g h hg hh := by subst hg; subst hh; rfl
  topConc_inv _ hg := hg
  topConc_conj g h hh := by subst hh; cases g <;> rfl
  Concordant a b := a = b
  conc_refl _ := rfl
  conc_symm _ _ h := h.symm
  conc_trans _ _ _ h1 h2 := h1.trans h2
  conc_of_topConc g s hg := by subst hg; cases s <;> rfl
  conc_act g _ _ h := congrArg (fun s => xor g s) h

theorem part4 : ∃ (S : SmoothingSystem) (R : OrientationReversal S),
      HCobordism S ∧ TrivialTopMCG S ∧
      HasCard (ConcClasses S) 28 ∧ HasCard (DiffeoClasses S) 28 ∧
      IsFiniteCovered (UnorientedDiffeoClasses S R) 15 ∧
      ∃ s₁ s₂ : S.Smooth, UnorientedDiffeo S R s₁ s₂ ∧ ¬ S.Concordant s₁ s₂ := by
  refine ⟨S4, R4, fun _ _ h => ⟨(), h⟩, fun _ => trivial, ?_, ?_, ?_,
    ⟨(0 : Fin 28), (27 : Fin 28), Or.inr ⟨(), by decide⟩, fun h => absurd (h : (0 : Fin 28) = 27) (by decide)⟩⟩
  · refine ⟨fun i => Quot.mk _ i, fun x y h => conc_exact S4 h, fun c => ?_⟩
    obtain ⟨s, rfl⟩ := Quot.exists_rep c
    exact ⟨s, rfl⟩
  · refine ⟨fun i => Quot.mk _ i, fun x y h => ?_, fun c => ?_⟩
    · obtain ⟨_, h2⟩ := diffeo_exact S4 h
      exact h2
    · obtain ⟨s, rfl⟩ := Quot.exists_rep c
      exact ⟨s, rfl⟩
  · refine ⟨fun i => Quot.mk _ (⟨i.val, by have := i.isLt; omega⟩ : Fin 28), fun c => ?_⟩
    obtain ⟨s, rfl⟩ := Quot.exists_rep c
    rcases s with ⟨n, hn⟩
    by_cases h : n < 15
    · exact ⟨⟨n, h⟩, rfl⟩
    · refine ⟨⟨27 - n, by omega⟩, ?_⟩
      apply Quot.sound
      refine Or.inr ⟨(), ?_⟩
      show Fin.rev (⟨27 - n, by omega⟩ : Fin 28) = ⟨n, hn⟩
      apply Fin.ext
      simp only [Fin.val_rev]
      omega

theorem part5 : ∃ S : SmoothingSystem,
      HCobordism S ∧ ¬ TrivialTopMCG S ∧
      ∃ s₁ s₂ : S.Smooth, Diffeo S s₁ s₂ ∧ ¬ S.Concordant s₁ s₂ := by
  refine ⟨S5, fun s₁ s₂ h => ⟨false, ?_⟩, fun h => absurd (h true : true = false) (by decide),
    false, true, ⟨true, rfl⟩, fun h => absurd (h : false = true) (by decide)⟩
  show xor false s₁ = s₂
  rw [← h]
  cases s₁ <;> rfl

end OMA.P_mo_374889

open OMA.P_mo_374889 in
theorem OMA.solution : type_of% @OMA.S_mo_374889.main := by
  refine ⟨part1, fun S hHC htriv => ⟨conc_iff S hHC htriv, bij S hHC htriv⟩,
    fun S hHC htriv => ⟨part3a S hHC htriv, part3b S htriv⟩, part4, part5⟩
