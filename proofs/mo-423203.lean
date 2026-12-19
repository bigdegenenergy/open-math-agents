import OMAStatements.S_mo_423203

open OMA.S_mo_423203
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace OMA.P_mo_423203

variable {C D : Type 1} [Category.{0} C] [Abelian C] [Category.{0} D]

lemma valid_mono {V W : C → Prop} (h : ∀ Z, V Z → W Z)
    {X : C} (p : Row C X) (hp : valid V p) : valid W p := by
  induction p with
  | nil => trivial
  | snoc q d ih =>
    exact ⟨ih hp.1, h _ hp.2.1, hp.2.2⟩

lemma fits_of_lift {L A B : C} (p : Row C L) {d : L ⟶ A}
    {e : A ⟶ B} {k : L ⟶ kernel e}
    (hd : fits p d) (hk : k ≫ kernel.ι e = d) : fits p k := by
  cases p with
  | nil => trivial
  | snoc q a =>
    change a ≫ d = 0 at hd
    change a ≫ k = 0
    apply (cancel_mono (kernel.ι e)).mp
    simpa only [Category.assoc, hk, zero_comp] using hd

lemma shorten {n : ℕ} (G : Geometry C D n) (m i : ℕ)
    (X : C) (p : Row C X) (hm : length p = m) (hi : m + i = n + 1) (hib : i ≤ n)
    (hp : valid (G.V i) p) :
    ∃ K, G.V n K ∧ Nonempty (G.R p ≅ G.R (single K)) := by
  induction m generalizing i X with
  | zero => omega
  | succ m ih =>
    cases p with
    | nil => simp [length] at hm
    | @snoc A B q e =>
      have hq : length q = m := by simpa [length] using hm
      cases q with
      | nil =>
        have hin : i = n := by simp [length] at hq; omega
        have he : e = 0 := (isZero_zero C).eq_of_src _ _
        subst i
        subst e
        exact ⟨X, hp.2.1, ⟨Iso.refl _⟩⟩
      | @snoc L A p d =>
        have him : i < n := by simp only [length] at hq; omega
        have hA : G.V i A := hp.1.2.1
        have hB : G.V i X := hp.2.1
        have hde : d ≫ e = 0 := hp.2.2
        obtain ⟨T, hT, hdead, u, hu⟩ := G.coordinates i him X hB
        letI : Epi u := hu
        let f := biprod.desc e u
        have hf : Epi f := by dsimp [f]; infer_instance
        have hdf : (d ≫ biprod.inl) ≫ f = 0 := by
          simpa only [Category.assoc, f, biprod.inl_desc] using hde
        let k := kernel.lift f (d ≫ biprod.inl) hdf
        have hk : k ≫ kernel.ι f = d ≫ biprod.inl := kernel.lift_ι _ _ _
        have hd' : fits p (d ≫ (biprod.inl : A ⟶ A ⊞ T)) := by
          have hd : fits p d := hp.1.2.2
          cases p with
          | nil => trivial
          | snoc r a =>
            change a ≫ d = 0 at hd
            change a ≫ (d ≫ biprod.inl) = 0
            rw [← Category.assoc, hd, zero_comp]
        have hp' : valid (G.V (i+1)) (p.snoc k) :=
          ⟨valid_mono (fun Z => G.next i Z) p hp.1.1,
            G.ker (i+1) _ _ f (G.sum (i+1) A T (G.next i A hA) hT)
              (G.next i X hB) hf, fits_of_lift p hd' hk⟩
        have hlen : length (p.snoc k) = m := hq
        obtain ⟨K, hK, ⟨tail⟩⟩ := ih (i+1) _ (p.snoc k) hlen (by omega) (by omega) hp'
        obtain ⟨added⟩ := G.add p d e u hdead
          (valid_mono (fun _ _ => trivial) ((p.snoc d).snoc e) hp)
        have hvalid : valid (fun _ => True) ((p.snoc (d ≫ biprod.inl)).snoc f) :=
          ⟨⟨valid_mono (fun _ _ => trivial) p hp.1.1, trivial, hd'⟩, trivial, hdf⟩
        obtain ⟨truncated⟩ := G.truncate p (d ≫ biprod.inl) f k hf hvalid hk
        exact ⟨K, hK, ⟨added.trans (truncated.trans tail)⟩⟩

end OMA.P_mo_423203

theorem OMA.solution : type_of% @OMA.S_mo_423203.main := by
  intro C D _ _ _ n G Lines direct realize X p hlen hp
  obtain ⟨K, hK, ⟨reduce⟩⟩ :=
    OMA.P_mo_423203.shorten G (length p) 0 X p rfl (by simpa using hlen) (Nat.zero_le _) hp
  obtain ⟨l, ⟨line⟩⟩ := realize K hK
  exact ⟨K, l, hK, ⟨reduce⟩, ⟨reduce.trans line⟩⟩
