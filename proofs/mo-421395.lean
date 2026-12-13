import OMAStatements.S_mo_421395

open OMA.S_mo_421395

namespace OMA.P_mo_421395

abbrev Diagram (k n : ℕ) :=
  {l : Fin k → ℕ // (∀ i, l i ≤ n - k) ∧ Antitone l}

abbrev Subset (k n : ℕ) := {s : Finset (Fin n) // s.card = k}

def tuple {k n : ℕ} (hkn : k ≤ n) (l : Diagram k n) (i : Fin k) : Fin n :=
  ⟨l.val (Fin.rev i) + i.val, by
    have := l.property.1 (Fin.rev i)
    omega⟩

theorem tuple_strictMono {k n : ℕ} (hkn : k ≤ n) (l : Diagram k n) :
    StrictMono (tuple hkn l) := by
  intro i j hij
  have hrev : Fin.rev j ≤ Fin.rev i := by
    simp only [Fin.le_def, Fin.val_rev]
    have hij' : i.val < j.val := hij
    omega
  have hl := l.property.2 hrev
  have hij' : i.val < j.val := hij
  change l.val (Fin.rev i) + i.val < l.val (Fin.rev j) + j.val
  omega

def ordered {k n : ℕ} (s : Subset k n) : Fin k → Fin n :=
  s.val.orderEmbOfFin s.property

theorem tuple_eq_ordered {k n : ℕ} (hkn : k ≤ n) (l : Diagram k n) :
    tuple hkn l = ordered (youngToSubset hkn l) := by
  apply Finset.orderEmbOfFin_unique (youngToSubset hkn l).property
  · intro i
    change tuple hkn l i ∈ Finset.univ.image (tuple hkn l)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  · exact tuple_strictMono hkn l

theorem gap {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f) (d : ℕ)
    (i j : Fin k) (h : j.val = i.val + d) : (f i).val + d ≤ (f j).val := by
  induction d generalizing j with
  | zero =>
    have he : j = i := Fin.ext (by omega)
    subst j
    omega
  | succ d ih =>
    let p : Fin k := ⟨i.val + d, by omega⟩
    have hp : (f i).val + d ≤ (f p).val := ih p rfl
    have hlt : p < j := by
      change i.val + d < j.val
      omega
    have hlt' : (f p).val < (f j).val := hf hlt
    omega

theorem offset_lower {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f)
    (i : Fin k) : i.val ≤ (f i).val := by
  let z : Fin k := ⟨0, by have := i.isLt; omega⟩
  have h := gap hf i.val z i (by simp [z])
  omega

theorem offset_upper {k n : ℕ} {f : Fin k → Fin n} (hf : StrictMono f)
    (i : Fin k) : (f i).val - i.val ≤ n - k := by
  let j : Fin k := ⟨k - 1, by have := i.isLt; omega⟩
  have h := gap hf (k - 1 - i.val) i j (by change k - 1 = i.val + (k - 1 - i.val); omega)
  have hj := (f j).isLt
  omega

end OMA.P_mo_421395

open OMA.P_mo_421395

theorem OMA.solution : type_of% @OMA.S_mo_421395.main := by
  intro k n hkn
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a b hab
    have ht : tuple hkn a = tuple hkn b :=
      (tuple_eq_ordered hkn a).trans
        ((congrArg ordered hab).trans (tuple_eq_ordered hkn b).symm)
    apply Subtype.ext
    funext i
    have hi := congrArg Fin.val (congrFun ht (Fin.rev i))
    change a.val (Fin.rev (Fin.rev i)) + (Fin.rev i).val =
      b.val (Fin.rev (Fin.rev i)) + (Fin.rev i).val at hi
    rw [Fin.rev_rev] at hi
    omega
  · intro s
    let f : Fin k → Fin n := ordered s
    have hf : StrictMono f := (s.val.orderEmbOfFin s.property).strictMono
    let l : Diagram k n := ⟨fun i => (f (Fin.rev i)).val - (Fin.rev i).val, by
      refine ⟨fun i => offset_upper hf (Fin.rev i), ?_⟩
      intro i j hij
      have hij' : i.val ≤ j.val := hij
      have hr : (Fin.rev j).val ≤ (Fin.rev i).val := by
        simp only [Fin.val_rev]
        omega
      have hg := gap hf ((Fin.rev i).val - (Fin.rev j).val) (Fin.rev j) (Fin.rev i)
        (by omega)
      change (f (Fin.rev j)).val - (Fin.rev j).val ≤
        (f (Fin.rev i)).val - (Fin.rev i).val
      omega⟩
    have htuple : tuple hkn l = f := by
      funext i
      apply Fin.ext
      change (f (Fin.rev (Fin.rev i))).val - (Fin.rev (Fin.rev i)).val + i.val =
        (f i).val
      rw [Fin.rev_rev]
      have := offset_lower hf i
      omega
    refine ⟨l, Subtype.ext ?_⟩
    change Finset.univ.image (tuple hkn l) = s.val
    rw [htuple]
    exact Finset.image_orderEmbOfFin_univ s.val s.property
  · rw [Finset.card_powersetCard, Finset.card_fin]
