import OMAStatements.S_mo_142539
import Mathlib

open OMA.S_mo_142539

namespace OMA.P_mo_142539

instance instZ (G : AbGroup) : Zero G.Carrier := ⟨G.zero⟩
instance instA (G : AbGroup) : Add G.Carrier := ⟨G.add⟩
instance instN (G : AbGroup) : Neg G.Carrier := ⟨G.neg⟩
instance instACG (G : AbGroup) : AddCommGroup G.Carrier :=
  { AddGroup.ofLeftAxioms G.add_assoc G.zero_add G.neg_add_cancel with add_comm := G.add_comm }

@[simp] lemma add_eq (G : AbGroup) (a b : G.Carrier) : G.add a b = a + b := rfl
@[simp] lemma zero_eq (G : AbGroup) : G.zero = 0 := rfl
@[simp] lemma neg_eq (G : AbGroup) (a : G.Carrier) : G.neg a = -a := rfl

lemma finSum_eq (G : AbGroup) : ∀ (n : Nat) (f : Fin n → G.Carrier), finSum G n f = ∑ i, f i
  | 0, f => by simp [finSum]
  | k + 1, f => by
    rw [finSum, finSum_eq G k, Fin.sum_univ_castSucc]
    rfl

lemma altSign_eq (G : AbGroup) (i : Nat) (x : G.Carrier) : altSign G i x = (-1 : ℤ) ^ i • x := by
  unfold altSign
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h), one_smul]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), neg_smul, one_smul]; rfl

lemma altSum_eq (G : AbGroup) (n : Nat) (f : Fin n → G.Carrier) :
    altSum G n f = ∑ i, (-1 : ℤ) ^ i.val • f i := by
  rw [altSum, finSum_eq]; simp only [altSign_eq]

lemma hom_altSum {G H : AbGroup} (f : G.Carrier → H.Carrier)
    (hf : ∀ x y, f (G.add x y) = H.add (f x) (f y)) (n : Nat) (g : Fin n → G.Carrier) :
    f (altSum G n g) = altSum H n (fun i => f (g i)) := by
  rw [altSum_eq, altSum_eq]
  change (AddMonoidHom.mk' f hf) (∑ i, _) = ∑ i, (-1 : ℤ) ^ i.val • (AddMonoidHom.mk' f hf) (g i)
  rw [map_sum]
  simp only [map_zsmul]

lemma altSum_zero (G : AbGroup) (n : Nat) (f : Fin n → G.Carrier) (h : ∀ i, f i = 0) :
    altSum G n f = 0 := by
  rw [altSum_eq]; simp [h]

lemma DH_ext {m n : Nat} {f g : DeltaHom m n} (h : ∀ i, (f.fn i).val = (g.fn i).val) : f = g := by
  cases f; cases g
  simp only [DeltaHom.mk.injEq]
  funext i; exact Fin.ext (h i)

@[simp] lemma comp_fn {l m n : Nat} (g : DeltaHom m n) (f : DeltaHom l m) (i : Fin (l + 1)) :
    (DeltaHom.comp g f).fn i = g.fn (f.fn i) := rfl
@[simp] lemma id_fn (n : Nat) (i : Fin (n + 1)) : (DeltaHom.id n).fn i = i := rfl
lemma coface_val (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 1)) :
    ((coface n i).fn j).val = if j.val < i.val then j.val else j.val + 1 := by
  simp only [coface]; split_ifs <;> rfl
lemma codegen_val (n : Nat) (j : Fin (n + 1)) (i : Fin (n + 2)) :
    ((codegen n j).fn i).val = if i.val ≤ j.val then i.val else i.val - 1 := by
  simp only [codegen]; split_ifs <;> rfl

lemma map_altSum (A : CosimplicialAb) {m n : Nat} (γ : DeltaHom m n) (N : Nat)
    (g : Fin N → (A.obj m).Carrier) :
    A.map γ (altSum (A.obj m) N g) = altSum (A.obj n) N (fun i => A.map γ (g i)) :=
  hom_altSum _ (A.map_add γ) N g

def inv (k : Nat) (p : Fin (k + 3) × Fin (k + 2)) : Fin (k + 3) × Fin (k + 2) :=
  if h : p.2.val < p.1.val then (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)
  else (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩)
lemma inv_fst (k : Nat) (p : Fin (k + 3) × Fin (k + 2)) :
    (inv k p).1.val = if p.2.val < p.1.val then p.2.val else p.2.val + 1 := by
  unfold inv; split_ifs <;> rfl
lemma inv_snd (k : Nat) (p : Fin (k + 3) × Fin (k + 2)) :
    (inv k p).2.val = if p.2.val < p.1.val then p.1.val - 1 else p.1.val := by
  unfold inv; split_ifs <;> rfl

/-! cosimplicial d² = 0 -/
lemma dd (A : CosimplicialAb) (k : Nat) (a : (A.obj k).Carrier) :
    cochainDiff A (k + 1) (cochainDiff A k a) = (A.obj (k + 2)).zero := by
  simp only [cochainDiff, map_altSum]
  simp only [altSum_eq, Finset.smul_sum, ← A.map_comp, smul_smul, ← pow_add, zero_eq]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (inv k) ?_ ?_ (fun _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩
    unfold inv
    dsimp only
    split_ifs with h
    · have e : DeltaHom.comp (coface (k + 1) i) (coface k j)
          = DeltaHom.comp (coface (k + 1) ⟨j.val, by omega⟩) (coface k ⟨i.val - 1, by omega⟩) := by
        apply DH_ext; intro t
        simp only [comp_fn, coface_val, Fin.val_mk]
        split_ifs <;> omega
      rw [e]
      have : i.val + j.val = (j.val + (i.val - 1)) + 1 := by omega
      rw [this, pow_succ]; simp
    · have e : DeltaHom.comp (coface (k + 1) i) (coface k j)
          = DeltaHom.comp (coface (k + 1) ⟨j.val + 1, by omega⟩) (coface k ⟨i.val, by omega⟩) := by
        apply DH_ext; intro t
        simp only [comp_fn, coface_val, Fin.val_mk]
        split_ifs <;> omega
      rw [e]
      have : j.val + 1 + i.val = (i.val + j.val) + 1 := by omega
      rw [this, pow_succ]; simp
  · intro p _ e
    have h1 := congrArg (fun q => q.1.val) e
    have h2 := congrArg (fun q => q.2.val) e
    simp only [inv_fst, inv_snd] at h1 h2
    split_ifs at h1 h2 <;> omega
  · intro p
    apply Prod.ext <;> apply Fin.ext <;> simp only [inv_fst, inv_snd] <;> split_ifs <;> omega

/-! normalisation preserved -/
lemma norm_pres (A : CosimplicialAb) (k : Nat) (a : (A.obj k).Carrier)
    (ha : IsNormalisedCochain A k a) : IsNormalisedCochain A (k + 1) (cochainDiff A k a) := by
  show ∀ j : Fin (k + 1), A.map (codegen k j) (cochainDiff A k a) = (A.obj k).zero
  intro j
  rw [cochainDiff, hom_altSum _ (A.map_add _), altSum_eq]
  simp only [← A.map_comp]
  rw [Fintype.sum_eq_add ⟨j.val, by omega⟩ ⟨j.val + 1, by omega⟩ (by simp [Fin.ext_iff])]
  · have e1 : DeltaHom.comp (codegen k j) (coface k ⟨j.val, by omega⟩) = DeltaHom.id k := by
      apply DH_ext; intro t
      simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]
      split_ifs <;> omega
    have e2 : DeltaHom.comp (codegen k j) (coface k ⟨j.val + 1, by omega⟩) = DeltaHom.id k := by
      apply DH_ext; intro t
      simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]
      split_ifs <;> omega
    rw [e1, e2, A.map_id]
    simp [pow_succ]
  · rintro i ⟨h1, h2⟩
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    cases k with
    | zero => omega
    | succ k' =>
      by_cases hij : i.val < j.val
      · have e : DeltaHom.comp (codegen (k' + 1) j) (coface (k' + 1) i)
            = DeltaHom.comp (coface k' ⟨i.val, by omega⟩) (codegen k' ⟨j.val - 1, by omega⟩) := by
          apply DH_ext; intro t
          simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]
          split_ifs <;> omega
        rw [e, A.map_comp, ha ⟨j.val - 1, by omega⟩, A.map_zero]; simp
      · have e : DeltaHom.comp (codegen (k' + 1) j) (coface (k' + 1) i)
            = DeltaHom.comp (coface k' ⟨i.val - 1, by omega⟩) (codegen k' ⟨j.val, by omega⟩) := by
          apply DH_ext; intro t
          simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]
          split_ifs <;> omega
        rw [e, A.map_comp, ha ⟨j.val, by omega⟩, A.map_zero]; simp

/-! Tot -/
lemma tot_degen (A : CosimplicialAb) (k : Nat) (Φ : TotCochain A k) (m : Nat)
    (α : DeltaHom (k + 1) m) (hα : IsDegenerate α) : totDiffEval A Φ m α = (A.obj m).zero := by
  obtain ⟨i0, hi0⟩ := hα
  rw [totDiffEval, altSum_eq]
  rw [Fintype.sum_eq_add ⟨i0.val, by omega⟩ ⟨i0.val + 1, by omega⟩ (by simp [Fin.ext_iff])]
  · have e : DeltaHom.comp α (coface k ⟨i0.val, by omega⟩)
        = DeltaHom.comp α (coface k ⟨i0.val + 1, by omega⟩) := by
      apply DH_ext; intro t
      simp only [DeltaHom.comp]
      by_cases ht : t.val = i0.val
      · have u1 : (coface k ⟨i0.val, by omega⟩).fn t = ⟨i0.val + 1, by omega⟩ := by
          apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
        have u2 : (coface k ⟨i0.val + 1, by omega⟩).fn t = ⟨i0.val, by omega⟩ := by
          apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
        rw [u1, u2, hi0]
      · have u : (coface k ⟨i0.val, by omega⟩).fn t = (coface k ⟨i0.val + 1, by omega⟩).fn t := by
          apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
        rw [u]
    rw [e]; simp [pow_succ]
  · rintro i ⟨h1, h2⟩
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    rw [Φ.vanish_degen]
    · simp
    by_cases hi : i.val < i0.val
    · refine ⟨⟨i0.val - 1, by omega⟩, ?_⟩
      simp only [DeltaHom.comp]
      have u1 : (coface k i).fn ⟨i0.val - 1, by omega⟩ = ⟨i0.val, by omega⟩ := by
        apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
      have u2 : (coface k i).fn ⟨i0.val - 1 + 1, by omega⟩ = ⟨i0.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
      rw [u1, u2, hi0]
    · refine ⟨⟨i0.val, by omega⟩, ?_⟩
      simp only [DeltaHom.comp]
      have u1 : (coface k i).fn ⟨i0.val, by omega⟩ = ⟨i0.val, by omega⟩ := by
        apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
      have u2 : (coface k i).fn ⟨i0.val + 1, by omega⟩ = ⟨i0.val + 1, by omega⟩ := by
        apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
      rw [u1, u2, hi0]

def toN (A : CosimplicialAb) (k : Nat) (Φ : TotCochain A k) : NormCochain A k :=
  ⟨Φ.eval k (DeltaHom.id k), by
    cases k with
    | zero => trivial
    | succ k =>
      intro j
      rw [← Φ.natural]
      apply Φ.vanish_degen
      refine ⟨j, ?_⟩
      apply Fin.ext
      simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]
      split_ifs <;> omega⟩

lemma ofN_vanish (A : CosimplicialAb) (k : Nat) (a : NormCochain A k) (m : Nat)
    (α : DeltaHom k m) (hα : IsDegenerate α) : A.map α a.val = (A.obj m).zero := by
  obtain ⟨i0, hi0⟩ := hα
  cases k with
  | zero => exact i0.elim0
  | succ k =>
    have e : α = DeltaHom.comp (DeltaHom.comp α (coface k ⟨i0.val, by omega⟩)) (codegen k i0) := by
      apply DH_ext; intro t
      simp only [DeltaHom.comp]
      by_cases ht : t.val = i0.val
      · have u : (coface k ⟨i0.val, by omega⟩).fn ((codegen k i0).fn t) = ⟨i0.val + 1, by omega⟩ := by
          apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
        rw [u, ← hi0]
        congr 2; exact Fin.ext ht
      · have u : (coface k ⟨i0.val, by omega⟩).fn ((codegen k i0).fn t) = t := by
          apply Fin.ext; simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]; split_ifs <;> omega
        rw [u]
    rw [e, A.map_comp, a.property i0, A.map_zero]

def ofN (A : CosimplicialAb) (k : Nat) (a : NormCochain A k) : TotCochain A k where
  eval := fun m α => A.map α a.val
  vanish_degen := ofN_vanish A k a
  natural := fun γ α => A.map_comp γ α a.val

/-! Q2 -/
def Mh (M : CosimpSimpAb) (q : Nat) : CosimplicialAb where
  obj := fun p => M.obj p q
  map := fun α x => M.cmap α x
  map_zero := fun α => M.cmap_zero α
  map_add := fun α x y => M.cmap_add α x y
  map_id := fun p x => M.cmap_id p q x
  map_comp := fun γ α x => M.cmap_comp γ α x

lemma horiz_iff (M : CosimpSimpAb) (p q : Nat) (x : (M.obj p q).Carrier) :
    IsHorizNorm M p q x ↔ IsNormalisedCochain (Mh M q) p x := by
  cases p <;> exact Iff.rfl

/-! Q3 -/
abbrev Xs : CosimplicialSet where
  obj := fun n => Option (Fin (n + 1))
  map := fun α x => Option.map α.fn x
  map_id := fun n x => by cases x <;> rfl
  map_comp := fun γ α x => by cases x <;> rfl

abbrev FA (S : Type) : AbGroup where
  Carrier := FreeAbelianGroup S
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel

def ZXs : CosimplicialAb where
  obj := fun n => FA (Option (Fin (n + 1)))
  map := fun α x => FreeAbelianGroup.map (Option.map α.fn) x
  map_zero := fun α => map_zero _
  map_add := fun α x y => map_add _ x y
  map_id := fun n x => by
    have : Option.map (DeltaHom.id n).fn = id := by funext o; cases o <;> rfl
    simp only [this]; exact FreeAbelianGroup.map_id_apply x
  map_comp := fun γ α x => by
    have : Option.map (DeltaHom.comp γ α).fn = Option.map γ.fn ∘ Option.map α.fn := by
      funext o; cases o <;> rfl
    simp only [this]; exact FreeAbelianGroup.map_comp_apply x

lemma free (S : Type) : IsFreeAbOn S (FA S) FreeAbelianGroup.of := by
  intro H f
  refine ⟨FreeAbelianGroup.lift f, fun x y => map_add _ x y, fun s => FreeAbelianGroup.lift_apply_of f s, ?_⟩
  intro ψ hψ hψs x
  exact FreeAbelianGroup.lift_unique f (AddMonoidHom.mk' ψ hψ) hψs

end OMA.P_mo_142539

open OMA.P_mo_142539
theorem OMA.solution : type_of% @OMA.S_mo_142539.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    refine ⟨norm_pres A, dd A, ?_, ?_⟩
    · intro k Φ
      refine ⟨tot_degen A k Φ, ?_⟩
      intro m m' γ α
      rw [totDiffEval, totDiffEval, hom_altSum _ (A.map_add γ)]
      congr 1; funext i
      exact Φ.natural γ (DeltaHom.comp α (coface k i))
    · intro k
      refine ⟨toN A k, ofN A k, ?_, ?_, fun Φ => rfl, ?_, ?_⟩
      · rintro ⟨e, v, n⟩
        simp only [ofN, toN, TotCochain.mk.injEq]
        funext m α
        exact (n α (DeltaHom.id k)).symm
      · intro a
        apply Subtype.ext
        exact A.map_id k a.val
      · intro a b ab hab m α
        show A.map α ab.val = _
        rw [hab, A.map_add]; rfl
      · intro Φ
        simp only [totDiffEval, cochainDiff, toN]
        congr 1; funext i
        rw [← Φ.natural]; rfl
  · intro M
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p q
      exact ⟨fun u => ⟨u.1, u.2.2, u.2.1⟩, fun v => ⟨v.1, v.2.2, v.2.1⟩,
        fun u => rfl, fun v => rfl, fun u => rfl⟩
    · intro p q x hh hv
      refine ⟨(horiz_iff M (p + 1) q _).mpr (norm_pres (Mh M q) p x ((horiz_iff M p q x).mp hh)), ?_⟩
      cases q with
      | zero => trivial
      | succ q =>
        intro i
        rw [hDiff, hom_altSum _ (M.smap_add _)]
        apply altSum_zero
        intro j
        rw [← M.cmap_smap, hv i, M.cmap_zero]; rfl
    · intro p q x hh hv
      refine ⟨?_, ?_⟩
      · cases p with
        | zero => trivial
        | succ p =>
          intro j
          rw [vDiff, M.cmap_smap, hh j, M.smap_zero]
      · cases q with
        | zero => trivial
        | succ q =>
          intro i
          rw [vDiff, ← M.smap_comp]
          have e : DeltaHom.comp (coface (q + 1) ⟨0, by omega⟩) (coface q ⟨i.val + 1, by omega⟩)
              = DeltaHom.comp (coface (q + 1) ⟨i.val + 1 + 1, by omega⟩) (coface q ⟨0, by omega⟩) := by
            apply DH_ext; intro t
            simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]
            split_ifs <;> omega
          rw [e, M.smap_comp, hv ⟨i.val + 1, by omega⟩, M.smap_zero]
    · intro p q x
      exact dd (Mh M q) p x
    · intro p q x hv
      rw [vDiff, vDiff, ← M.smap_comp]
      have e : DeltaHom.comp (coface (q + 1) ⟨0, by omega⟩) (coface q ⟨0, by omega⟩)
          = DeltaHom.comp (coface (q + 1) ⟨0 + 1, by omega⟩) (coface q ⟨0, by omega⟩) := by
        apply DH_ext; intro t
        simp only [comp_fn, coface_val, codegen_val, id_fn, Fin.val_mk]
        split_ifs <;> omega
      rw [e, M.smap_comp, hv ⟨0, by omega⟩, M.smap_zero]
    · intro p q x
      rw [hDiff, hDiff, vDiff, vDiff, hom_altSum _ (M.smap_add _)]
      congr 1; funext i
      exact M.cmap_smap _ _ _
  · refine ⟨?_, ?_⟩
    · intro X A ι hι t
      have h : ∀ i, A.map (coface 0 i) (ι 0 (t.val 0)) = ι 1 (t.val 1) := by
        intro i; rw [← hι, t.natural]
      simp only [cochainDiff, h]
      rw [altSum_eq, Fin.sum_univ_two]
      simp
    · refine ⟨Xs, ZXs, fun n => FreeAbelianGroup.of, ?_, fun n => free _, ?_, ?_⟩
      · intro m n α x
        exact (FreeAbelianGroup.map_of_apply x).symm
      · refine ⟨⟨fun _ => none, fun _ => rfl⟩, ?_⟩
        rintro ⟨v, nat⟩
        have h0 : v 0 = none := by
          cases h : v 0 with
          | none => rfl
          | some x =>
            exfalso
            have e1 := nat (coface 0 0)
            have e2 := nat (coface 0 1)
            rw [h] at e1 e2
            rw [← e1] at e2
            simp only [Xs, Option.map_some, Option.some.injEq] at e2
            have := congrArg Fin.val e2
            have hx : x.val = 0 := by omega
            simp [coface, hx] at this
        obtain rfl : v = fun _ => none := by
          funext n
          rw [← nat (⟨fun _ => 0, fun _ _ _ => le_refl _⟩ : DeltaHom 0 n), h0]
          rfl
        rfl
      · refine ⟨⟨FreeAbelianGroup.of (some 0) - FreeAbelianGroup.of (some 1), ?_⟩, ?_⟩
        · intro j
          show FreeAbelianGroup.map (Option.map (codegen 0 j).fn)
            (FreeAbelianGroup.of (some 0) - FreeAbelianGroup.of (some 1)) = 0
          rw [map_sub, FreeAbelianGroup.map_of_apply, FreeAbelianGroup.map_of_apply]
          simp only [Option.map_some]
          rw [show (codegen 0 j).fn 1 = (codegen 0 j).fn 0 from Fin.ext (by omega), sub_self]
        · show FreeAbelianGroup.of (some 0) - FreeAbelianGroup.of (some 1) ≠ (0 : FreeAbelianGroup _)
          rw [sub_ne_zero]
          intro e
          have := FreeAbelianGroup.of_injective e
          simp at this
