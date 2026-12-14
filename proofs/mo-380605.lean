import OMAStatements.S_mo_380605
import Mathlib

open OMA.S_mo_380605

namespace OMA.P_mo_380605

lemma relative {X : Type} {T : ClosedSpace X} {K U : X → Prop} (h : T.IsClosed K) :
    IsClosedIn T (Inter K U) U :=
  ⟨fun _ hx => hx.2, K, h, fun _ => Iff.rfl⟩

lemma relative_union {X : Type} {T : ClosedSpace X} {A B U : X → Prop}
    (ha : IsClosedIn T A U) (hb : IsClosedIn T B U) :
    IsClosedIn T (Union A B) U := by
  obtain ⟨_, K, hk, ek⟩ := ha
  obtain ⟨_, J, hj, ej⟩ := hb
  exact ⟨fun x hx => hx.elim (fun h => ((ek x).mp h).2) (fun h => ((ej x).mp h).2),
    Union K J, T.closed_union hk hj, fun x => by
      simp only [OMA.S_mo_380605.Union, ek x, ej x, or_and_right]⟩

lemma cell_eq {X : Type} {T : ClosedSpace X} (S : CellStratification X T) (w : S.Idx) :
    Inter (S.cl w) (openCompl S (S.codim w + 1)) = S.cell w := by
  funext x
  apply propext
  refine ⟨fun h => by
    by_contra hn
    exact h.2 (S.boundary_codim w x h.1 hn), fun h => ⟨S.cell_sub_cl w x h, ?_⟩⟩
  rintro ⟨u, hu, hcl⟩
  exact S.cell_disj_higher w u hu x ⟨h, hcl⟩

lemma open_diff {X : Type} {T : ClosedSpace X} {U Y : X → Prop}
    (hu : IsOpen T U) (hy : IsClosedIn T Y U) : IsOpen T (Diff U Y) := by
  obtain ⟨_, K, hk, he⟩ := hy
  have e : (fun x => ¬ Diff U Y x) = Union (fun x => ¬ U x) K := by
    funext x
    apply propext
    simp only [Diff, OMA.S_mo_380605.Union, he x]
    tauto
  change T.IsClosed (fun x => ¬ Diff U Y x)
  rw [e]
  exact T.closed_union hu hk

lemma cast_back {A : Type} {F : A → Type} {a b : A}
    (e : a = b) (x : F b) : (e ▸ (e.symm ▸ x : F a) : F b) = x := by
  cases e
  rfl

lemma vanishing {X : Type} {T : ClosedSpace X} (L : LocalCohomology X T) (i : Nat)
    {U U' Y Z Y' Z' A B C D : X → Prop}
    (hy : IsClosedIn T Y U) (hz : IsClosedIn T Z U) (hyz : Sub X Y Z)
    (hy' : IsClosedIn T Y' U) (hz' : IsClosedIn T Z' U) (hyz' : Sub X Y' Z')
    (hr : IsClosedIn T A U) (hv : IsClosedIn T B U) (hd : Disj A B)
    (hb : Sub X Y A) (hzz : Sub X Z Z')
    (hc : IsClosedIn T C U') (ht : IsClosedIn T D U')
    (hct : Sub X C D)
    (eY : Union A B = Y') (eU : Diff U Y' = U')
    (eD : Diff Z' Y' = D) (eC : Diff Z Y = C)
    (h0 : IsClosedIn T (Diff Z Y) (Diff U Y))
    (ho : IsOpen T (Diff U Y)) (ho' : IsOpen T (Diff U Y'))
    (hU : Sub X (Diff U Y') (Diff U Y))
    (hCV : Sub X (Diff Z Y) (Diff U Y'))
    (x : (L.H i C U').Carrier) :
    (L.prRight (i + 1) hr hv hd).toFun
      (eY.symm ▸ (L.delta i hy' hz' hyz').toFun
        (eD.symm ▸ eU.symm ▸ (L.push i hc ht hct).toFun x)) =
      (L.H (i + 1) B U).zero := by
  subst Y'
  subst U'
  subst D
  subst C
  have hi : Inter (Diff Z Y) (Diff U (Union A B)) = Diff Z Y := by
    funext t
    exact propext ⟨And.left, fun h => ⟨h, hCV t h⟩⟩
  let y := (L.excInv i ho ho' hU h0 hCV).toFun (hi.symm ▸ x)
  have hx : (hi ▸ (L.res i ho ho' hU h0).toFun y) = x := by
    dsimp only [y]
    rw [L.res_excInv]
    exact cast_back (F := fun F => (L.H i F _).Carrier) hi x
  have h := L.delta_nat i hy hz hyz hy' hz' hyz'
    (fun t ht => Or.inl (hb t ht)) hzz h0 hc ht hct ho ho' hU hi y
  rw [hx] at h
  change (L.prRight (i + 1) hr hv hd).toFun
    ((L.delta i hy' hz' hyz').toFun ((L.push i hc ht hct).toFun x)) = _
  rw [← h, ← L.push_comp (i + 1) hy hr hy' hb (fun _ ht => Or.inl ht)]
  exact L.prRight_pushLeft (i + 1) hr hv hd hy' _

def toySpace : ClosedSpace Unit :=
  ⟨fun _ => True, trivial, fun _ _ => trivial, fun _ _ => trivial⟩

def toyStrat : CellStratification Unit toySpace where
  Idx := Bool
  codim := fun _ => 0
  cell := fun _ _ => False
  cl := fun _ _ => False
  cl_closed := fun _ => trivial
  cell_sub_cl := fun _ _ h => h
  boundary_codim := fun _ _ h => h.elim
  cell_disj_higher := fun _ _ _ _ h => h.1
  cell_disj := fun _ _ _ h => h.1
  cl_cell_dichotomy := fun _ _ _ _ h => h
  stratum_closed := fun _ => trivial
  stratum_without_closed := fun _ _ => trivial

def toyH (i : Nat) (_ _ : Unit → Prop) : AbGroup :=
  ⟨i = 1 → Bool, fun _ => false⟩

def toyL : LocalCohomology Unit toySpace where
  H := toyH
  push := by intros; exact ⟨fun _ _ => false, rfl⟩
  push_comp := by intros; rfl
  res := by intros; exact ⟨id, rfl⟩
  excInv := by intros; exact ⟨id, rfl⟩
  res_excInv := by intros; rfl
  prRight := by intros; exact ⟨fun _ _ => false, rfl⟩
  prRight_pushLeft := by intros; rfl
  delta := by intros; exact ⟨fun _ _ => false, rfl⟩
  delta_nat := by intros; rfl

end OMA.P_mo_380605

open OMA.P_mo_380605

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_380605.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro X T S L v w hv hw
    have hd : Disj (S.cell v) (S.cl w) := fun x h =>
      hw (S.cl_cell_dichotomy v w ⟨x, h⟩)
    refine ⟨hd, ?_⟩
    let n := S.codim w
    let P := stratum S n
    let Q := stratum S (n + 1)
    let R := stratum S (n + 2)
    let U := openCompl S (n + 2)
    let V := openCompl S (n + 1)
    let Z := Inter (S.cl w) U
    let Y := Inter (S.cl w) (Diff Q R)
    let A := Diff (Diff Q R) (S.cell v)
    let K : X → Prop := fun x => ∃ u : S.Idx, n + 1 ≤ S.codim u ∧ u ≠ v ∧ S.cl u x
    have rq : Sub X R Q := fun x ⟨u, h, hu⟩ => ⟨u, by omega, hu⟩
    have qp : Sub X Q P := fun x ⟨u, h, hu⟩ => ⟨u, by omega, hu⟩
    have wp : Sub X (S.cl w) P := fun x h => ⟨w, Nat.le_refl _, h⟩
    have vc : S.cell v = Inter (S.cl v) U := by
      rw [← cell_eq S v, hv]
    have wc : S.cell w = Inter (S.cl w) V := (cell_eq S w).symm
    have vcY : Sub X (S.cell v) (Diff Q R) := fun x h =>
      ⟨⟨v, hv.ge, S.cell_sub_cl v x h⟩, ((congrFun vc x).mp h).2⟩
    have ak : A = Inter K U := by
      funext x
      apply propext
      constructor
      · rintro ⟨⟨⟨u, hu, hcl⟩, hn⟩, hnv⟩
        refine ⟨⟨u, hu, ?_, hcl⟩, hn⟩
        rintro rfl
        exact hnv ((congrFun vc x).mpr ⟨hcl, hn⟩)
      · rintro ⟨⟨u, hu, huv, hcl⟩, hn⟩
        refine ⟨⟨⟨u, hu, hcl⟩, hn⟩, fun hc => ?_⟩
        have heu : S.codim u = S.codim v := by
          by_contra hne
          exact hn ⟨u, by omega, hcl⟩
        have hcu : S.cell u x := by
          by_contra hne
          obtain ⟨t, ht, hclt⟩ := S.boundary_codim u x hcl hne
          exact hn ⟨t, by omega, hclt⟩
        exact S.cell_disj heu huv x ⟨hcu, hc⟩
    have ha : IsClosedIn T A U := ak ▸ relative (S.stratum_without_closed (n + 1) v)
    have hcv : IsClosedIn T (S.cell v) U := vc ▸ relative (S.cl_closed v)
    have hcw : IsClosedIn T (S.cell w) V := wc ▸ relative (S.cl_closed w)
    have hy : IsClosedIn T Y U :=
      ⟨fun _ h => h.2.2, Inter (S.cl w) Q, T.closed_inter (S.cl_closed w) (S.stratum_closed _),
        fun _ => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩⟩
    have hz : IsClosedIn T Z U := relative (S.cl_closed w)
    have hyz : Sub X Y Z := fun _ h => ⟨h.1, h.2.2⟩
    have hY : IsClosedIn T (Diff Q R) U := relative (S.stratum_closed _)
    have hZ : IsClosedIn T (Diff P R) U := relative (S.stratum_closed _)
    have hYZ : Sub X (Diff Q R) (Diff P R) := fun x h => ⟨qp x h.1, h.2⟩
    have hSp : IsClosedIn T (Diff P Q) V := relative (S.stratum_closed _)
    have hsub : Sub X (S.cell w) (Diff P Q) := fun x h =>
      ⟨wp x (S.cell_sub_cl w x h), ((congrFun wc x).mp h).2⟩
    have hdis : Disj A (S.cell v) := fun _ h => h.1.2 h.2
    have ey : Union A (S.cell v) = Diff Q R := by
      funext x
      exact propext ⟨fun h => h.elim And.left (vcY x),
        fun h => if hc : S.cell v x then Or.inr hc else Or.inl ⟨h, hc⟩⟩
    have eu : Diff U (Diff Q R) = V := by
      funext x
      have h := rq x
      change (¬ R x ∧ ¬ (Q x ∧ ¬ R x)) = (¬ Q x)
      exact propext ⟨fun a hq => a.2 ⟨hq, a.1⟩, fun a => ⟨fun hr => a (h hr), fun b => a b.1⟩⟩
    have ed : Diff (Diff P R) (Diff Q R) = Diff P Q := by
      funext x
      have h := rq x
      change ((P x ∧ ¬ R x) ∧ ¬ (Q x ∧ ¬ R x)) = (P x ∧ ¬ Q x)
      exact propext ⟨fun a => ⟨a.1.1, fun hq => a.2 ⟨hq, a.1.2⟩⟩,
        fun a => ⟨⟨a.1, fun hr => a.2 (h hr)⟩, fun b => a.2 b.1⟩⟩
    have ec : Diff Z Y = S.cell w := by
      rw [wc]
      funext x
      have h := rq x
      change ((S.cl w x ∧ ¬ R x) ∧ ¬ (S.cl w x ∧ Q x ∧ ¬ R x)) =
        (S.cl w x ∧ ¬ Q x)
      exact propext ⟨fun a => ⟨a.1.1, fun hq => a.2 ⟨a.1.1, hq, a.1.2⟩⟩,
        fun a => ⟨⟨a.1, fun hr => a.2 (h hr)⟩, fun b => a.2 b.2.1⟩⟩
    have h0 : IsClosedIn T (Diff Z Y) (Diff U Y) :=
      ⟨fun _ h => ⟨h.1.2, h.2⟩, S.cl w, S.cl_closed w,
        fun _ => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩⟩
    have ho : IsOpen T U := by
      change T.IsClosed (fun x => ¬ ¬ R x)
      simpa only [not_not] using S.stratum_closed (n + 2)
    refine ⟨hcw, hSp, hY, hZ, ha, hcv, hdis, ey, hsub, hYZ, eu, ed, ?_⟩
    exact vanishing L n hy hz hyz hY hZ hYZ ha hcv hdis
      (fun x h => ⟨h.2, fun hc => hd x ⟨hc, h.1⟩⟩)
      (fun x h => ⟨wp x h.1, h.2⟩) hcw hSp hsub ey eu ed ec h0
      (open_diff ho hy) (open_diff ho hY) (fun x h => ⟨h.1, fun hyx => h.2 hyx.2⟩)
      (fun x h => by
        refine ⟨h.1.2, fun hq => h.2 ?_⟩
        exact ⟨h.1.1, hq⟩)
  · intro X T S L v w he hn
    have hs : Sub X (Inter (S.cl w) (S.cl v)) (stratum S (S.codim w + 1)) := by
      intro x h
      by_contra hh
      have hw := (congrFun (cell_eq S w) x).mp ⟨h.1, hh⟩
      have hv := (congrFun (cell_eq S v) x).mp ⟨h.2, by simpa only [he]⟩
      exact S.cell_disj he hn x ⟨hv, hw⟩
    refine ⟨hs, ?_, ?_⟩
    · intro hv f g x
      rw [hv _ (T.closed_inter (S.cl_closed w) (S.cl_closed v)) hs (f.toFun x)]
      exact g.map_zero
    · have hw := cell_eq S w
      have hv := cell_eq S v
      rw [he] at hv
      have hcw : IsClosedIn T (S.cell w) _ := hw ▸ relative (S.cl_closed w)
      have hcv : IsClosedIn T (S.cell v) _ := hv ▸ relative (S.cl_closed v)
      have hd : Disj (S.cell w) (S.cell v) := fun x h => S.cell_disj he hn x ⟨h.2, h.1⟩
      have hx : IsOpen T (fun _ => True) := by
        change T.IsClosed (fun _ => ¬ True)
        simpa only [not_true_eq_false] using T.closed_empty
      have hu : IsOpen T (openCompl S (S.codim w + 1)) := by
        change T.IsClosed (fun x => ¬ ¬ stratum S (S.codim w + 1) x)
        simpa only [not_not] using S.stratum_closed (S.codim w + 1)
      have hcl : IsClosedIn T (S.cl w) (fun _ => True) :=
        ⟨fun _ _ => trivial, S.cl w, S.cl_closed w, fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩⟩
      exact ⟨hcw, hcv, hd, relative_union hcw hcv, hx, hu, hcl, hw,
        fun _ => L.prRight_pushLeft _ hcw hcv hd (relative_union hcw hcv) _⟩
  · refine ⟨Unit, toySpace, toyStrat, toyL, false, true, rfl, rfl, Bool.noConfusion, ?_, ?_⟩
    · intro Y _ _ y
      funext h
      omega
    · have hc (Z : Unit → Prop) : IsClosedIn toySpace Z (fun _ => True) :=
        ⟨fun _ _ => trivial, Z, trivial, fun _ => ⟨fun h => ⟨h, trivial⟩, And.left⟩⟩
      refine ⟨⟨id, rfl⟩, hc _, hc _, hc _, fun _ => rfl, fun _ => true, ?_⟩
      intro h
      have he := congrFun h rfl
      change true = false at he
      contradiction
