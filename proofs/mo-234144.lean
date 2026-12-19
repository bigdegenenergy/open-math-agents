import OMAStatements.S_mo_234144

/-! Credit: @bigdegenenergy.
Inverse limit of a tower of Kan fibrations over a Kan complex is Kan. -/

namespace OMAProof234144

open OMA.S_mo_234144

def limSSet (T : Tower) : SSet where
  obj n := {x : ∀ r, (T.stage r).obj n // ∀ r, (T.down r).fn n (x (r + 1)) = x r}
  res {m n} f x := ⟨fun r => (T.stage r).res f (x.1 r), fun r => by
    rw [(T.down r).nat f (x.1 (r + 1)), x.2 r]⟩
  rid n x := by
    apply Subtype.ext
    funext r
    exact (T.stage r).rid n (x.1 r)
  comp g f x := by
    apply Subtype.ext
    funext r
    exact (T.stage r).comp g f (x.1 r)

def limπ (T : Tower) (r : Nat) : SMap (limSSet T) (T.stage r) where
  fn n x := x.1 r
  nat f x := rfl

theorem limCone (T : Tower) : LimitCone T (limSSet T) (limπ T) := by
  refine ⟨fun n x r => x.2 r, fun n x hx => ⟨⟨x, hx⟩, fun r => rfl⟩, ?_⟩
  intro n x y h
  apply Subtype.ext
  funext r
  exact h r

def hornMap {X Y : SSet} (p : SMap X Y) {n : Nat} {k : Fin (n + 1)} (a : Horn X n k) :
    Horn Y n k where
  face f h := p.fn _ (a.face f h)
  nat f g h hg := by
    rw [a.nat f g h hg, p.nat]

theorem stepCond (T : Tower) (L : SSet) (π : ∀ r, SMap L (T.stage r))
    (hc : LimitCone T L π) {n : Nat} {k : Fin (n + 1)} (a : Horn L n k) (r : Nat)
    (x : (T.stage r).obj n) (hx : Fills (hornMap (π r) a) x) :
    ∀ m (f : SimplexMap m n) (h : InHorn k f),
      (T.stage r).res f x = (T.down r).fn m ((hornMap (π (r + 1)) a).face f h) := by
  intro m f h
  rw [hx m f h]
  exact (hc.1 m (a.face f h) r).symm

noncomputable def fillSeq (T : Tower) (L : SSet) (π : ∀ r, SMap L (T.stage r))
    (hc : LimitCone T L π) (h0 : Kan (T.stage 0)) (hF : ∀ r, KanFibration (T.down r))
    (n : Nat) (hn : 0 < n) (k : Fin (n + 1)) (a : Horn L n k) :
    ∀ r, {x : (T.stage r).obj n // Fills (hornMap (π r) a) x}
  | 0 => ⟨Classical.choose (h0 n hn k (hornMap (π 0) a)),
      Classical.choose_spec (h0 n hn k (hornMap (π 0) a))⟩
  | r + 1 =>
    let prev := fillSeq T L π hc h0 hF n hn k a r
    ⟨Classical.choose (hF r n hn k (hornMap (π (r + 1)) a) prev.1
        (stepCond T L π hc a r prev.1 prev.2)),
      (Classical.choose_spec (hF r n hn k (hornMap (π (r + 1)) a) prev.1
        (stepCond T L π hc a r prev.1 prev.2))).1⟩

theorem fillSeq_down (T : Tower) (L : SSet) (π : ∀ r, SMap L (T.stage r))
    (hc : LimitCone T L π) (h0 : Kan (T.stage 0)) (hF : ∀ r, KanFibration (T.down r))
    (n : Nat) (hn : 0 < n) (k : Fin (n + 1)) (a : Horn L n k) (r : Nat) :
    (T.down r).fn n (fillSeq T L π hc h0 hF n hn k a (r + 1)).1
      = (fillSeq T L π hc h0 hF n hn k a r).1 := by
  let prev := fillSeq T L π hc h0 hF n hn k a r
  exact (Classical.choose_spec (hF r n hn k (hornMap (π (r + 1)) a) prev.1
        (stepCond T L π hc a r prev.1 prev.2))).2

end OMAProof234144

open OMA.S_mo_234144 OMAProof234144 in
theorem OMA.solution : type_of% @OMA.S_mo_234144.main := by
  intro T
  refine ⟨⟨limSSet T, limπ T, limCone T⟩, ?_⟩
  intro h0 hF L π hc n hn k a
  obtain ⟨y, hy⟩ := hc.2.1 n (fun r => (fillSeq T L π hc h0 hF n hn k a r).1)
    (fillSeq_down T L π hc h0 hF n hn k a)
  refine ⟨y, ?_⟩
  intro m f h
  apply hc.2.2 m
  intro r
  rw [(π r).nat f y, hy r]
  exact (fillSeq T L π hc h0 hF n hn k a r).2 m f h
