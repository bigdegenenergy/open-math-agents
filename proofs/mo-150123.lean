import OMAStatements.S_mo_150123
import Mathlib.Data.Fintype.EquivFin

open OMA.S_mo_150123

namespace OMA.P_mo_150123

theorem liftWitness {G : Type} [Zero G] (s : Finset ℕ) (P : ℕ → G → Prop)
    (hin : ∀ k, k ∈ s → ∃ w, P k w) (hout : ∀ k, k ∉ s → P k 0) :
    ∃ w : ℕ →₀ G, ∀ k, P k (w k) := by
  classical
  let f (k : ℕ) : G := if hk : k ∈ s then Classical.choose (hin k hk) else 0
  refine ⟨Finsupp.onFinset s f ?_, ?_⟩
  · intro k hk
    by_contra hs
    exact hk (dif_neg hs)
  · intro k
    change P k (f k)
    by_cases hk : k ∈ s
    · simpa only [f, dif_pos hk] using Classical.choose_spec (hin k hk)
    · simpa only [f, dif_neg hk] using hout k hk

end OMA.P_mo_150123

open OMA.P_mo_150123

theorem OMA.solution : type_of% @OMA.S_mo_150123.main := by
  classical
  intro T D H
  constructor
  · constructor <;> dsimp only [copies, AddCommGrpCat.coe_of]
    · intro n X x
      exact Finsupp.ext fun k => H.ident n X (x k)
    · intro n X Y Z f g x
      exact Finsupp.ext fun k => H.comp n f g (x k)
    · intro n X Y f g h x
      exact Finsupp.ext fun k => H.homotopy n f g h (x k)
    · intro n X h x
      exact Finsupp.ext fun k => H.empty n X h (x k)
    · intro n t u f g h k ha hb hi hj x
      exact Finsupp.ext fun l => H.natural n t u f g h k ha hb hi hj (x l)
    · intro n t x y
      constructor
      · intro he
        obtain ⟨z, hz⟩ := liftWitness (x.support ∪ y.support)
          (fun k (w : D.H n t.val.X) =>
            D.pull n t.val.a w = x k ∧ D.pull n t.val.b w = y k)
          (fun k _ => (H.glue n t (x k) (y k)).mp (DFunLike.congr_fun he k))
          (by
            intro k hk
            have hx : x k = 0 := Finsupp.notMem_support_iff.mp
              (fun h => hk (Finset.mem_union_left _ h))
            have hy : y k = 0 := Finsupp.notMem_support_iff.mp
              (fun h => hk (Finset.mem_union_right _ h))
            simp [hx, hy])
        exact ⟨z, Finsupp.ext fun k => (hz k).1, Finsupp.ext fun k => (hz k).2⟩
      · rintro ⟨z, hx, hy⟩
        exact Finsupp.ext fun k => (H.glue n t (x k) (y k)).mpr
          ⟨z k, DFunLike.congr_fun hx k, DFunLike.congr_fun hy k⟩
    · intro n t z
      constructor
      · intro he
        obtain ⟨w, hw⟩ := liftWitness z.support
          (fun k (v : D.H n t.val.A × D.H n t.val.B) =>
            D.pull n t.val.i v.1 - D.pull n t.val.j v.2 = z k)
          (by
            intro k _
            obtain ⟨x, y, h⟩ := (H.overlap n t (z k)).mp (DFunLike.congr_fun he k)
            exact ⟨(x, y), h⟩)
          (by
            intro k hk
            simp [Finsupp.notMem_support_iff.mp hk])
        exact ⟨w.mapRange Prod.fst rfl, w.mapRange Prod.snd rfl, Finsupp.ext hw⟩
      · rintro ⟨x, y, h⟩
        exact Finsupp.ext fun k => (H.overlap n t (z k)).mpr
          ⟨x k, y k, DFunLike.congr_fun h k⟩
    · intro n t z
      constructor
      · rintro ⟨ha, hb⟩
        obtain ⟨w, hw⟩ := liftWitness z.support
          (fun k (v : D.H n t.val.I) => D.bd n t v = z k)
          (fun k _ => (H.whole n t (z k)).mp
            ⟨DFunLike.congr_fun ha k, DFunLike.congr_fun hb k⟩)
          (by
            intro k hk
            simp [Finsupp.notMem_support_iff.mp hk])
        exact ⟨w, Finsupp.ext hw⟩
      · rintro ⟨w, h⟩
        have hw (k : ℕ) := (H.whole n t (z k)).mpr ⟨w k, DFunLike.congr_fun h k⟩
        exact ⟨Finsupp.ext fun k => (hw k).1, Finsupp.ext fun k => (hw k).2⟩
  · dsimp only [copies, AddCommGrpCat.coe_of]
    intro n hn A B e d r hr hs
    obtain ⟨v, hv⟩ := exists_ne (0 : D.H n point)
    obtain ⟨x, hx⟩ := hs (fun i => d.symm (Finsupp.single i v))
    obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset (e x).support
    have hzero : e x i = 0 := Finsupp.notMem_support_iff.mp hi
    have hxi : r i x = d.symm (Finsupp.single i v) := congrFun hx i
    have hpoint : Finsupp.mapRange.addMonoidHom (D.pull n (inc i)) (e x) =
        Finsupp.single i v := (hr i x).symm.trans ((congrArg d hxi).trans (d.apply_symm_apply _))
    have hc := DFunLike.congr_fun hpoint i
    change D.pull n (inc i) (e x i) = Finsupp.single i v i at hc
    rw [hzero, map_zero, Finsupp.single_eq_same] at hc
    exact hv hc.symm
