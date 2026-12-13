import OMAStatements.S_mo_468373
import Mathlib

open OMA.S_mo_468373

namespace OMA.P_mo_468373

theorem dot_add (a b v : Vec3) : dot3 (a + b) v = dot3 a v + dot3 b v := by
  simp [dot3, Prod.fst_add, Prod.snd_add]
  ring

theorem dot_sub (a b v : Vec3) : dot3 (a - b) v = dot3 a v - dot3 b v := by
  simp [dot3, Prod.fst_sub, Prod.snd_sub]
  ring

theorem zero_of_dots (u v w m : Vec3) (h : det3 u v w ≠ 0)
    (ha : dot3 m u = 0) (hb : dot3 m v = 0) (hc : dot3 m w = 0) : m = 0 := by
  have hx : m.1 * det3 u v w = 0 := by
    unfold det3
    unfold dot3 at ha hb hc
    linear_combination (v.2.1*w.2.2-v.2.2*w.2.1)*ha +
      (w.2.1*u.2.2-w.2.2*u.2.1)*hb + (u.2.1*v.2.2-u.2.2*v.2.1)*hc
  have hy : m.2.1 * det3 u v w = 0 := by
    unfold det3
    unfold dot3 at ha hb hc
    linear_combination (v.2.2*w.1-v.1*w.2.2)*ha +
      (w.2.2*u.1-w.1*u.2.2)*hb + (u.2.2*v.1-u.1*v.2.2)*hc
  have hz : m.2.2 * det3 u v w = 0 := by
    unfold det3
    unfold dot3 at ha hb hc
    linear_combination (v.1*w.2.1-v.2.1*w.1)*ha +
      (w.1*u.2.1-w.2.1*u.1)*hb + (u.1*v.2.1-u.2.1*v.1)*hc
  exact Prod.ext ((mul_eq_zero.mp hx).resolve_right h)
    (Prod.ext ((mul_eq_zero.mp hy).resolve_right h) ((mul_eq_zero.mp hz).resolve_right h))

abbrev Degree := ℤ ×ₗ (ℤ ×ₗ ℤ)

def degree (u v w m : Vec3) : Degree := toLex (dot3 m u, toLex (dot3 m v, dot3 m w))

theorem degree_add (u v w a b : Vec3) :
    degree u v w (a + b) = degree u v w a + degree u v w b := by
  simp only [degree, dot_add, ← toLex_add]
  rfl

theorem degree_zero (u v w : Vec3) : degree u v w 0 = 0 := by
  simp [degree, dot3]

theorem degree_inj (u v w : Vec3) (hd : det3 u v w ≠ 0) :
    Function.Injective (degree u v w) := by
  intro a b h
  have e₁ := congrArg (fun d : Degree => (ofLex d).1) h
  have e₂ := congrArg (fun d : Degree => (ofLex (ofLex d).2).1) h
  have e₃ := congrArg (fun d : Degree => (ofLex (ofLex d).2).2) h
  apply sub_eq_zero.mp
  apply zero_of_dots u v w _ hd <;> rw [dot_sub] <;> apply sub_eq_zero.mpr
  · exact e₁
  · exact e₂
  · exact e₃

theorem degree_nonneg {u v w m : Vec3} (h : inDualCone u v w m) : 0 ≤ degree u v w m :=
  Prod.Lex.toLex_mono ⟨h.1, Prod.Lex.toLex_mono h.2⟩

theorem domain_mul_zero (D : IntDomain) (a : D.Carrier) : D.mul a D.zero = D.zero := by
  let t := D.mul a D.zero
  have h : t = D.add t t := by
    dsimp [t]
    rw [← D.mul_add, D.zero_add]
  calc
    t = D.add D.zero t := (D.zero_add _).symm
    _ = D.add (D.add (D.neg t) t) t := by rw [D.add_comm (D.neg t) t, D.add_neg]
    _ = D.add (D.neg t) (D.add t t) := D.add_assoc _ _ _
    _ = D.zero := by rw [← h, D.add_comm, D.add_neg]

theorem sum_only (D : IntDomain) (f : Vec3 → D.Carrier) (a : Vec3) (l : List Vec3)
    (hn : NoDup l) (hz : ∀ x ∈ l, x ≠ a → f x = D.zero) :
    sumList D f l = if a ∈ l then f a else D.zero := by
  induction l with
  | nil => simp [sumList]
  | cons x xs ih =>
    rcases hn with ⟨hnx, hns⟩
    rw [sumList, ih hns (fun y hy => hz y (List.mem_cons_of_mem _ hy))]
    by_cases h : x = a
    · subst x
      simp [hnx, D.add_comm (f a) D.zero, D.zero_add]
    · rw [hz x List.mem_cons_self h, D.zero_add]
      simp [Ne.symm h]

theorem units (u v w : Vec3) (hd : det3 u v w ≠ 0)
    (D : IntDomain) (f g : MonoidAlgElem D u v w)
    (h : ∀ m, mulCoeff f g m = if m = (0, 0, 0) then D.one else D.zero) :
    (∀ m, m ≠ (0, 0, 0) → f.coeff m = D.zero) ∧
      D.mul (f.coeff (0, 0, 0)) (g.coeff (0, 0, 0)) = D.one := by
  have h0 : mulCoeff f g 0 = D.one := by
    change mulCoeff f g (0, 0, 0) = D.one
    simpa using h (0, 0, 0)
  have hf : f.supp.toFinset.Nonempty := by
    by_contra hn
    have e : f.supp = [] := by simpa using Finset.not_nonempty_iff_eq_empty.mp hn
    exact D.zero_ne_one (by simpa [mulCoeff, e, sumList] using h0)
  have hg : g.supp.toFinset.Nonempty := by
    by_contra hn
    have e : g.supp = [] := by simpa using Finset.not_nonempty_iff_eq_empty.mp hn
    have hz (x : Vec3) : g.coeff x = D.zero := g.supp_zero x (by simp [e])
    unfold mulCoeff at h0
    rw [sum_only D _ (0 : Vec3) _ f.supp_nodup (by simp [hz, domain_mul_zero])] at h0
    exact D.zero_ne_one (by simpa [hz, domain_mul_zero] using h0)
  obtain ⟨a, ha, hfa⟩ := Finset.exists_max_image _ (degree u v w) hf
  obtain ⟨b, hb, hgb⟩ := Finset.exists_max_image _ (degree u v w) hg
  have e (x : Vec3) : x + vecSub (a + b) x = a + b := by
    change x + (a + b - x) = a + b
    abel
  have ha' : a ∈ f.supp := by simpa using ha
  have hb' : b ∈ g.supp := by simpa using hb
  have coeff : mulCoeff f g (a + b) = D.mul (f.coeff a) (g.coeff b) := by
    unfold mulCoeff
    rw [sum_only D _ a _ f.supp_nodup, if_pos ha']
    · change D.mul (f.coeff a) (g.coeff (a + b - a)) = _
      rw [add_comm a b, add_sub_cancel_right]
    · intro x hx hxa
      have hy : vecSub (a + b) x ∉ g.supp := by
        intro hy
        have hxle := hfa x (List.mem_toFinset.mpr hx)
        have hyle := hgb _ (List.mem_toFinset.mpr hy)
        have hs := congrArg (degree u v w) (e x)
        rw [degree_add, degree_add] at hs
        have hax : degree u v w a ≤ degree u v w x :=
          le_of_add_le_add_right (hs.symm.le.trans (add_le_add_right hyle _))
        exact hxa (degree_inj u v w hd (le_antisymm hxle hax))
      rw [g.supp_zero _ hy, domain_mul_zero]
  have hab : a + b = 0 := by
    by_contra hne
    have he := h (a + b)
    change a + b ≠ ((0, 0, 0) : Vec3) at hne
    rw [if_neg hne, coeff] at he
    exact (D.mul_eq_zero _ _ he).elim (f.supp_nonzero _ ha') (g.supp_nonzero _ hb')
  have hda := degree_nonneg (f.supp_cone _ ha')
  have hdb := degree_nonneg (g.supp_cone _ hb')
  have hs := congrArg (degree u v w) hab
  rw [degree_add, degree_zero] at hs
  have az : a = 0 := degree_inj u v w hd
    (by rw [degree_zero]; exact le_antisymm ((le_add_of_nonneg_right hdb).trans hs.le) hda)
  have bz : b = 0 := by simpa [az] using hab
  refine ⟨fun m hm => f.supp_zero m (fun hmem => hm ?_), ?_⟩
  · apply degree_inj u v w hd
    have hle := hfa m (List.mem_toFinset.mpr hmem)
    rw [az, degree_zero] at hle
    change degree u v w m = degree u v w 0
    rw [degree_zero]
    exact le_antisymm hle (degree_nonneg (f.supp_cone _ hmem))
  · rw [az, bz, zero_add] at coeff
    exact coeff.symm.trans h0

theorem cast_group_zero {G H : AbGroup} (h : G = H) :
    cast (congrArg AbGroup.Carrier h) G.zero = H.zero := by cases h; rfl

theorem eq_of_add_neg_zero (G : AbGroup) (x y : G.Carrier)
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  have right_zero (z : G.Carrier) : G.add z G.zero = z := by rw [G.add_comm, G.zero_add]
  calc
    x = G.add x G.zero := (right_zero _).symm
    _ = G.add x (G.add (G.neg y) y) := by rw [G.add_comm (G.neg y), G.add_neg]
    _ = G.add (G.add x (G.neg y)) y := (G.add_assoc _ _ _).symm
    _ = y := by rw [h, G.zero_add]

theorem page_iso (S : CoHomSS) (r : ℕ) (p q : ℤ)
    (ho : ∀ x, (S.d r p q).toFun x = (S.E r (p+r) (q-r+1)).zero)
    (hi : ∀ y, (S.d r (p-r) (q+r-1)).toFun y =
      (S.E r (p-r+(r : ℤ)) (q+r-1-r+1)).zero) :
    AbIso (S.E r p q) (S.E (r+1) p q) := by
  let F : AbHom (S.E r p q) (S.E (r+1) p q) :=
    ⟨fun x => S.proj r p q ⟨x, ho x⟩, S.proj_zero r p q,
      fun x y => S.proj_add r p q x y (ho x) (ho y)⟩
  refine ⟨F, ?_, ?_⟩
  · intro x y h
    have hz : F.toFun ((S.E r p q).add x ((S.E r p q).neg y)) = (S.E (r+1) p q).zero := by
      rw [F.map_add, h, ← F.map_add, (S.E r p q).add_neg, F.map_zero]
    obtain ⟨z, hz⟩ := S.proj_ker r p q _ (ho _) hz
    have hidx : S.E r (p-r+r) (q+r-1-r+1) = S.E r p q :=
      congr (congrArg (S.E r) (Int.sub_add_cancel p r)) (by omega)
    rw [hi z, cast_group_zero hidx] at hz
    exact eq_of_add_neg_zero _ _ _ hz.symm
  · intro z
    obtain ⟨x, _, hx⟩ := S.proj_surj r p q z
    exact ⟨x, hx⟩

theorem iso_trans {G H K : AbGroup} :
    AbIso G H → AbIso H K → AbIso G K := by
  rintro ⟨f, fi, fs⟩ ⟨g, gi, gs⟩
  refine ⟨⟨fun x => g.toFun (f.toFun x), by rw [f.map_zero, g.map_zero],
    fun x y => by rw [f.map_add, g.map_add]⟩, fun x y h => fi _ _ (gi _ _ h), ?_⟩
  intro z
  obtain ⟨y, rfl⟩ := gs z
  obtain ⟨x, rfl⟩ := fs y
  exact ⟨x, rfl⟩

end OMA.P_mo_468373

open OMA.P_mo_468373

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_468373.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v w hd
    refine ⟨?_, units u v w hd⟩
    intro m hm hn
    have neg_dot (v : Vec3) : dot3 (vecNeg m) v = -dot3 m v := by
      simp [vecNeg, dot3]
      ring
    obtain ⟨h₁,h₂,h₃⟩ := hm
    obtain ⟨n₁,n₂,n₃⟩ := hn
    rw [neg_dot] at n₁ n₂ n₃
    exact zero_of_dots u v w m hd (by omega) (by omega) (by omega)
  · intro B X Φ hs hz x
    obtain ⟨y, rfl⟩ := hs x
    rw [Φ.comm_d, hz ((B.d 2 0 (-1)).toFun y)]
    exact (Φ.map 2 2 (-2)).map_zero
  · intro S hs
    constructor
    · intro hd r hr
      induction r, hr using Nat.le_induction with
      | base => exact ⟨⟨id, rfl, fun _ _ => rfl⟩, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
      | succ r hr ih =>
        apply iso_trans ih
        apply page_iso
        · exact fun x => hs r (2+r) (-2-r+1) (Or.inr (by omega)) ((S.d r 2 (-2)).toFun x)
        · rcases hr.eq_or_lt with rfl | hlt
          · exact hd
          · intro x
            rw [hs r (2-r) (-2+r-1) (Or.inl (by omega)) x, (S.d r _ _).map_zero]
    · intro hz r hr
      induction r, hr using Nat.le_induction with
      | base => exact hz
      | succ r hr ih =>
        intro z
        obtain ⟨x, hx, rfl⟩ := S.proj_surj r 3 (-3) z
        have he : (⟨x, hx⟩ : {x // (S.d r 3 (-3)).toFun x =
          (S.E r (3+r) (-3-r+1)).zero}) = ⟨_, (S.d r 3 (-3)).map_zero⟩ :=
          Subtype.ext (ih x)
        rw [he, S.proj_zero]
