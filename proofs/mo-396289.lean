import OMAStatements.S_mo_396289
import Mathlib

open OMA.S_mo_396289

namespace OMA.P_mo_396289

variable {L : Type} (Q : IntQuadForm L)

@[local simp] theorem az (x : L) : Q.add x Q.zero = x := by rw [Q.add_comm, Q.zero_add]
@[local simp] theorem qz : Q.q Q.zero = 0 := by
  simpa only [Q.zero_smul, zero_mul] using Q.q_smul 0 Q.zero
@[local simp] theorem sz (k : Int) : Q.smul k Q.zero = Q.zero := by
  rw [← Q.zero_smul Q.zero, ← Q.mul_smul, mul_zero]
theorem bs (x y : L) : bilin Q x y = bilin Q y x := by
  unfold bilin
  rw [Q.add_comm x y]
  omega
theorem ba (x y z : L) : bilin Q (Q.add x y) z = bilin Q x z + bilin Q y z :=
  Q.bilin_add_left x y z
theorem bm (k : Int) (x y : L) : bilin Q (Q.smul k x) y = k * bilin Q x y :=
  Q.bilin_smul_left k x y
@[local simp] theorem bz (x : L) : bilin Q x Q.zero = 0 := by simp [bilin]
theorem qq (x y : L) : Q.q (Q.add x y) = Q.q x + Q.q y + bilin Q x y := by
  unfold bilin
  omega
theorem bb (x : L) : bilin Q x x = 2 * Q.q x := by
  have h : Q.add x x = Q.smul 2 x := by
    have h := (Q.add_smul 1 1 x).symm
    norm_num [Q.one_smul] at h
    exact h
  have hq := qq Q x x
  rw [h, Q.q_smul] at hq
  omega
theorem ec (x y : L) (p : L × Int × Int) :
    eichlerEFun Q x (eichlerEFun Q y p) = eichlerEFun Q (Q.add x y) p := by
  apply Prod.ext
  · change Q.add (Q.add p.1 (Q.smul p.2.2 y)) (Q.smul p.2.2 x) = _
    rw [Q.add_assoc, eichlerEFun, Q.smul_add, Q.add_comm (Q.smul p.2.2 y)]
  · apply Prod.ext
    · simp only [eichlerEFun, ba, bm, qq, bs Q p.1 (Q.add x y), ba, ← bs Q p.1 x,
        ← bs Q p.1 y, bs Q y x]
      ring
    · rfl
@[local simp] theorem ez (p : L × Int × Int) : eichlerEFun Q Q.zero p = p := by
  rcases p with ⟨v,a,b⟩
  simp [eichlerEFun]
def E (x : L) : OrthIso (addHyp Q) where
  toFun := eichlerEFun Q x
  invFun := eichlerEFun Q (Q.neg x)
  left_inv p := by rw [ec, Q.neg_add_cancel, ez]
  right_inv p := by rw [ec, Q.add_comm x, Q.neg_add_cancel, ez]
  map_add p r := by
    apply Prod.ext
    · simp only [eichlerEFun, addHyp, Q.add_smul]
      rw [Q.add_assoc, Q.add_assoc, ← Q.add_assoc r.1,
        Q.add_comm r.1 (Q.smul p.2.2 x), Q.add_assoc]
    · exact Prod.ext (by simp [eichlerEFun, addHyp, ba]; ring) rfl
  map_smul k p := by
    apply Prod.ext
    · simp [eichlerEFun, addHyp, Q.smul_add, Q.mul_smul]
    · exact Prod.ext (by simp [eichlerEFun, addHyp, bm]; ring) rfl
  map_q p := by
    simp [eichlerEFun, addHyp, qq, Q.q_smul, bm, bs Q p.1 (Q.smul p.2.2 x)]
    rw [bs Q x p.1]
    ring

theorem mb {A : IntQuadForm L} (g : OrthIso A) (v w : L) :
    bilin A (g.toFun v) (g.toFun w) = bilin A v w := by
  simp only [bilin, ← g.map_add, g.map_q]
theorem bh (p r : L × Int × Int) :
    bilin (addHyp Q) p r = bilin Q p.1 r.1 + p.2.1 * r.2.2 + p.2.2 * r.2.1 := by
  simp only [bilin, addHyp]
  ring
def f : L × Int × Int := (Q.zero, 0, 1)
def liftL (v : L) : L × Int × Int := (v, 0, 0)
@[local simp] theorem be (p : L × Int × Int) : bilin (addHyp Q) p (hypE Q) = p.2.2 := by
  simp [bh, hypE]
@[local simp] theorem bf (p : L × Int × Int) : bilin (addHyp Q) p (f Q) = p.2.1 := by
  simp [bh, f]
theorem coords (g : OrthIso (addHyp Q)) (he : g.toFun (hypE Q) = hypE Q)
    (hf : g.toFun (f Q) = f Q) (p : L × Int × Int) : (g.toFun p).2 = p.2 := by
  exact Prod.ext (by simpa [hf] using mb g p (f Q)) (by simpa [he] using mb g p (hypE Q))
theorem lift_map (g : OrthIso (addHyp Q)) (he : g.toFun (hypE Q) = hypE Q)
    (hf : g.toFun (f Q) = f Q) (v : L) :
    g.toFun (liftL v) = liftL (g.toFun (liftL v)).1 :=
  Prod.ext rfl (coords Q g he hf (liftL v))
theorem fixes_both (g : OrthIso (addHyp Q)) (he : g.toFun (hypE Q) = hypE Q)
    (hf : g.toFun (f Q) = f Q) : ∃ s : OrthIso Q, OrthEq g (embedOrth Q s) := by
  have hi (p : L × Int × Int) (h : g.toFun p = p) : g.invFun p = p := by
    conv_lhs => rw [← h]
    exact g.left_inv p
  have hl := lift_map Q g he hf
  have hr := lift_map Q (orthInv g) (hi _ he) (hi _ hf)
  refine ⟨⟨fun v => (g.toFun (liftL v)).1, fun v => (g.invFun (liftL v)).1,
    fun v => by rw [← hl, g.left_inv]; rfl, fun v => by change (g.toFun (liftL ((orthInv g).toFun (liftL v)).1)).1 = v; rw [← hr]; exact congrArg Prod.fst (g.right_inv _),
    fun v w => ?_, fun k v => ?_, fun v => ?_⟩, ?_⟩
  · exact congrArg Prod.fst (g.map_add (liftL v) (liftL w))
  · simpa only [addHyp, liftL, mul_zero] using congrArg Prod.fst (g.map_smul k (liftL v))
  · have hq := g.map_q (liftL v)
    rw [hl v] at hq
    simpa only [liftL, addHyp, mul_zero, add_zero] using hq
  · rintro ⟨v,a,b⟩
    let A := addHyp Q
    have hp : (v,a,b) = A.add (A.add (liftL v) (A.smul a (hypE Q))) (A.smul b (f Q)) := by
      simp [A, addHyp, liftL, hypE, f]
    conv_lhs => rw [hp, g.map_add, g.map_add, g.map_smul, g.map_smul, he, hf, hl v]
    simp [A, addHyp, liftL, hypE, f, embedOrth]

theorem stab (g : OrthIso (addHyp Q)) (he : g.toFun (hypE Q) = hypE Q) :
    ∃ x s, OrthEq g (orthComp (E Q x) (embedOrth Q s)) := by
  let x := (g.toFun (f Q)).1
  have hb : (g.toFun (f Q)).2.2 = 1 := by simpa [he, f] using mb g (f Q) (hypE Q)
  have hgf : g.toFun (f Q) = (E Q x).toFun (f Q) := by
    have hq := g.map_q (f Q)
    change Q.q x + (g.toFun (f Q)).2.1 * (g.toFun (f Q)).2.2 = Q.q Q.zero + 0 * 1 at hq
    rw [hb] at hq
    have ha : (g.toFun (f Q)).2.1 = -Q.q x := by simp at hq; omega
    exact Prod.ext (by simp [E, eichlerEFun, f, Q.one_smul, x, Q.zero_add])
      (Prod.ext (by simpa [E, eichlerEFun, f, bs Q Q.zero x] using ha) hb)
  have ee : ∀ y, (E Q y).toFun (hypE Q) = hypE Q := by
    intro y
    simp [E, eichlerEFun, hypE, Q.zero_smul, bs Q Q.zero y]
  let h := orthComp (orthInv (E Q x)) g
  have hh : h.toFun (hypE Q) = hypE Q := by
    change (E Q x).invFun (g.toFun (hypE Q)) = _
    rw [he]
    exact (congrArg (E Q x).invFun (ee x)).symm.trans ((E Q x).left_inv _)
  have hf : h.toFun (f Q) = f Q := by
    change (E Q x).invFun (g.toFun (f Q)) = _
    rw [hgf, (E Q x).left_inv]
  obtain ⟨s,hs⟩ := fixes_both Q h hh hf
  refine ⟨x,s,fun p => ?_⟩
  exact ((E Q x).right_inv (g.toFun p)).symm.trans (congrArg (E Q x).toFun (hs p))

theorem genE (x : L) : WallGen Q (E Q x) := .of_eichlerE x _ (fun _ => rfl)
theorem genInv {g : OrthIso (addHyp Q)} (hg : WallGen Q g) : WallGen Q (orthInv g) := by
  induction hg with
  | of_embed s => exact .of_eq (.of_embed (orthInv s)) (fun _ => rfl)
  | of_eichlerE x g hg =>
    apply WallGen.of_eq (genE Q (Q.neg x))
    intro p
    change _ = g.invFun p
    have hh := congrArg (eichlerEFun Q (Q.neg x)) (g.right_inv p)
    rw [hg, ec, Q.neg_add_cancel, ez] at hh
    exact hh.symm
  | of_swap => exact .of_eq .of_swap (fun _ => rfl)
  | of_neg => exact .of_eq .of_neg (fun _ => rfl)
  | of_comp _ _ hf hg => exact .of_eq (.of_comp hg hf) (fun _ => rfl)
  | @of_eq f g _ he hf =>
    apply WallGen.of_eq hf
    intro p
    have hh := congrArg f.invFun (he (g.invFun p))
    rw [f.left_inv, g.right_inv] at hh
    exact hh.symm

theorem classify (g : OrthIso (addHyp zeroQuadForm)) :
    OrthEq g (orthId (addHyp zeroQuadForm)) ∨ OrthEq g (hypNeg zeroQuadForm) ∨
    OrthEq g (hypSwap zeroQuadForm) ∨
    OrthEq g (orthComp (hypNeg zeroQuadForm) (hypSwap zeroQuadForm)) := by
  let Z := zeroQuadForm
  let A := addHyp Z
  rcases h₁ : g.toFun (hypE Z) with ⟨⟨⟩,a,b⟩
  rcases h₂ : g.toFun (f Z) with ⟨⟨⟩,c,d⟩
  have hab : a * b = 0 := by
    have h := g.map_q (hypE Z)
    rw [h₁] at h
    simpa [Z, addHyp, zeroQuadForm, hypE] using h
  have hcd : c * d = 0 := by
    have h := g.map_q (f Z)
    rw [h₂] at h
    simpa [Z, addHyp, zeroQuadForm, f] using h
  have hp : a * d + b * c = 1 := by
    have h := mb g (hypE Z) (f Z)
    rw [h₁, h₂, bh, bh] at h
    simpa [Z, bilin, zeroQuadForm, f, hypE] using h
  have formula (u v : Int) : g.toFun ((),u,v) = ((), u*a + v*c, u*b + v*d) := by
    have h : ((),u,v) = A.add (A.smul u (hypE Z)) (A.smul v (f Z)) := by
      simp [A, Z, addHyp, zeroQuadForm, hypE, f]
    rw [h, g.map_add, g.map_smul, g.map_smul, h₁, h₂]
    rfl
  rcases mul_eq_zero.mp hab with ha | hb
  · rw [ha, zero_mul, zero_add] at hp
    have hd : d = 0 := (mul_eq_zero.mp hcd).resolve_left (fun hc => by simp [hc] at hp)
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp with ⟨hb,hc⟩ | ⟨hb,hc⟩
    · exact Or.inr (Or.inr (Or.inl (by rintro ⟨⟨⟩,u,v⟩; simpa [ha,hb,hc,hd,hypSwap] using formula u v)))
    · exact Or.inr (Or.inr (Or.inr (by rintro ⟨⟨⟩,u,v⟩; simpa [ha,hb,hc,hd,orthComp,hypNeg,hypSwap] using formula u v)))
  · rw [hb, zero_mul, add_zero] at hp
    have hc : c = 0 := (mul_eq_zero.mp hcd).resolve_right (fun hd => by simp [hd] at hp)
    rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hp with ⟨ha,hd⟩ | ⟨ha,hd⟩
    · exact Or.inl (by rintro ⟨⟨⟩,u,v⟩; simpa [ha,hb,hc,hd,orthId] using formula u v)
    · exact Or.inr (Or.inl (by rintro ⟨⟨⟩,u,v⟩; simpa [ha,hb,hc,hd,hypNeg] using formula u v))

theorem gid : WallGen Q (orthId (addHyp Q)) :=
  .of_eq (.of_embed (orthId Q)) (fun _ => rfl)

end OMA.P_mo_396289

open OMA.P_mo_396289

theorem OMA.solution : type_of% @OMA.S_mo_396289.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L Q
    let F := fun x => orthComp (hypSwap Q) (orthComp (E Q x) (hypSwap Q))
    refine ⟨⟨E Q,F,fun _ _ => rfl,fun _ _ => rfl,ez Q,ec Q,fun _ _ => rfl,
      fun x => .of_comp .of_swap (.of_comp (genE Q x) .of_swap),?_,?_⟩,?_⟩
    · intro s x p
      simp only [orthComp, orthInv, embedOrth, E, eichlerEFun, s.map_add, s.map_smul,
        s.right_inv, s.map_q]
      have hb := mb s (s.invFun p.1) x
      rw [s.right_inv] at hb
      rw [hb]
    · intro g he
      obtain ⟨x,s,hs⟩ := stab Q g he
      refine ⟨x,s,hs,.of_eq (.of_comp (genE Q x) (.of_embed s)) (fun p => (hs p).symm),?_⟩
      intro y t ht
      have eq (p) := (ht p).symm.trans (hs p)
      constructor
      · have h := congrArg Prod.fst (eq (f Q))
        simpa [orthComp, E, embedOrth, eichlerEFun, f, Q.one_smul, show ∀ w : OrthIso Q, w.toFun Q.zero = Q.zero by
          intro w
          simpa only [Q.zero_smul] using w.map_smul 0 Q.zero, Q.zero_add] using h
      · intro v
        simpa [orthComp, E, embedOrth, eichlerEFun, liftL, Q.zero_smul, az] using congrArg Prod.fst (eq (liftL v))
    · intro g
      constructor
      · intro hg
        exact ⟨orthInv g, genInv Q hg, g.left_inv _⟩
      · rintro ⟨h,hh,he⟩
        have hfix : (orthComp h g).toFun (hypE Q) = hypE Q := he
        obtain ⟨x,s,hs⟩ := stab Q (orthComp h g) hfix
        have hw := WallGen.of_eq (.of_comp (genE Q x) (.of_embed s)) (fun p => (hs p).symm)
        exact .of_eq (.of_comp (genInv Q hh) hw) (fun p => h.left_inv (g.toFun p))
  · intro g
    refine ⟨?_, classify g⟩
    rcases classify g with h | h | h | h
    · exact .of_eq (gid _) (fun p => (h p).symm)
    · exact .of_eq .of_neg (fun p => (h p).symm)
    · exact .of_eq .of_swap (fun p => (h p).symm)
    · exact .of_eq (.of_comp .of_neg .of_swap) (fun p => (h p).symm)
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> intro h <;> have h' := congrArg Prod.snd (h ((),1,0)) <;>
      norm_num [orthComp, orthId, hypNeg, hypSwap] at h'
