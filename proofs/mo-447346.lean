import OMAStatements.S_mo_447346

open OMA.S_mo_447346

namespace OMA.P_mo_447346

theorem add_zero' (G : AbGrp) (a : G.Carrier) : G.add a G.zero = a := by
  rw [G.add_comm]; exact G.zero_add a

theorem add_neg' (G : AbGrp) (a : G.Carrier) : G.add a (G.neg a) = G.zero := by
  rw [G.add_comm]; exact G.neg_add_cancel a

theorem neg_zero' (H : AbGrp) : H.neg H.zero = H.zero :=
  (add_zero' H _).symm.trans (H.neg_add_cancel _)

theorem eq_of_sub (G : AbGrp) (a b : G.Carrier) (h : G.add a (G.neg b) = G.zero) : a = b := by
  have : G.add (G.add a (G.neg b)) b = b := by rw [h]; exact G.zero_add b
  rw [G.add_assoc, G.neg_add_cancel, add_zero'] at this
  exact this

theorem sub_add' (G : AbGrp) (a c : G.Carrier) : G.add (G.add a (G.neg c)) c = a := by
  rw [G.add_assoc, G.neg_add_cancel, add_zero']

theorem hom_sub {G H : AbGrp} (f : AbHom G H) (a b : G.Carrier) :
    f.toFun (G.add a (G.neg b)) = H.add (f.toFun a) (H.neg (f.toFun b)) := by
  rw [f.map_add, f.map_neg]

theorem inj_of_ker {G H : AbGrp} (f : AbHom G H)
    (h : ∀ a, f.toFun a = H.zero → a = G.zero) : IsAbInj f := by
  intro a b hab
  apply eq_of_sub G
  apply h
  rw [hom_sub, hab, add_neg']

theorem ker_of_inj {G H : AbGrp} (f : AbHom G H) (hf : IsAbInj f) (a : G.Carrier)
    (h : f.toFun a = H.zero) : a = G.zero :=
  hf _ _ (h.trans f.map_zero.symm)

def comp {G H K : AbGrp} (g : AbHom H K) (f : AbHom G H) : AbHom G K where
  toFun a := g.toFun (f.toFun a)
  map_zero := by simp only [f.map_zero, g.map_zero]
  map_add a b := by simp only [f.map_add, g.map_add]
  map_neg a := by simp only [f.map_neg, g.map_neg]

theorem iso_trans {G H K : AbGrp} : AbIso G H → AbIso H K → AbIso G K := by
  rintro ⟨f, hf1, hf2⟩ ⟨g, hg1, hg2⟩
  refine ⟨comp g f, fun a b h => hf1 _ _ (hg1 _ _ h), fun c => ?_⟩
  obtain ⟨b, hb⟩ := hg2 c
  obtain ⟨a, ha⟩ := hf2 b
  exact ⟨a, (congrArg g.toFun ha).trans hb⟩

theorem iso_symm {G H : AbGrp} (f : AbHom G H) (hf : IsAbIso f) : AbIso H G := by
  let g : H.Carrier → G.Carrier := fun b => Classical.choose (hf.2 b)
  have hg : ∀ b, f.toFun (g b) = b := fun b => Classical.choose_spec (hf.2 b)
  refine ⟨⟨g, ?_, ?_, ?_⟩, ?_, ?_⟩
  · apply hf.1; rw [hg, f.map_zero]
  · intro a b; apply hf.1; rw [hg, f.map_add, hg, hg]
  · intro a; apply hf.1; rw [hg, f.map_neg, hg]
  · intro a b hab
    calc a = f.toFun (g a) := (hg a).symm
      _ = f.toFun (g b) := congrArg f.toFun hab
      _ = b := hg b
  · intro a; exact ⟨f.toFun a, hf.1 _ _ (hg _)⟩

theorem five {L1 L2 : HomotopyLES} (M : LESMorphism L1 L2)
    (hF : ∀ k, IsAbIso (M.fF k)) (hE : ∀ k, IsAbIso (M.fE k)) (j : Nat) :
    IsAbIso (M.fB (j+1)) := by
  constructor
  · apply inj_of_ker
    intro b hb
    have h1 : (M.fF j).toFun ((L1.bdry j).toFun b) = (L2.F j).zero := by
      rw [← M.comm_bdry, hb, (L2.bdry j).map_zero]
    have h2 := ker_of_inj _ (hF j).1 _ h1
    obtain ⟨e, he⟩ := ((L1.exact_B j) b).1 h2
    have h3 : (L2.p (j+1)).toFun ((M.fE (j+1)).toFun e) = (L2.B (j+1)).zero := by
      rw [M.comm_p, he, hb]
    obtain ⟨y, hy⟩ := ((L2.exact_E (j+1)) _).1 h3
    obtain ⟨x, hx⟩ := (hF (j+1)).2 y
    have h4 : (L1.i (j+1)).toFun x = e := by
      apply (hE (j+1)).1
      rw [← M.comm_i, hx, hy]
    rw [← he]
    exact ((L1.exact_E (j+1)) e).2 ⟨x, h4⟩
  · intro b'
    obtain ⟨x, hx⟩ := (hF j).2 ((L2.bdry j).toFun b')
    have h1 : (M.fE j).toFun ((L1.i j).toFun x) = (L2.E j).zero := by
      rw [← M.comm_i, hx]
      exact ((L2.exact_F j) _).2 ⟨b', rfl⟩
    have h2 := ker_of_inj _ (hE j).1 _ h1
    obtain ⟨b, hb⟩ := ((L1.exact_F j) x).1 h2
    have h3 : (L2.bdry j).toFun ((L2.B (j+1)).add b'
        ((L2.B (j+1)).neg ((M.fB (j+1)).toFun b))) = (L2.F j).zero := by
      rw [hom_sub, M.comm_bdry, hb, hx, add_neg']
    obtain ⟨e', he'⟩ := ((L2.exact_B j) _).1 h3
    obtain ⟨e, he⟩ := (hE (j+1)).2 e'
    refine ⟨(L1.B (j+1)).add b ((L1.p (j+1)).toFun e), ?_⟩
    rw [(M.fB (j+1)).map_add, ← M.comm_p, he, he',
      (L2.B (j+1)).add_comm ((M.fB (j+1)).toFun b), sub_add']

theorem asph (L : HomotopyLES) (hF : ∀ k, 1 ≤ k → IsAbZero (L.F k))
    (hE : ∀ k, 1 ≤ k → IsAbZero (L.E k)) (hi : IsAbInj (L.i 0)) :
    ∀ k, 1 ≤ k → IsAbZero (L.B k) := by
  intro k hk b
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : (L.bdry j).toFun b = (L.F j).zero := by
    cases j with
    | zero =>
      apply ker_of_inj _ hi
      exact ((L.exact_F 0) _).2 ⟨b, rfl⟩
    | succ n => exact hF (n+1) (by omega) _
  obtain ⟨e, he⟩ := ((L.exact_B j) b).1 h1
  rw [← he, hE (j+1) (by omega) e]
  exact (L.p (j+1)).map_zero

theorem parity {C : AbGrp} (fz : C.Carrier → Int) (g : C.Carrier → Bool)
    (fz_add : ∀ x y, fz (C.add x y) = fz x + fz y)
    (fz_inj : ∀ x y, fz x = fz y → x = y)
    (fz_surj : ∀ n : Int, ∃ x, fz x = n)
    (g_add : ∀ x y, g (C.add x y) = xor (g x) (g y))
    (g_surj : ∃ x, g x = true) :
    ∀ x, g x = false → ∃ y, x = C.add y y := by
  obtain ⟨u, hu⟩ := fz_surj 1
  have decomp : ∀ x, ∃ y, (x = C.add y y ∨ x = C.add (C.add y y) u) := by
    intro x
    obtain ⟨k, hk⟩ : ∃ k, fz x = 2 * k ∨ fz x = 2 * k + 1 := ⟨fz x / 2, by omega⟩
    obtain ⟨y, hy⟩ := fz_surj k
    refine ⟨y, ?_⟩
    rcases hk with hk | hk
    · left; apply fz_inj; have := fz_add y y; omega
    · right; apply fz_inj
      have h1 := fz_add (C.add y y) u
      have h2 := fz_add y y
      omega
  have gyy : ∀ y, g (C.add y y) = false := by
    intro y; rw [g_add]; cases g y <;> rfl
  have gu : g u = true := by
    obtain ⟨x, hx⟩ := g_surj
    obtain ⟨y, hy | hy⟩ := decomp x
    · rw [hy, gyy] at hx; exact absurd hx (by decide)
    · rw [hy, g_add, gyy] at hx; simpa using hx
  intro x hx
  obtain ⟨y, hy | hy⟩ := decomp x
  · exact ⟨y, hy⟩
  · rw [hy, g_add, gyy, gu] at hx; exact absurd hx (by decide)

theorem B1_iso (B F : AbGrp) (d : AbHom B F) (d_inj : IsAbInj d) (fz : F.Carrier → Int)
    (fz_zero : fz F.zero = 0) (fz_add : ∀ x y, fz (F.add x y) = fz x + fz y)
    (fz_neg : ∀ x, fz (F.neg x) = - fz x)
    (fz_inj : ∀ x y, fz x = fz y → x = y) (fz_surj : ∀ n : Int, ∃ x, fz x = n)
    (ev : ∀ b, ∃ k, fz (d.toFun b) = 2 * k)
    (img : ∀ y : F.Carrier, ∃ b, d.toFun b = F.add y y) : AbIso B ZGrp := by
  refine ⟨⟨fun b => fz (d.toFun b) / 2, ?_, ?_, ?_⟩, ?_, ?_⟩
  · show fz (d.toFun B.zero) / 2 = 0
    have : fz (d.toFun B.zero) = 0 := by rw [d.map_zero, fz_zero]
    omega
  · intro a b
    show fz (d.toFun (B.add a b)) / 2 = fz (d.toFun a) / 2 + fz (d.toFun b) / 2
    have : fz (d.toFun (B.add a b)) = fz (d.toFun a) + fz (d.toFun b) := by
      rw [d.map_add, fz_add]
    obtain ⟨k, hk⟩ := ev a
    obtain ⟨l, hl⟩ := ev b
    omega
  · intro a
    show fz (d.toFun (B.neg a)) / 2 = -(fz (d.toFun a) / 2)
    have : fz (d.toFun (B.neg a)) = - fz (d.toFun a) := by
      rw [d.map_neg, fz_neg]
    obtain ⟨k, hk⟩ := ev a
    omega
  · intro a b h
    have h' : fz (d.toFun a) / 2 = fz (d.toFun b) / 2 := h
    obtain ⟨k, hk⟩ := ev a
    obtain ⟨l, hl⟩ := ev b
    apply d_inj; apply fz_inj; omega
  · intro n
    obtain ⟨y, hy⟩ := fz_surj n
    obtain ⟨b, hb⟩ := img y
    refine ⟨b, ?_⟩
    show fz (d.toFun b) / 2 = n
    have : fz (d.toFun b) = fz y + fz y := by rw [hb, fz_add]
    omega

theorem B1_Z (L : HomotopyLES) (hE1 : IsAbZero (L.E 1)) (hF0 : AbIso (L.F 0) ZGrp)
    (hE0 : AbIso (L.E 0) Z2Grp) (hi : IsAbSurj (L.i 0)) : AbIso (L.B 1) ZGrp := by
  obtain ⟨φ, φi, φs⟩ := hF0
  obtain ⟨ψ, ψi, ψs⟩ := hE0
  obtain ⟨fz, fz0, fza, fzn, fzi, fzs⟩ : ∃ fz : (L.F 0).Carrier → Int,
      fz (L.F 0).zero = 0 ∧ (∀ x y, fz ((L.F 0).add x y) = fz x + fz y) ∧
      (∀ x, fz ((L.F 0).neg x) = - fz x) ∧ (∀ x y, fz x = fz y → x = y) ∧
      (∀ n : Int, ∃ x, fz x = n) :=
    ⟨fun x => φ.toFun x, φ.map_zero, φ.map_add, φ.map_neg, φi, φs⟩
  obtain ⟨g, ga, gs, gk⟩ : ∃ g : (L.F 0).Carrier → Bool,
      (∀ x y, g ((L.F 0).add x y) = xor (g x) (g y)) ∧ (∃ x, g x = true) ∧
      (∀ x, g x = false ↔ (L.i 0).toFun x = (L.E 0).zero) := by
    refine ⟨fun x => ψ.toFun ((L.i 0).toFun x), ?_, ?_, ?_⟩
    · intro x y
      exact (congrArg ψ.toFun ((L.i 0).map_add x y)).trans (ψ.map_add _ _)
    · obtain ⟨e, he⟩ := ψs true
      obtain ⟨x, hx⟩ := hi e
      exact ⟨x, (congrArg ψ.toFun hx).trans he⟩
    · intro x
      constructor
      · intro h
        exact ψi _ _ (h.trans ψ.map_zero.symm)
      · intro h
        exact (congrArg ψ.toFun h).trans ψ.map_zero
  have d_inj : IsAbInj (L.bdry 0) := by
    apply inj_of_ker
    intro b hb
    obtain ⟨e, he⟩ := ((L.exact_B 0) b).1 hb
    rw [← he, hE1 e]
    exact (L.p 1).map_zero
  refine B1_iso (L.B (0+1)) (L.F 0) (L.bdry 0) d_inj fz fz0 fza fzn fzi fzs ?_ ?_
  · intro b
    have h0 : (L.i 0).toFun ((L.bdry 0).toFun b) = (L.E 0).zero :=
      ((L.exact_F 0) _).2 ⟨b, rfl⟩
    obtain ⟨y, hy⟩ := parity fz g fza fzi fzs ga gs _ ((gk _).2 h0)
    refine ⟨fz y, ?_⟩
    have := fza y y
    rw [hy]
    omega
  · intro y
    have hg : g ((L.F 0).add y y) = false := by
      rw [ga]; cases g y <;> rfl
    obtain ⟨b, hb⟩ := ((L.exact_F 0) _).1 ((gk _).1 hg)
    exact ⟨b, hb⟩

theorem B2_Z (L : HomotopyLES) (hF1 : IsAbZero (L.F 1)) (hF2 : IsAbZero (L.F 2))
    (hE2 : AbIso (L.E 2) ZGrp) : AbIso (L.B 2) ZGrp := by
  have hp : IsAbIso (L.p 2) := by
    constructor
    · apply inj_of_ker
      intro e he
      obtain ⟨a, ha⟩ := ((L.exact_E 2) e).1 he
      rw [← ha, hF2 a]
      exact (L.i 2).map_zero
    · intro b
      exact ((L.exact_B 1) b).1 (hF1 _)
  exact iso_trans (iso_symm _ hp) hE2

theorem nz (G : AbGrp) (h : AbIso G ZGrp) : ¬ IsAbZero G := by
  intro hz
  obtain ⟨f, -, fs⟩ := h
  obtain ⟨a, ha⟩ := fs (1 : Int)
  rw [hz a, f.map_zero] at ha
  have h01 : (0 : Int) = 1 := ha
  omega

def TrivGrp : AbGrp where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl

def Bfam : Nat → AbGrp
  | 0 => TrivGrp
  | _ + 1 => ZGrp

def idHom (G : AbGrp) : AbHom G G := ⟨fun a => a, rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem idHom_iso (G : AbGrp) : IsAbIso (idHom G) := ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

def zeroHom (G H : AbGrp) : AbHom G H :=
  ⟨fun _ => H.zero, rfl, fun _ _ => (H.zero_add H.zero).symm, fun _ => (neg_zero' H).symm⟩

def LZ : HomotopyLES where
  F := fun _ => ZGrp
  E := fun _ => TrivGrp
  B := Bfam
  B0_zero := fun _ => rfl
  i := fun _ => zeroHom _ _
  p := fun _ => zeroHom _ _
  bdry := fun _ => idHom ZGrp
  exact_E := fun _ _ => ⟨fun _ => ⟨(0 : Int), rfl⟩, fun _ => rfl⟩
  exact_B := fun _ _ => ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  exact_F := fun _ b => ⟨fun _ => ⟨b, rfl⟩, fun _ => rfl⟩

def MZ : LESMorphism LZ LZ where
  fF := fun _ => idHom _
  fE := fun _ => idHom _
  fB := fun _ => idHom _
  comm_i := fun _ _ => rfl
  comm_p := fun _ _ => rfl
  comm_bdry := fun _ _ => rfl

theorem hZ1 : AbIso (LZ.B 1) ZGrp := ⟨idHom ZGrp, idHom_iso ZGrp⟩

theorem hZ2 : AbIso (LZ.B 2) ZGrp := ⟨idHom ZGrp, idHom_iso ZGrp⟩

def LD : HomotopyLES where
  F := fun _ => TrivGrp
  E := fun _ => TrivGrp
  B := fun _ => TrivGrp
  B0_zero := fun _ => rfl
  i := fun _ => idHom _
  p := fun _ => idHom _
  bdry := fun _ => idHom _
  exact_E := fun _ _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_B := fun _ _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩
  exact_F := fun _ _ => ⟨fun _ => ⟨(), rfl⟩, fun _ => rfl⟩

end OMA.P_mo_447346

theorem OMA.solution : type_of% @OMA.S_mo_447346.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A B s r h
    have hs : IsAbInj s := fun a b hab => by
      calc a = r.toFun (s.toFun a) := (h a).symm
        _ = r.toFun (s.toFun b) := by rw [hab]
        _ = b := h b
    exact ⟨hs, fun a => ⟨s.toFun a, h a⟩, ⟨fun hh => hh.2, fun hh => ⟨hs, hh⟩⟩⟩
  · intro L1 L2 M hF hE k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact OMA.P_mo_447346.five M hF hE j
  · intro L hF hE hi
    have hB := OMA.P_mo_447346.asph L hF hE hi
    refine ⟨hB, ?_⟩
    intro Ω Γ hΩ k hk
    refine ⟨fun a b _ => (hΩ k hk a).trans (hΩ k hk b).symm, fun b => ⟨(Ω k).zero, ?_⟩⟩
    rw [(Γ k).map_zero]
    exact (hB k hk b).symm
  · intro L_loop L_emb M hF hE hE1 hF0 hE0 hi hF1 hF2 hE2
    have hfB : ∀ k, 1 ≤ k → IsAbIso (M.fB k) := by
      intro k hk
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact OMA.P_mo_447346.five M hF hE j
    have h1 : AbIso (L_emb.B 1) ZGrp :=
      OMA.P_mo_447346.iso_trans (OMA.P_mo_447346.iso_symm _ (hfB 1 (by omega)))
        (OMA.P_mo_447346.B1_Z L_loop hE1 hF0 hE0 hi)
    have h2 : AbIso (L_emb.B 2) ZGrp :=
      OMA.P_mo_447346.iso_trans (OMA.P_mo_447346.iso_symm _ (hfB 2 (by omega)))
        (OMA.P_mo_447346.B2_Z L_loop hF1 hF2 hE2)
    exact ⟨hfB, h1, OMA.P_mo_447346.nz _ h1, h2, OMA.P_mo_447346.nz _ h2⟩
  · refine ⟨⟨OMA.P_mo_447346.LZ, OMA.P_mo_447346.LZ, OMA.P_mo_447346.MZ,
      fun _ => OMA.P_mo_447346.idHom_iso _, fun _ => OMA.P_mo_447346.idHom_iso _,
      fun _ _ => OMA.P_mo_447346.idHom_iso _, OMA.P_mo_447346.hZ1, OMA.P_mo_447346.hZ2,
      OMA.P_mo_447346.nz _ OMA.P_mo_447346.hZ2⟩,
      ⟨OMA.P_mo_447346.LD, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl⟩⟩
