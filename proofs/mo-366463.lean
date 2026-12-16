import OMAStatements.S_mo_366463
import Mathlib

open OMA.S_mo_366463

namespace OMA.P_mo_366463

instance instZ (A : AbGroup) : Zero A.Carrier := ⟨A.zero⟩
instance instA (A : AbGroup) : Add A.Carrier := ⟨A.add⟩
instance instN (A : AbGroup) : Neg A.Carrier := ⟨A.neg⟩

instance instACG (A : AbGroup) : AddCommGroup A.Carrier where
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  add_comm := A.add_comm
  neg_add_cancel a := by
    show A.add (A.neg a) a = A.zero
    rw [A.add_comm]; exact A.add_neg a
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

def toAMH {A B : AbGroup} (f : AbHom A B) : A.Carrier →+ B.Carrier where
  toFun := f.toFun
  map_zero' := f.map_zero
  map_add' := f.map_add

def freeAMH {r : Nat} {B : AbGroup} (f : AbHom (freeAbGroup r) B) : (Fin r → ℤ) →+ B.Carrier where
  toFun := f.toFun
  map_zero' := f.map_zero
  map_add' := f.map_add

def homComp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add x y := by rw [f.map_add, g.map_add]

theorem iso_comp {A B C : AbGroup} (g : AbHom B C) (f : AbHom A B)
    (hg : IsGroupIso g) (hf : IsGroupIso f) : IsGroupIso (homComp g f) := by
  refine ⟨fun x y h => hf.1 _ _ (hg.1 _ _ h), fun z => ?_⟩
  obtain ⟨y, rfl⟩ := hg.2 z
  obtain ⟨x, rfl⟩ := hf.2 y
  exact ⟨x, rfl⟩

theorem step {X0 X1 Y0 Y1 S0 S1 : AbGroup} (H : CellAttachHexagon X0 X1 Y0 Y1 S0 S1)
    (hX1 : IsTrivial X1) (hS1 : IsTrivial S1) (r : Nat)
    (ψ : AbHom (freeAbGroup r) X0) (hψ : IsGroupIso ψ)
    (σ : AbHom (freeAbGroup 1) S0) (hσ : IsGroupIso σ) :
    IsTrivial Y1 ∧ ∃ φ : AbHom (freeAbGroup (r + 1)) Y0, IsGroupIso φ := by
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := H.exact_K1Y.2 y (hX1 _)
    rw [← ha, hS1 a]; exact H.q1.map_zero
  let Q := toAMH H.q0
  let J := toAMH H.j0
  let Sg := freeAMH σ
  let Ψ := freeAMH ψ
  have hJQ : ∀ a, J (Q a) = 0 := H.exact_K0Y.1
  have hQinj : ∀ a b, Q a = Q b → a = b := by
    intro a b hab
    have h0 : Q (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨x, hx⟩ := H.exact_K0S.2 (a - b) h0
    have : (a - b) = 0 := by
      rw [← hx, hX1 x]; exact H.δ1.map_zero
    exact sub_eq_zero.mp this
  have hJsurj : Function.Surjective J.toIntLinearMap := by
    intro x
    obtain ⟨y, hy⟩ := H.exact_K0X.2 x (hS1 _)
    exact ⟨y, hy⟩
  obtain ⟨h, hh⟩ := Module.projective_lifting_property J.toIntLinearMap Ψ.toIntLinearMap hJsurj
  have hJh : ∀ t, J (h t) = Ψ t := fun t => LinearMap.congr_fun hh t
  let F : (Fin (r + 1) → ℤ) → Y0.Carrier := fun v => Q (Sg (fun _ => v 0)) + h (Fin.tail v)
  have hF0 : F 0 = 0 := by
    show Q (Sg 0) + h 0 = 0
    simp
  have hFadd : ∀ v w, F (v + w) = F v + F w := by
    intro v w
    have e1 : (fun _ : Fin 1 => (v + w) 0) = (fun _ => v 0) + (fun _ => w 0) := rfl
    have e2 : Fin.tail (v + w) = Fin.tail v + Fin.tail w := rfl
    simp only [F, e1, e2, map_add]
    abel
  refine ⟨⟨F, hF0, fun v w => hFadd v w⟩, ?_, ?_⟩
  · intro v w hvw
    have hvw' : F v = F w := hvw
    have ht : Fin.tail v = Fin.tail w := by
      have := congrArg J hvw'
      simp only [F, map_add, hJQ, hJh, zero_add] at this
      exact hψ.1 _ _ this
    have h0 : Q (Sg (fun _ => v 0)) = Q (Sg (fun _ => w 0)) := by
      simp only [F, ht] at hvw'
      exact add_right_cancel hvw'
    have h1 := hσ.1 _ _ (hQinj _ _ h0)
    have h2 : v 0 = w 0 := congrFun h1 0
    funext i
    refine Fin.cases h2 (fun j => congrFun ht j) i
  · intro y
    obtain ⟨t, ht⟩ : ∃ t : Fin r → ℤ, Ψ t = J y := hψ.2 (J y)
    have hk : J (y - h t) = 0 := by
      rw [map_sub, hJh]; exact sub_eq_zero.mpr ht.symm
    obtain ⟨a, ha⟩ := H.exact_K0Y.2 (y - h t) hk
    obtain ⟨c, hc⟩ : ∃ c : Fin 1 → ℤ, Sg c = a := hσ.2 a
    refine ⟨Fin.cons (c 0) t, ?_⟩
    show F (Fin.cons (c 0) t) = y
    have hc' : (fun _ : Fin 1 => c 0) = c := by
      funext i; rw [Subsingleton.elim i 0]
    simp only [F, Fin.cons_zero, Fin.tail_cons, hc']
    have : Q (Sg c) = y - h t := by
      rw [hc]; exact ha
    rw [this, sub_add_cancel]

theorem part1 (K : ComplexKTheory) (dims : List Nat) (X : K.Space)
    (hX : HasCellFiltration K dims X) : (∀ d ∈ dims, ∃ k : Nat, d = 2 * k) →
      IsTrivial (K.K1 X) ∧
      ∃ φ : AbHom (freeAbGroup (dims.length + 1)) (K.K0 X), IsGroupIso φ := by
  induction hX with
  | base => intro _; exact ⟨K.K1_pt, K.K0_pt⟩
  | @attach dims X Y d hf hatt ih =>
    intro hev
    obtain ⟨k, rfl⟩ := hev d List.mem_cons_self
    obtain ⟨hX1, ψ, hψ⟩ := ih (fun d' hd' => hev d' (List.mem_cons_of_mem _ hd'))
    obtain ⟨H⟩ := K.attach_hexagon hatt
    obtain ⟨φ0, hφ0⟩ := K.K0_pt
    obtain ⟨φ1, hφ1⟩ := K.bott0 k
    obtain ⟨φ2, hφ2⟩ := K.bott1 k
    have hS1 : IsTrivial (K.K1_sphere (2 * k)) := by
      intro y
      obtain ⟨x, rfl⟩ := hφ2.2 y
      rw [K.K1_pt x]; exact φ2.map_zero
    exact step H hX1 hS1 _ ψ hψ (homComp φ1 φ0) (iso_comp _ _ hφ1 hφ0)

def permEquiv (n : Nat) : Perm n ≃ Equiv.Perm (Fin n) where
  toFun p := ⟨p.toFun, p.invFun, p.left_inv, p.right_inv⟩
  invFun e := ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (n : Nat) : Fintype (Perm n) := Fintype.ofEquiv _ (permEquiv n).symm

theorem fact_eq (n : Nat) : fact n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [fact, Nat.factorial, ih]

theorem len_eq (n : Nat) (ws : List (Perm n)) (hnd : ws.Nodup) (hall : ∀ w : Perm n, w ∈ ws) :
    ws.length = fact n := by
  classical
  rw [← List.toFinset_card_of_nodup hnd]
  have : ws.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr (fun w => by simp [hall w])
  rw [this, Finset.card_univ, Fintype.card_congr (permEquiv n), Fintype.card_perm,
    Fintype.card_fin, fact_eq]

theorem perm_ext {n : Nat} (a b : Perm n) (h1 : a.toFun = b.toFun) (h2 : a.invFun = b.invFun) :
    a = b := by
  cases a; cases b; cases h1; cases h2; rfl

theorem fin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem swap_len (w : Perm 2) (hw : w ≠ permId 2) : bruhatCellRealDim w = 2 := by
  have inj : ∀ a b, w.toFun a = w.toFun b → a = b := fun a b h => by
    rw [← w.left_inv a, h, w.left_inv]
  have hfun : w.toFun = fun i => if i = 0 then 1 else 0 := by
    rcases fin2 (w.toFun 0) with h0 | h0 <;> rcases fin2 (w.toFun 1) with h1 | h1
    · exact absurd (inj 0 1 (h0.trans h1.symm)) (by decide)
    · exfalso; apply hw
      have hf : w.toFun = fun i => i := by
        funext i; rcases fin2 i with rfl | rfl <;> assumption
      apply perm_ext _ _ hf
      funext i
      have := w.left_inv i
      rw [hf] at this
      exact this
    · funext i; rcases fin2 i with rfl | rfl <;> simpa
    · exact absurd (inj 0 1 (h0.trans h1.symm)) (by decide)
  unfold bruhatCellRealDim bruhatLength invCountFrom
  rw [hfun]
  decide

theorem part2 (n : Nat) (hn : 1 ≤ n) :
    ∃ ws : List (Perm n),
        IsBruhatCellList n ws ∧
        ws.length = fact n ∧
        (∀ w ∈ ws, ∃ k : Nat, bruhatCellRealDim w = 2 * k) ∧
        (n = 2 → ws.map bruhatCellRealDim = [0, 2]) := by
  classical
  let L : List (Perm n) := (Finset.univ : Finset (Perm n)).toList.filter (fun w => w ≠ permId n)
  have hnd : (permId n :: L).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, (Finset.nodup_toList _).filter _⟩
    simp [L]
  have hall : ∀ w : Perm n, w ∈ permId n :: L := by
    intro w
    by_cases h : w = permId n
    · simp [h]
    · simp [L, h]
  have hlen := len_eq n _ hnd hall
  refine ⟨permId n :: L, ⟨rfl, hnd, hall⟩, hlen, fun w _ => ⟨_, rfl⟩, ?_⟩
  intro h2
  subst h2
  have hL : L.length = 1 := by
    have : (permId 2 :: L).length = 2 := hlen
    simpa using this
  match hm : L, hL with
  | [w], _ =>
    have hw : w ≠ permId 2 := by
      have : w ∈ L := by rw [hm]; exact List.mem_singleton_self w
      simp [L] at this
      exact this
    simp only [List.map_cons, List.map_nil, swap_len w hw]
    rfl

def zeroHom (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.add_zero _).symm

def idHom (A : AbGroup) : AbHom A A where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

theorem free0_triv : IsTrivial (freeAbGroup 0) := fun x => funext (fun i => Fin.elim0 i)

def hex : CellAttachHexagon (freeAbGroup 1) (freeAbGroup 0) (freeAbGroup 1) (freeAbGroup 1)
    (freeAbGroup 0) (freeAbGroup 1) where
  q0 := zeroHom _ _
  j0 := idHom _
  δ0 := zeroHom _ _
  q1 := idHom _
  j1 := zeroHom _ _
  δ1 := zeroHom _ _
  exact_K0Y := ⟨fun _ => rfl, fun b hb => ⟨(freeAbGroup 0).zero, hb.symm⟩⟩
  exact_K0X := ⟨fun _ => rfl, fun b _ => ⟨b, rfl⟩⟩
  exact_K1S := ⟨fun _ => rfl, fun b hb => ⟨(freeAbGroup 1).zero, hb.symm⟩⟩
  exact_K1Y := ⟨fun _ => free0_triv _, fun b _ => ⟨b, rfl⟩⟩
  exact_K1X := ⟨fun _ => rfl, fun b _ => ⟨(freeAbGroup 1).zero, (free0_triv b).symm⟩⟩
  exact_K0S := ⟨fun _ => rfl, fun b _ => ⟨(freeAbGroup 0).zero, (free0_triv b).symm⟩⟩

def model : ComplexKTheory where
  Space := Bool
  pt := false
  K0 _ := freeAbGroup 1
  K1 b := freeAbGroup b.toNat
  K0_sphere d := freeAbGroup ((d + 1) % 2)
  K1_sphere d := freeAbGroup (d % 2)
  K0_pt := ⟨idHom _, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  K1_pt := free0_triv
  bott0 k := by
    have e : (2 * k + 1) % 2 = 1 := by omega
    show ∃ φ : AbHom (freeAbGroup 1) (freeAbGroup ((2 * k + 1) % 2)), IsGroupIso φ
    rw [e]
    exact ⟨idHom _, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  bott1 k := by
    have e : (2 * k) % 2 = 0 := by omega
    show ∃ φ : AbHom (freeAbGroup 0) (freeAbGroup ((2 * k) % 2)), IsGroupIso φ
    rw [e]
    exact ⟨idHom _, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  AttachCell X Y d := X = false ∧ Y = true ∧ d = 1
  attach_hexagon := by
    rintro X Y d ⟨rfl, rfl, rfl⟩
    exact ⟨hex⟩

end OMA.P_mo_366463

open OMA.P_mo_366463 in
theorem OMA.solution : type_of% @OMA.S_mo_366463.main := by
  refine ⟨fun K dims X hev hX => part1 K dims X hX hev, part2, ?_, ?_⟩
  · intro K n X hn ⟨ws, ⟨hhd, hnd, hall⟩, hf⟩
    have hlen := len_eq n ws hnd hall
    have hpos : 1 ≤ fact n := by rw [fact_eq]; exact Nat.factorial_pos n
    obtain ⟨h1, hex'⟩ := part1 K _ X hf (fun d hd => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hd
      exact ⟨_, rfl⟩)
    have e : (ws.tail.map bruhatCellRealDim).length + 1 = fact n := by
      rw [List.length_map, List.length_tail]; omega
    rw [e] at hex'
    exact ⟨h1, hex'⟩
  · refine ⟨model, true, ?_, ?_⟩
    · exact HasCellFiltration.attach HasCellFiltration.base ⟨rfl, rfl, rfl⟩
    · intro h
      have : (1 : ℤ) = 0 := congrFun (h (fun _ : Fin 1 => (1 : ℤ))) (0 : Fin 1)
      exact one_ne_zero this
