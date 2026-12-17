import OMAStatements.S_mo_470686
import Mathlib.Tactic

open OMA.S_mo_470686

namespace OMA.P_mo_470686

theorem eqSub (A : AbGrp) (a b : A.Carrier) (h : A.add a (A.neg b) = A.zero) : a = b := by
  have h2 : A.add (A.add a (A.neg b)) b = A.add A.zero b := by rw [h]
  rw [A.zero_add, A.add_assoc, A.add_comm (A.neg b) b, A.add_neg, A.add_comm, A.zero_add] at h2
  exact h2

theorem injKer {A B : AbGrp} (f : AbHom A B) (h : ∀ a, f.toFun a = B.zero → a = A.zero) :
    IsAbInj f := by
  intro a b hab
  apply eqSub A
  apply h
  rw [f.map_add, f.map_neg, hab, B.add_neg]

theorem isoComp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) (hg : IsAbIso g)
    (hf : IsAbIso f) : IsAbIso (abComp g f) := by
  refine ⟨fun a b h => hf.1 _ _ (hg.1 _ _ h), fun c => ?_⟩
  obtain ⟨b, rfl⟩ := hg.2 c
  obtain ⟨a, rfl⟩ := hf.2 b
  exact ⟨a, rfl⟩

theorem surjComp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) (hg : IsAbSurj g)
    (hf : IsAbSurj f) : IsAbSurj (abComp g f) := by
  intro c
  obtain ⟨b, rfl⟩ := hg c
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨a, rfl⟩

theorem isoId (A : AbGrp) : IsAbIso (abId A) := ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

theorem isoSelf (A : AbGrp) : AbIso A A := ⟨abId A, isoId A⟩

theorem col0Iso (SS : FirstQuadSS) (q : Nat) : ∀ r : Nat,
    (∀ r', r' < r → IsAbIso (SS.pageStep r' q)) → IsAbIso (col0Iter SS q r)
  | 0, _ => isoId _
  | r + 1, h => isoComp _ _ (h r (by omega)) (col0Iso SS q r (fun r' hr' => h r' (by omega)))

theorem psIso (SS : FirstQuadSS) (N : Nat) (hS : HasZeroStrip SS N) (r q : Nat)
    (h : r + 2 ≤ N) : IsAbIso (SS.pageStep r q) := by
  by_cases hq : q < r + 1
  · exact SS.pageStep_iso_high r q hq
  · obtain ⟨m, rfl⟩ : ∃ m, q = r + 1 + m := ⟨q - (r + 1), by omega⟩
    refine ⟨?_, SS.pageStep_surj r _⟩
    apply injKer
    intro a ha
    obtain ⟨b, hb⟩ := (SS.pageStep_exact r m a).1 ha
    have hz : IsAbZero (SS.E r (r + 2 + 0) m) :=
      SS.zero_persists r _ m (hS _ _ (by omega) (by omega))
    rw [← hb, hz b, (SS.d r 0 m).map_zero]

theorem edgeIso (SS : FirstQuadSS) (N : Nat) (hS : HasZeroStrip SS N) (d : Nat)
    (hd : d ≤ N) : IsAbIso (SS.edgeToA d) :=
  SS.edgeToA_iso_of_strip_zero d
    (fun p hp1 hp2 => SS.zero_persists_inf p _ (hS p _ hp1 (by omega)))

theorem edgeHomIso (SS : FirstQuadSS) (N : Nat) (hS : HasZeroStrip SS N) (d : Nat)
    (hd : d + 1 ≤ N) : IsAbIso (edgeHom SS d) :=
  isoComp _ _ (edgeIso SS N hS d (by omega))
    (isoComp _ _ (SS.stabilize_col0_iso d)
      (col0Iso SS d d (fun r hr => psIso SS N hS r d (by omega))))

theorem exactPost {A B C D : AbGrp} (f : AbHom A B) (g : AbHom B C) (F : AbHom C D)
    (hF : IsAbInj F) (h : IsExactAt f g) : IsExactAt f (abComp F g) := by
  intro b
  refine Iff.trans ?_ (h b)
  constructor
  · intro hb; apply hF; exact hb.trans F.map_zero.symm
  · intro hb; show F.toFun (g.toFun b) = D.zero; rw [hb]; exact F.map_zero

theorem tg (SS : FirstQuadSS) (m : Nat) (hS : HasZeroStrip SS (m + 1)) :
    ∃ (φ : AbHom (SS.E 0 0 (m + 1)) (SS.E m 0 (m + 1)))
      (π : AbHom (SS.E m 0 (m + 1)) (SS.A (m + 1))),
      IsAbIso φ ∧ IsAbSurj π ∧ IsExactAt (SS.d m 0 0) π ∧
      (∀ x, (edgeHom SS (m + 1)).toFun x = π.toFun (φ.toFun x)) := by
  have hF : IsAbIso (abComp (SS.edgeToA (m + 1)) (SS.stabilize_col0 (m + 1))) :=
    isoComp _ _ (edgeIso SS (m + 1) hS (m + 1) le_rfl) (SS.stabilize_col0_iso _)
  refine ⟨col0Iter SS (m + 1) m,
    abComp (abComp (SS.edgeToA (m + 1)) (SS.stabilize_col0 (m + 1))) (SS.pageStep m (m + 1)),
    col0Iso SS _ m (fun r hr => psIso SS _ hS r _ (by omega)),
    surjComp _ _ hF.2 (SS.pageStep_surj m _),
    exactPost _ _ _ hF.1 (SS.pageStep_exact m 0), fun x => rfl⟩

theorem fiveNZ (SS : FirstQuadSS) (hS : HasZeroStrip SS 8) (h1 : AbIso (SS.E 7 9 0) Z2Grp)
    (h2 : AbIso (SS.E 0 0 8) (abSum Z2Grp Z2Grp)) : ¬ IsAbZero (SS.A 8) := by
  intro hA
  obtain ⟨φ, π, hφ, -, hex, -⟩ := tg SS 7 hS
  obtain ⟨f, hfi, hfs⟩ := h1
  obtain ⟨g, hgi, hgs⟩ := h2
  obtain ⟨a0, ha0⟩ := hfs false
  obtain ⟨a1, ha1⟩ := hfs true
  have hall : ∀ a : (SS.E 7 9 0).Carrier, a = a0 ∨ a = a1 := by
    intro a
    have hb : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
    rcases hb (f.toFun a) with h | h
    · left; exact hfi _ _ (h.trans ha0.symm)
    · right; exact hfi _ _ (h.trans ha1.symm)
  have himg : ∀ y : (SS.E 7 0 8).Carrier,
      y = (SS.d 7 0 0).toFun a0 ∨ y = (SS.d 7 0 0).toFun a1 := by
    intro y
    obtain ⟨a, ha⟩ := (hex y).1 (hA _)
    rcases hall a with rfl | rfl
    · left; exact ha.symm
    · right; exact ha.symm
  obtain ⟨x1, hx1⟩ := hgs (false, false)
  obtain ⟨x2, hx2⟩ := hgs (false, true)
  obtain ⟨x3, hx3⟩ := hgs (true, false)
  have hx1' : (g.toFun x1 : Bool × Bool) = (false, false) := hx1
  have hx2' : (g.toFun x2 : Bool × Bool) = (false, true) := hx2
  have hx3' : (g.toFun x3 : Bool × Bool) = (true, false) := hx3
  have key : ∀ u v : (SS.E 0 0 8).Carrier, φ.toFun u = φ.toFun v →
      (g.toFun u : Bool × Bool) = g.toFun v := fun u v h => by rw [hφ.1 u v h]
  have c12 : φ.toFun x1 ≠ φ.toFun x2 := fun h => by
    have := key x1 x2 h; rw [hx1', hx2'] at this
    have h' : ((false, false) : Bool × Bool) = (false, true) := this
    exact absurd h' (by decide)
  have c13 : φ.toFun x1 ≠ φ.toFun x3 := fun h => by
    have := key x1 x3 h; rw [hx1', hx3'] at this
    have h' : ((false, false) : Bool × Bool) = (true, false) := this
    exact absurd h' (by decide)
  have c23 : φ.toFun x2 ≠ φ.toFun x3 := fun h => by
    have := key x2 x3 h; rw [hx2', hx3'] at this
    have h' : ((false, true) : Bool × Bool) = (true, false) := this
    exact absurd h' (by decide)
  rcases himg (φ.toFun x1) with e1 | e1 <;> rcases himg (φ.toFun x2) with e2 | e2 <;>
    rcases himg (φ.toFun x3) with e3 | e3 <;>
    first
    | exact c12 (e1.trans e2.symm)
    | exact c13 (e1.trans e3.symm)
    | exact c23 (e2.trans e3.symm)

/-! Concrete witnesses -/

inductive L
  | z
  | a
  | v
  | b

def sel : L → AbGrp
  | .z => ZeroGrp
  | .a => ZModGrp 240 (by decide)
  | .v => abSum Z2Grp Z2Grp
  | .b => Z2Grp

theorem negZ (B : AbGrp) : B.neg B.zero = B.zero := by
  have h1 := B.zero_add (B.neg B.zero)
  have h2 := B.add_neg B.zero
  rw [h1] at h2; exact h2

def zh (A B : AbGrp) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.zero_add B.zero).symm
  map_neg _ := (negZ B).symm

def incl : AbHom (sel .b) (sel .v) where
  toFun x := (x, false)
  map_zero := rfl
  map_add a b := by cases a <;> cases b <;> rfl
  map_neg a := by cases a <;> rfl

def proj : AbHom (sel .v) (sel .b) where
  toFun p := p.2
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

def H : (x y : L) → AbHom (sel x) (sel y)
  | .a, .a => abId _
  | .v, .v => abId _
  | .b, .b => abId _
  | .b, .v => incl
  | .v, .b => proj
  | _, _ => zh _ _

def goodE : L → L → L → Bool
  | _, .z, _ => true
  | .z, .a, .a => true
  | .z, .v, .v => true
  | .z, .b, .b => true
  | .a, .a, .z => true
  | .v, .v, .z => true
  | .b, .b, .z => true
  | .b, .v, .b => true
  | _, _, _ => false

def goodS : L → L → Bool
  | .a, .a => true
  | .v, .v => true
  | .b, .b => true
  | .v, .b => true
  | _, .z => true
  | _, _ => false

def goodI : L → L → Bool
  | .z, .z => true
  | .a, .a => true
  | .v, .v => true
  | .b, .b => true
  | _, _ => false

def goodZ : L → L → Bool
  | _, .z => true
  | .z, _ => false
  | _, _ => true

theorem zz : IsAbZero (sel .z) := fun _ => rfl

theorem nzA : ¬ IsAbZero (sel .a) := fun h => by
  have h1 := h (⟨1, by decide⟩ : Fin 240)
  have h2 : (1 : Nat) = 0 := congrArg Fin.val h1
  exact absurd h2 (by decide)

theorem nzV : ¬ IsAbZero (sel .v) := fun h => by
  have h1 := h ((true, false) : Bool × Bool)
  have h2 : true = false := congrArg Prod.fst h1
  exact absurd h2 (by decide)

theorem nzB : ¬ IsAbZero (sel .b) := fun h => by
  have h2 : true = false := h true
  exact absurd h2 (by decide)

theorem exZ {A C : AbGrp} (f : AbHom A (sel .z)) (g : AbHom (sel .z) C) : IsExactAt f g := by
  intro b
  constructor
  · intro _; exact ⟨A.zero, rfl⟩
  · intro _
    have hb : b = (sel .z).zero := rfl
    rw [hb, g.map_zero]

theorem exZ2 {B C : AbGrp} (f : AbHom (sel .z) B) (g : AbHom B C)
    (hg : ∀ b, g.toFun b = C.zero → b = B.zero) : IsExactAt f g := by
  intro b
  constructor
  · intro h; exact ⟨(sel .z).zero, by rw [hg b h]; exact f.map_zero⟩
  · rintro ⟨a, rfl⟩
    have ha : a = (sel .z).zero := rfl
    rw [ha, f.map_zero, g.map_zero]

theorem exZ3 {A B : AbGrp} (f : AbHom A B) (g : AbHom B (sel .z)) (hf : IsAbSurj f) :
    IsExactAt f g := fun b => ⟨fun _ => hf b, fun _ => rfl⟩

theorem exIP : IsExactAt (H .b .v) (H .v .b) := by
  intro p
  obtain ⟨p1, p2⟩ := p
  cases p2
  · exact ⟨fun _ => ⟨p1, rfl⟩, fun _ => rfl⟩
  · constructor
    · intro h
      have h' : true = false := h
      exact absurd h' (by decide)
    · rintro ⟨a, ha⟩
      have h' : false = true := congrArg Prod.snd ha
      exact absurd h' (by decide)

theorem exactH (x y w : L) (h : goodE x y w = true) : IsExactAt (H x y) (H y w) := by
  cases x <;> cases y <;> cases w <;>
    first
    | exact absurd h (by decide)
    | exact exZ _ _
    | exact exIP
    | exact exZ2 _ _ (fun b h => h)
    | exact exZ3 _ _ (fun b => ⟨b, rfl⟩)

theorem surjH (x y : L) (h : goodS x y = true) : IsAbSurj (H x y) := by
  cases x <;> cases y <;>
    first
    | exact absurd h (by decide)
    | exact fun b => ⟨b, rfl⟩
    | exact fun b => ⟨(sel _).zero, rfl⟩
    | exact fun b => ⟨((false, b) : Bool × Bool), rfl⟩

theorem isoH (x y : L) (h : goodI x y = true) : IsAbIso (H x y) := by
  cases x <;> cases y <;>
    first
    | exact absurd h (by decide)
    | exact ⟨fun _ _ _ => rfl, fun b => ⟨b, rfl⟩⟩
    | exact ⟨fun _ _ h => h, fun b => ⟨b, rfl⟩⟩

theorem zeroH (x y : L) (h : goodZ x y = true) : IsAbZero (sel x) → IsAbZero (sel y) := by
  cases x <;> cases y <;> intro hz <;>
    first
    | exact absurd h (by decide)
    | exact zz
    | exact absurd hz nzA
    | exact absurd hz nzV
    | exact absurd hz nzB

def c1 (r p q : Nat) : L :=
  if p = 0 ∧ q = 7 ∧ r ≤ 6 then .a else if p = 8 ∧ q = 0 then .a else .z

def SS1 : FirstQuadSS where
  E r p q := sel (c1 r p q)
  d r p q := H _ _
  pageStep r q := H _ _
  pageStep_surj r q := surjH _ _ (by unfold c1; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  pageStep_exact r m := exactH _ _ _ (by unfold c1; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  pageStep_iso_high r q hq := isoH _ _ (by unfold c1; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  zero_persists r p q := zeroH _ _ (by unfold c1; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  EInf _ _ := sel .z
  stabilize_col0 q := H _ _
  stabilize_col0_iso q := isoH _ _ (by unfold c1; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  zero_persists_inf _ _ _ := zz
  A _ := sel .z
  edgeToA d := abId _
  edgeToA_iso_of_strip_zero d _ := isoId _

def c2 (r p q : Nat) : L :=
  if p = 0 ∧ q = 7 then .a else if p = 0 ∧ q = 8 then (if r ≤ 7 then .v else .b)
  else if p = 9 ∧ q = 0 then .b else .z

def ci (p q : Nat) : L :=
  if p = 0 ∧ q = 7 then .a else if p = 0 ∧ q = 8 then .b else .z

def SS2 : FirstQuadSS where
  E r p q := sel (c2 r p q)
  d r p q := H _ _
  pageStep r q := H _ _
  pageStep_surj r q := surjH _ _ (by unfold c2; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  pageStep_exact r m := exactH _ _ _ (by unfold c2; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  pageStep_iso_high r q hq := isoH _ _ (by unfold c2; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  zero_persists r p q := zeroH _ _ (by unfold c2; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  EInf p q := sel (ci p q)
  stabilize_col0 q := H _ _
  stabilize_col0_iso q := isoH _ _
    (by unfold c2 ci; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  zero_persists_inf p q := zeroH _ _
    (by unfold c2 ci; split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all; omega) | (trace_state; exfalso; simp_all))
  A d := sel (ci 0 d)
  edgeToA d := abId _
  edgeToA_iso_of_strip_zero d _ := isoId _

theorem strip1 : HasZeroStrip SS1 7 := by
  intro p q h1 h2
  show IsAbZero (sel (c1 0 p q))
  have : c1 0 p q = .z := by unfold c1; split_ifs <;> first | rfl | (exfalso; omega)
  rw [this]; exact zz

theorem strip2 : HasZeroStrip SS2 8 := by
  intro p q h1 h2
  show IsAbZero (sel (c2 0 p q))
  have : c2 0 p q = .z := by unfold c2; split_ifs <;> first | rfl | (exfalso; omega)
  rw [this]; exact zz

end OMA.P_mo_470686

open OMA.P_mo_470686 in
theorem OMA.solution : type_of% @OMA.S_mo_470686.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun SS N hS => ⟨fun d hd => edgeHomIso SS N hS d hd,
    fun m hm => by subst hm; exact tg SS m hS⟩,
    ⟨fun SS hS => ⟨fun d hd => edgeHomIso SS 8 hS d (by omega), fiveNZ SS hS⟩,
      fun SS hS d hd => edgeHomIso SS 7 hS d (by omega)⟩,
    ⟨⟨SS1, strip1, isoSelf _, zz⟩,
      ⟨SS2, strip2, isoSelf _, isoSelf _, isoSelf _, isoSelf _, isoSelf _⟩⟩⟩
  · intro k hk
    unfold whiteheadPiBO
    rw [if_pos (by omega)]
    intro a; rfl
  · intro h
    have h1 : (1 : Int) = 0 := h (1 : Int)
    omega
  · intro k hk
    unfold whiteheadPiBO
    rw [if_pos (by omega)]
    intro a; rfl
  · intro h
    have h1 : true = false := h true
    exact absurd h1 (by decide)
