import OMAStatements.S_mo_283395
import Mathlib.Logic.Equiv.Basic

open OMA.S_mo_283395

namespace OMA.P_mo_283395

variable {k G Z X Y : Type} [CommRing k] [Group G]
variable (D : RegularCoverData G Z X Y) (V : VecBundle k X)

def move {y : Y} (g : G) (z : {z : Z // D.p z = y}) : {z : Z // D.p z = y} :=
  ⟨D.act g z.1, ((D.p_orbit z.1 (D.act g z.1)).2 ⟨g, rfl⟩).symm.trans z.2⟩

theorem move_exists {y : Y} (z z' : {z : Z // D.p z = y}) :
    ∃ g, move D g z = z' := by
  obtain ⟨g, hg⟩ := (D.p_orbit z.1 z'.1).1 (z.2.trans z'.2.symm)
  exact ⟨g, Subtype.ext hg⟩

def readAt {y : Y} (z : {z : Z // D.p z = y})
    (w : (pushforward D.f V).fiber y) : (sumPullback D V).fiber z.1 :=
  fun h => w ⟨h.1 z.1, (D.hom_over h.1 h.2 z.1).trans z.2⟩

theorem readAt_bij {y : Y} (z : {z : Z // D.p z = y}) :
    Function.Bijective (readAt D V z) := by
  obtain ⟨z, rfl⟩ := z
  let e := Equiv.ofBijective _ (D.eval_bij z)
  let E := Equiv.piCongrLeft (fun x : {x : X // D.f x = D.p z} => V.fiber x.1) e
  have he : readAt D V ⟨z, rfl⟩ = E.symm := by
    funext w h
    exact (Equiv.piCongrLeft_symm_apply _ e w h).symm
  rw [he]
  exact E.symm.bijective

def encode (s : TotalSpace (pushforward D.f V)) (z : {z : Z // D.p z = s.1}) :
    TotalSpace (sumPullback D V) :=
  ⟨z.1, readAt D V z s.2⟩

theorem encode_act (s : TotalSpace (pushforward D.f V)) (z : {z : Z // D.p z = s.1})
    (g : G) : totalAct D V g (encode D V s z) = encode D V s (move D g z) := rfl

theorem encode_decode_data (e : TotalSpace (sumPullback D V)) :
    ∃! w : (pushforward D.f V).fiber (D.p e.1), readAt D V ⟨e.1, rfl⟩ w = e.2 := by
  have h := readAt_bij D V ⟨e.1, rfl⟩
  obtain ⟨w, hw⟩ := h.2 e.2
  exact ⟨w, hw, fun w' hw' => h.1 (hw'.trans hw.symm)⟩

theorem quotient_result :
    ∃ Φ : QuotientBundle D V → TotalSpace (pushforward D.f V),
      Function.Bijective Φ ∧
      (∀ q : QuotientBundle D V, (Φ q).1 = quotientProj D V q) ∧
      (∀ (z : Z) (v : (sumPullback D V).fiber z),
        ∃ w : (pushforward D.f V).fiber (D.p z),
          Φ ⟦⟨z, v⟩⟧ = ⟨D.p z, w⟩ ∧ pullbackComparison D V z w = v) ∧
      (∀ (z : Z) (w : (pushforward D.f V).fiber (D.p z)),
        Φ ⟦⟨z, pullbackComparison D V z w⟩⟧ = ⟨D.p z, w⟩) := by
  classical
  let decode := fun e => (⟨D.p e.1, (encode_decode_data D V e).exists.choose⟩ :
    TotalSpace (pushforward D.f V))
  have left (s) (z : {z : Z // D.p z = s.1}) : decode (encode D V s z) = s := by
    obtain ⟨y, w⟩ := s
    obtain ⟨z, hz⟩ := z
    change D.p z = y at hz
    subst y
    apply congrArg (Sigma.mk (D.p z))
    apply (readAt_bij D V ⟨z, rfl⟩).1
    exact (encode_decode_data D V (encode D V ⟨D.p z, w⟩ ⟨z, rfl⟩)).exists.choose_spec
  have right (e) : encode D V (decode e) ⟨e.1, rfl⟩ = e :=
    Sigma.ext rfl (heq_of_eq (encode_decode_data D V e).exists.choose_spec)
  let Φ : QuotientBundle D V → TotalSpace (pushforward D.f V) :=
    Quotient.lift decode (by
      rintro e _ ⟨g, rfl⟩
      calc
        decode e = decode (encode D V (decode e) (move D g ⟨e.1, rfl⟩)) :=
          (left _ _).symm
        _ = decode (totalAct D V g e) := by rw [← encode_act, right])
  have repr (e s) (h : decode e = s) : ∃ z, encode D V s z = e := by
    subst s
    exact ⟨⟨e.1, rfl⟩, right e⟩
  refine ⟨Φ, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' (fun e e' h => ?_)
    change decode e = decode e' at h
    obtain ⟨z, rfl⟩ := repr e (decode e') h
    obtain ⟨z', hz'⟩ := repr e' (decode e') rfl
    obtain ⟨g, hg⟩ := move_exists D z z'
    exact Quotient.sound ⟨g, (encode_act D V _ z g).trans (congrArg (encode D V _) hg) |>.trans hz'⟩
  · intro s
    obtain ⟨z, hz⟩ := D.p_surj s.1
    exact ⟨⟦encode D V s ⟨z, hz⟩⟧, left _ _⟩
  · intro q
    exact Quotient.inductionOn q (fun _ => rfl)
  · intro z v
    exact ⟨(decode ⟨z, v⟩).2, rfl, (encode_decode_data D V ⟨z, v⟩).exists.choose_spec⟩
  · intro z w
    exact left ⟨D.p z, w⟩ ⟨z, rfl⟩

theorem sections_result (y : Y) : Function.Bijective (pushforwardToInvSections D V y) := by
  obtain ⟨z, hz⟩ := D.p_surj y
  let z₀ : {z : Z // D.p z = y} := ⟨z, hz⟩
  have hbij := readAt_bij D V z₀
  constructor
  · intro a b h
    exact hbij.1 (congrArg (fun s : invSections D V y => s.1 z₀) h)
  · intro s
    obtain ⟨w, hw⟩ := hbij.2 (s.1 z₀)
    refine ⟨w, Subtype.ext (funext fun z' => ?_)⟩
    obtain ⟨g, rfl⟩ := move_exists D z₀ z'
    change readAt D V (move D g z₀) w = s.1 (move D g z₀)
    exact (congrArg (fiberAct D V g z₀.1) hw).trans (s.2 g z₀).symm

theorem realization (act : G → Z → Z)
    (one : ∀ z, act 1 z = z)
    (mul : ∀ (a b : G) (z : Z), act (a * b) z = act a (act b z))
    (free : ∀ g z, act g z = z → g = 1) (H : Subgroup G) :
    ∃ D : RegularCoverData G Z (Quotient (subgroupOrbitSetoid act one mul H))
        (Quotient (groupOrbitSetoid act one mul)),
      D.act = act ∧ (∀ z, D.p z = Quotient.mk (groupOrbitSetoid act one mul) z) ∧
      (∀ z, D.f (Quotient.mk (subgroupOrbitSetoid act one mul H) z) = D.p z) := by
  let S := subgroupOrbitSetoid act one mul H
  let T := groupOrbitSetoid act one mul
  let q := Quotient.mk S
  let p := Quotient.mk T
  let f : Quotient S → Quotient T := Quotient.lift p (by
    rintro a b ⟨h, hh⟩
    exact Quotient.sound ⟨h.1, hh⟩)
  let L := fun g z => q (act g z)
  have orbit (a b) : p a = p b ↔ ∃ g, act g a = b :=
    ⟨Quotient.exact, @Quotient.sound Z T a b⟩
  have inj (z) : Function.Injective (fun g => act g z) := by
    intro a b h
    change act a z = act b z at h
    have h₁ : b⁻¹ * a = 1 := free _ z (by rw [mul, h, ← mul, inv_mul_cancel, one])
    simpa [mul_assoc] using congrArg (fun g => b * g) h₁
  refine ⟨⟨act, one, mul, p, f, Quotient.exists_rep, orbit, Set.range L, ?_, ?_, ?_⟩,
    rfl, fun _ => rfl, fun _ => rfl⟩
  · rintro _ ⟨g, rfl⟩ z
    exact (orbit _ _).2 ⟨g, rfl⟩ |>.symm
  · rintro _ ⟨g, rfl⟩ b
    exact ⟨g * b, funext (fun z => congrArg q (mul g b z))⟩
  · intro z
    constructor
    · rintro ⟨_, ⟨a, rfl⟩⟩ ⟨_, ⟨b, rfl⟩⟩ h
      have hab : q (act a z) = q (act b z) := congrArg Subtype.val h
      obtain ⟨c, hc⟩ := Quotient.exact hab
      have hb : c.1 * a = b := inj z ((mul _ _ _).trans hc)
      apply Subtype.ext
      funext t
      exact Quotient.sound ⟨c, (mul _ _ _).symm.trans (congrArg (fun g => act g t) hb)⟩
    · rintro ⟨x, hx⟩
      obtain ⟨t, rfl⟩ := Quotient.exists_rep x
      obtain ⟨g, rfl⟩ := (orbit z t).1 hx.symm
      exact ⟨⟨L g, ⟨g, rfl⟩⟩, rfl⟩

end OMA.P_mo_283395

open OMA.P_mo_283395

theorem OMA.solution : type_of% @OMA.S_mo_283395.main := by
  refine ⟨fun k G Z X Y _ _ D V => quotient_result D V, ?_,
    fun k G Z X Y _ _ D V y => sections_result D V y,
    fun G Z _ act one mul free H => realization act one mul free H⟩
  intro k G Z X Y _ _ D V z
  exact ⟨readAt_bij D V ⟨z, rfl⟩, fun _ _ => rfl⟩
