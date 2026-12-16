import OMAStatements.S_mo_467251
import Mathlib.Tactic

open OMA.S_mo_467251

namespace OMA.P_mo_467251

def composeIso {C : CatData} {X Y Z : C.Obj}
    (f : CatIso C X Y) (g : CatIso C Y Z) : CatIso C X Z where
  hom := C.comp g.hom f.hom
  inv := C.comp f.inv g.inv
  inv_comp := by
    rw [C.comp_assoc, ← C.comp_assoc g.inv, g.inv_comp, C.id_comp, f.inv_comp]
  comp_inv := by
    rw [C.comp_assoc, ← C.comp_assoc f.hom, f.comp_inv, C.id_comp, g.comp_inv]

def mapIso {C D : CatData} (F : FunctorData C D) {X Y : C.Obj}
    (f : CatIso C X Y) : CatIso D (F.obj X) (F.obj Y) where
  hom := F.map f.hom
  inv := F.map f.inv
  inv_comp := by rw [← F.map_comp, f.inv_comp, F.map_id]
  comp_inv := by rw [← F.map_comp, f.comp_inv, F.map_id]

theorem compactification : Part1CompactificationExtension := by
  intro C B D A G
  have extend (E : D.Obj) (h : ExtendsToCompactification G.jAn E) :
      IsAlgebraizable G.anX E := by
    obtain ⟨Ebar, ⟨i⟩⟩ := h
    let F := G.gagaXbar.invFun.obj Ebar
    let c := G.commIso.app F
    let g := mapIso G.jAn (G.gagaXbar.counitIso.app Ebar)
    refine ⟨G.jAlg.obj F, ⟨composeIso ?_ (composeIso g i)⟩⟩
    exact ⟨c.inv, c.hom, c.comp_inv, c.inv_comp⟩
  exact ⟨extend, fun P h E hE => extend E (h E hE)⟩

theorem hartogs : Part2HartogsCodim2 := by
  constructor
  · intro r hr m
    constructor
    · intro h j
      let a : Fin r := ⟨0, by omega⟩
      let b : Fin r := ⟨1, by omega⟩
      by_cases hj : j = a
      · apply h b j
        rw [hj]
        intro hab
        have := congrArg Fin.val hab
        change (0 : Nat) = 1 at this
        omega
      · exact h a j hj
    · intro h i j _
      exact h j
  · refine ⟨fun _ => -1, ?_, ?_⟩
    · intro i j h
      exact (h (Subsingleton.elim j i)).elim
    · intro h
      have hn := h (0 : Fin 1)
      change (0 : Int) ≤ -1 at hn
      omega

def synthetic (a : Int) : List Int → List Int
  | [] => []
  | b :: bs => evalPoly (b :: bs) a :: synthetic a bs

theorem synthetic_length (a : Int) (L : List Int) :
    (synthetic a L).length = L.length := by
  induction L with
  | nil => rfl
  | cons b bs ih => simp [synthetic, ih]

theorem synthetic_lead (a : Int) (L : List Int) (h : HasNonzeroLead L) :
    HasNonzeroLead (synthetic a L) := by
  induction L with
  | nil => exact h
  | cons b bs ih =>
    cases bs with
    | nil => simpa [synthetic, HasNonzeroLead, evalPoly] using h
    | cons c cs =>
      change HasNonzeroLead (synthetic a (c :: cs))
      exact ih h

theorem synthetic_eval (a x : Int) (L : List Int) :
    x * evalPoly L x - a * evalPoly L a = (x - a) * evalPoly (synthetic a L) x := by
  induction L with
  | nil => simp [evalPoly, synthetic]
  | cons b bs ih =>
    simp only [evalPoly, synthetic]
    calc
      x * (b + x * evalPoly bs x) - a * (b + a * evalPoly bs a) =
          (x - a) * (b + a * evalPoly bs a) +
            x * (x * evalPoly bs x - a * evalPoly bs a) := by ring
      _ = _ := by rw [ih]; ring

theorem rootBound (d : Nat) (L : List Int) (hlen : L.length = d + 1)
    (hlead : HasNonzeroLead L) (S : List Int) (hdup : S.Nodup)
    (hroot : ∀ x ∈ S, evalPoly L x = 0) : S.length ≤ d := by
  induction d generalizing L S with
  | zero =>
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hlen
    cases S with
    | nil => simp
    | cons a es =>
      exact False.elim (hlead (by simpa [evalPoly] using hroot a (by simp)))
  | succ d ih =>
    cases L with
    | nil => simp at hlen
    | cons c cs =>
      cases S with
      | nil => simp
      | cons a es =>
        have hcs : cs.length = d + 1 := by simp at hlen; omega
        have hc : HasNonzeroLead cs := by
          cases cs with
          | nil => simp at hcs
          | cons b bs => exact hlead
        have hd := List.nodup_cons.mp hdup
        have ha := hroot a (by simp)
        have hq x (hx : x ∈ es) : evalPoly (synthetic a cs) x = 0 := by
          have hr := hroot x (List.mem_cons_of_mem a hx)
          simp only [evalPoly] at ha hr
          have hz := synthetic_eval a x cs
          have hp : (x - a) * evalPoly (synthetic a cs) x = 0 := by omega
          exact (mul_eq_zero.mp hp).resolve_left
            (sub_ne_zero.mpr (fun he => hd.1 (he ▸ hx)))
        exact Nat.succ_le_succ
          (ih _ (by rwa [synthetic_length]) (synthetic_lead a cs hc) es hd.2 hq)

theorem slope (n : Nat) : newtonSlope quadVal n = 2 * (n : Int) + 1 := by
  simp only [newtonSlope, quadVal, Nat.cast_add, Nat.cast_one]
  ring

end OMA.P_mo_467251

open OMA.P_mo_467251

theorem OMA.solution : type_of% @OMA.S_mo_467251.main := by
  refine ⟨compactification, hartogs, rootBound, ?_, slope, ?_, ?_⟩
  · intro R
    refine ⟨R, fun n hn => ?_⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Int.natCast_nonneg n)
  · intro m n h
    rw [slope, slope]
    omega
  · intro d
    have hi : Function.Injective (newtonSlope quadVal) := by
      intro m n h
      rw [slope, slope] at h
      omega
    refine ⟨(List.range (d + 1)).map (newtonSlope quadVal), by simp,
      (List.nodup_map_iff hi).2 List.nodup_range, ?_⟩
    intro s hs
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨n, rfl⟩
