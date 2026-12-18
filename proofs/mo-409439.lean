import OMAStatements.S_mo_409439
import Mathlib

open OMA.S_mo_409439
open scoped BigOperators

namespace OMA.P_mo_409439

theorem ends {k} (S : Sub1D k) (f : Fin k × Bool → Int) (hf : IsC0Uncollared S f)
    (a : Fin k) (w : List (Fin k))
    (hw : ∀ q ∈ adjPairs (a :: w), S.adj2 q.1 q.2 = true) :
    sumList ((a :: w).map (d0Uncollared f)) =
      f (listLast (a :: w) (List.cons_ne_nil _ _), true) - f (a, false) := by
  induction w generalizing a with
  | nil => simp [sumList, listLast, d0Uncollared]
  | cons b w ih =>
    have hab := hf a b (hw (a, b) (by simp [adjPairs]))
    rw [List.map_cons, sumList, ih b (fun q hq => hw q (by simp [adjPairs, hq])), listLast]
    simp only [d0Uncollared, hab]
    omega

theorem collars {α} (f : α → α → Int) (g : α → Int) (a b : α) (w : List α) (c : α) :
    sumList ((collaredTriples a (b :: w) c).map (fun t => f t.2.1 t.2.2 - f t.1 t.2.1)) =
      f (listLast (b :: w) (List.cons_ne_nil _ _)) c - f a b ∧
    sumList ((collaredTriples a (b :: w) c).map (fun t => g t.2.1)) =
      sumList ((b :: w).map g) := by
  induction w generalizing a b with
  | nil => simp [collaredTriples, adjTriples, sumList, listLast]
  | cons d w ih =>
    obtain ⟨h₁, h₂⟩ := ih b d
    simp only [collaredTriples, List.cons_append, adjTriples, List.map_cons, sumList, listLast] at ⊢
    change (f b d - f a b) + _ = _ ∧ g b + _ = g b + _
    rw [show adjTriples (b :: d :: (w ++ [c])) = collaredTriples b (d :: w) c from rfl, h₁, h₂]
    exact ⟨by omega, rfl⟩

theorem sumList_eq (l : List Int) : sumList l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumList, ih]

theorem sumFin {m} (f : Fin m → Int) :
    sumList ((List.finRange m).map f) = ∑ i, f i := by
  rw [sumList_eq, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem strip {m} (hm : 0 < m) (L R : Fin m → Int)
    (h : ∀ (i : Nat) (hi : i + 1 < m), R ⟨i, by omega⟩ = L ⟨i + 1, hi⟩) :
    (∑ i : Fin m, (R i - L i)) = R ⟨m - 1, by omega⟩ - L ⟨0, hm⟩ := by
  cases m with
  | zero => omega
  | succ n =>
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc R, Fin.sum_univ_succ L]
    have hh : (∑ i : Fin n, R i.castSucc) = ∑ i : Fin n, L i.succ :=
      Finset.sum_congr rfl fun i _ => h i.val (by have := i.isLt; omega)
    have hlast : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
      apply Fin.ext
      simp [Fin.last]
    have hfirst : (⟨0, hm⟩ : Fin (n + 1)) = 0 := rfl
    rw [hh, hlast, hfirst]
    omega

def tmV : Fin 2 → Fin 2 → Fin 2 → Int :=
  fun a b c => if (a, b, c) = (0, 1, 0) then 1 else if (a, b, c) = (1, 0, 0) then -1 else 0

def bipF (t : Fin 9) (c : Corner) : Int :=
  if (t.val / 3 = 0) ↔ (c = Corner.SW ∨ c = Corner.NW) then 0 else 1

def bipG (t : Fin 9) (s : Side) : Int :=
  match s with
  | .S => if t.val % 3 = 0 then 0 else 1
  | .N => if t.val % 3 = 0 then 1 else 0
  | _ => 0

theorem oneD (k : Nat) (S : Sub1D k) :
    (∀ f, IsC0Uncollared S f →
      IsC0Uncollared S (gamma0Uncollared S f) ∧
      d0Uncollared (gamma0Uncollared S f) = gamma1Uncollared S (d0Uncollared f)) ∧
    (∀ f a b c, S.adj3 a b c = true →
      d0Collared (gamma0Collared S f) a b c = gamma1Collared S (d0Collared f) a b c) ∧
    (∀ f, IsC0Uncollared S f →
      (∀ a b c, S.adj3 a b c = true → d0Collared (forget0 f) a b c = forget1 (d0Uncollared f) a b c) ∧
      (∀ a b, S.adj2 a b = true → gamma0Collared S (forget0 f) a b = forget0 (gamma0Uncollared S f) a b)) ∧
    (∀ g a b c, S.adj3 a b c = true → gamma1Collared S (forget1 g) a b c = forget1 (gamma1Uncollared S g) a b c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    refine ⟨fun a b h => hf _ _ (S.img_adj2_bdry a b h), ?_⟩
    funext a
    suffices ∀ (w : List (Fin k)) (hw : w ≠ []),
        (∀ q ∈ adjPairs w, S.adj2 q.1 q.2 = true) →
        f (listLast w hw, true) - f (listHead w hw, false) =
          sumList (w.map (d0Uncollared f)) from
      this _ (S.img_ne_nil a) (S.img_adj2_int a)
    intro w hw hj
    cases w with
    | nil => contradiction
    | cons b w => exact (ends S f hf b w hj).symm
  · intro f a b c _
    unfold d0Collared gamma0Collared gamma1Collared
    suffices ∀ (w : List (Fin k)) (hw : w ≠ []),
        f (listLast w hw) (listHead (S.img c) (S.img_ne_nil c)) -
        f (listLast (S.img a) (S.img_ne_nil a)) (listHead w hw) =
        sumList ((collaredTriples (listLast (S.img a) (S.img_ne_nil a)) w
          (listHead (S.img c) (S.img_ne_nil c))).map (fun t => f t.2.1 t.2.2 - f t.1 t.2.1)) from
      this _ (S.img_ne_nil b)
    intro w hw
    cases w with
    | nil => contradiction
    | cons d w => exact (collars f (fun _ => 0) _ d w _).1.symm
  · intro f hf
    refine ⟨?_, fun _ _ _ => rfl⟩
    intro a b c h
    simpa only [d0Collared, forget0, forget1, d0Uncollared, hf a b (S.adj3_left a b c h)]
  · intro g a b c _
    unfold gamma1Collared forget1 gamma1Uncollared
    have hh := S.img_ne_nil b
    generalize S.img b = w at *
    cases w with
    | nil => contradiction
    | cons d w => exact (collars (fun _ _ => 0) g _ d w _).2

theorem twoD (p m : Nat) (T : Sub2D p m) :
    (∀ f, IsC0_2D T f → IsC1_2D T (d0_2D f)) ∧
    (∀ (f : Fin p → Corner → Int), d1_2D (d0_2D f) = fun _ => 0) ∧
    (∀ f, IsC0_2D T f → IsC0_2D T (gamma0_2D T f) ∧
      d0_2D (gamma0_2D T f) = gamma1_2D T (d0_2D f)) ∧
    (∀ g, IsC1_2D T g → IsC1_2D T (gamma1_2D T g) ∧
      d1_2D (gamma1_2D T g) = gamma2_2D T (d1_2D g)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f hf
    exact ⟨fun a b h => by simp [d0_2D, (hf.1 a b h).1, (hf.1 a b h).2],
      fun a b h => by simp [d0_2D, (hf.2 a b h).1, (hf.2 a b h).2]⟩
  · intro f
    funext t
    simp only [d1_2D, d0_2D]
    omega
  · intro f hf
    constructor
    · exact ⟨fun a b h => ⟨(hf.1 _ _ (T.grid_adjH_bdry a b h _)).1,
          (hf.1 _ _ (T.grid_adjH_bdry a b h _)).2⟩,
        fun a b h => ⟨(hf.2 _ _ (T.grid_adjV_bdry a b h _)).1,
          (hf.2 _ _ (T.grid_adjV_bdry a b h _)).2⟩⟩
    · funext t s
      cases s <;> simp only [d0_2D, gamma0_2D, gamma1_2D, sumFin] <;> symm <;> apply strip T.hm
      · exact fun i hi => (hf.1 _ _ (T.grid_adjH_int t i hi _)).1
      · exact fun i hi => (hf.1 _ _ (T.grid_adjH_int t i hi _)).2
      · exact fun j hj => (hf.2 _ _ (T.grid_adjV_int t _ j hj)).1
      · exact fun j hj => (hf.2 _ _ (T.grid_adjV_int t _ j hj)).2
  · intro g hg
    constructor
    · constructor <;> intro a b h <;> simp only [gamma1_2D, sumFin] <;> apply Finset.sum_congr rfl
      · exact fun j _ => hg.1 _ _ (T.grid_adjH_bdry a b h j)
      · exact fun i _ => hg.2 _ _ (T.grid_adjV_bdry a b h i)
    · funext t
      have hv (i : Fin m) := strip T.hm (fun j => g (T.grid t i j) .S)
        (fun j => g (T.grid t i j) .N) (fun j hj => hg.2 _ _ (T.grid_adjV_int t i j hj))
      have hh (j : Fin m) := strip T.hm (fun i => g (T.grid t i j) .W)
        (fun i => g (T.grid t i j) .E) (fun i hi => hg.1 _ _ (T.grid_adjH_int t i hi j))
      let V (i j : Fin m) := g (T.grid t i j) .N - g (T.grid t i j) .S
      let H (i j : Fin m) := g (T.grid t i j) .E - g (T.grid t i j) .W
      calc
        _ = (∑ j : Fin m, ∑ i : Fin m, H i j) - ∑ i : Fin m, ∑ j : Fin m, V i j := by
          simp only [H, V, hh, hv]
          simp only [Finset.sum_sub_distrib, d1_2D, gamma1_2D, sumFin]
          omega
        _ = ∑ i : Fin m, ∑ j : Fin m, (H i j - V i j) := by
          rw [Finset.sum_comm (f := fun (j i : Fin m) => H i j)]
          simp only [Finset.sum_sub_distrib]
        _ = _ := by
          simp only [gamma2_2D, sumFin, d1_2D]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          dsimp [H, V]
          omega

end OMA.P_mo_409439

open OMA.P_mo_409439

theorem OMA.solution : type_of% @OMA.S_mo_409439.main := by
  refine ⟨oneD, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, twoD, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f hf
    funext a
    simpa [d0Uncollared] using sub_eq_zero.mpr (hf a a rfl)
  · funext a
    fin_cases a <;> decide
  · funext a
    fin_cases a <;> decide
  · refine ⟨fun _ _ _ => 1, tmV, by decide, ?_⟩
    intro c₁ c₂ f h
    have h₁ := h 0 0 1 rfl
    have h₂ := h 0 1 0 rfl
    have h₃ := h 1 0 0 rfl
    have h₄ := h 1 0 1 rfl
    change c₁ * 1 + c₂ * 0 = f 0 1 - f 0 0 at h₁
    change c₁ * 1 + c₂ * 1 = f 1 0 - f 0 1 at h₂
    change c₁ * 1 + c₂ * (-1) = f 0 0 - f 1 0 at h₃
    change c₁ * 1 + c₂ * 0 = f 0 1 - f 1 0 at h₄
    omega
  · intro f hf
    have h₀ := hf 0 0 rfl
    have h₁ := hf 0 1 rfl
    have h₂ := hf 1 0 rfl
    funext a
    fin_cases a <;> change _ - _ = (0 : Int)
    · exact sub_eq_zero.mpr h₀
    · exact sub_eq_zero.mpr (h₂.trans (h₀.symm.trans h₁))
  · refine ⟨fun g i => if i.val = 0 then g 1 else g 0 - g 1, ?_, ?_⟩ <;>
      intro g <;> funext i <;> fin_cases i <;>
      simp [gamma1Uncollared, fibonacciSub, sumList]
  · intro f hf
    funext t s
    have h := hf.1 t t (by simp [tm2D])
    have v := hf.2 t t (by simp [tm2D])
    cases s <;> simp [d0_2D, h.1, h.2, v.1, v.2]
  · intro g hg
    funext t
    rw [d1_2D, hg.1 t t (by simp [tm2D]), hg.2 t t (by simp [tm2D])]
    omega
  · funext t
    fin_cases t <;> decide
  · exact ⟨bipF, ⟨by decide, by decide⟩, 0, .S, by decide⟩
  · exact ⟨bipG, ⟨by decide, by decide⟩, 0, by decide⟩
  · funext t
    fin_cases t <;> decide
  · intro c hc g hg h
    have eqs (t : Fin 9) := congrFun h t
    have h₀ := eqs 0
    have h₁ := eqs 1
    have h₃ := eqs 3
    have h₄ := eqs 4
    simp only [d1_2D] at h₀ h₁ h₃ h₄
    have := hg.1 0 3 rfl
    have := hg.1 3 0 rfl
    have := hg.1 1 4 rfl
    have := hg.1 4 1 rfl
    have := hg.2 0 1 rfl
    have := hg.2 1 0 rfl
    have := hg.2 3 4 rfl
    have := hg.2 4 3 rfl
    omega
