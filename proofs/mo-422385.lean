import OMAStatements.S_mo_422385
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Init

open OMA.S_mo_422385

namespace OMA.P_mo_422385

theorem atStage (W : CompletionTower) {s t : InvLim W} (h : s = t) (n : Nat) :
    s.val n = t.val n :=
  congrArg (fun u : InvLim W => u.val n) h

theorem limitExt (W : CompletionTower) {s t : InvLim W}
    (h : ∀ n, s.val n = t.val n) : s = t :=
  Subtype.ext (funext h)

theorem separated (W : CompletionTower) :
    (∀ x y : W.X, toInvLim W x = toInvLim W y → x = y) ↔
    (∀ x y : W.X, (∀ n : Nat, W.κ n x = W.κ n y) → x = y) := by
  constructor
  · exact fun h x y hxy => h x y (limitExt W hxy)
  · exact fun h x y hxy => h x y (atStage W hxy)

theorem stabilize (W : CompletionTower) (N : Nat)
    (hinj : ∀ x y : W.X, W.κ N x = W.κ N y → x = y)
    (hsurj : ∀ t : W.T N, ∃ x : W.X, W.κ N x = t)
    (hproj : ∀ n : Nat, N ≤ n → ∀ t1 t2 : W.T (n + 1),
        W.proj n t1 = W.proj n t2 → t1 = t2) :
    (∀ x y : W.X, toInvLim W x = toInvLim W y → x = y) ∧
      (∀ s : InvLim W, ∃ x : W.X, toInvLim W x = s) := by
  refine ⟨fun x y h => hinj x y (atStage W h N), ?_⟩
  intro s
  obtain ⟨x, hx⟩ := hsurj (s.val N)
  have down (k m : Nat) (hkm : k ≤ m) : W.κ m x = s.val m → W.κ k x = s.val k := by
    refine Nat.le_induction (fun h => h) (fun j _ ih hj => ih ?_) m hkm
    rw [← W.compat j x, ← s.property j, hj]
  have up (n : Nat) (hn : N ≤ n) : W.κ n x = s.val n := by
    refine Nat.le_induction hx (fun j hj ih => hproj j hj _ _ ?_) n hn
    rw [W.compat, s.property, ih]
  refine ⟨x, limitExt W (fun n => ?_)⟩
  change W.κ n x = s.val n
  exact (Nat.le_total n N).elim (fun h => down n N h hx) (up n)

theorem vanish (A : ShiftedLieAlg) (x : A.L) (n : Nat) (hn : 2 ≤ n) :
    iterBr A x n = A.zero := by
  refine Nat.le_induction ?_ (fun j _ ih => ?_) n hn
  · exact A.no_3_torsion _ (A.jacobi x x x)
  · rw [iterBr, ih, A.br_zero_right]

end OMA.P_mo_422385

open OMA.P_mo_422385

theorem OMA.solution : type_of% @OMA.S_mo_422385.main := by
  refine ⟨⟨separated, ?_, stabilize⟩, ⟨?_, ?_⟩, ⟨vanish, ?_⟩, ⟨?_, ?_⟩⟩
  · intro W
    constructor
    · rintro ⟨hi, hs⟩
      refine ⟨(separated W).mp hi, fun s => ?_⟩
      obtain ⟨x, hx⟩ := hs s
      exact ⟨x, atStage W hx⟩
    · rintro ⟨hi, hs⟩
      refine ⟨(separated W).mpr hi, fun s => ?_⟩
      obtain ⟨x, hx⟩ := hs s
      exact ⟨x, limitExt W hx⟩
  · intro c hc B
    refine ⟨(B + 1).toNat, fun n hn => ?_⟩
    have h := le_mul_of_one_le_right (a := (n : Int)) (by omega : 0 ≤ (n : Int))
      (by omega : 1 ≤ c + 1)
    change B ≤ (n : Int) * (c + 1) - 1
    omega
  · intro c
    constructor
    · intro h
      by_contra hc
      obtain ⟨N, hN⟩ := h 1
      have hpos := hN N (Nat.le_refl N)
      have hnonpos := mul_nonpos_of_nonneg_of_nonpos
        (by omega : 0 ≤ (N : Int)) (by omega : c ≤ 0)
      change 1 ≤ (N : Int) * c at hpos
      omega
    · intro hc B
      refine ⟨B.toNat, fun n hn => ?_⟩
      have h := le_mul_of_one_le_right (by omega : 0 ≤ (n : Int)) hc
      change B ≤ (n : Int) * c
      omega
  · refine ⟨rfl, ?_, vanish freeSLieOne (1, 0)⟩
    change ((0 : Int), (1 : Int)) ≠ ((0 : Int), (0 : Int))
    decide
  · intro x y h
    apply Subtype.ext
    funext k
    exact congrFun (atStage polyTruncTower h (k + 1)) ⟨k, Nat.lt_succ_self k⟩
  · intro h
    let s : InvLim polyTruncTower := ⟨fun _ _ => 1, fun _ => rfl⟩
    obtain ⟨x, hx⟩ := h s
    obtain ⟨N, hN⟩ := x.property
    have hOne := congrFun (atStage polyTruncTower hx (N + 1)) ⟨N, Nat.lt_succ_self N⟩
    change x.val N = 1 at hOne
    have hZero := hN N (Nat.le_refl N)
    omega
