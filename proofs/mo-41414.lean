import OMAStatements.S_mo_41414
import Mathlib

open OMA.S_mo_41414

namespace OMA.P_mo_41414

theorem binomNat_eq : ∀ n k : Nat, binomNat n k = Nat.choose n k
  | _, 0 => by simp [binomNat]
  | 0, _ + 1 => by simp [binomNat]
  | n + 1, k + 1 => by
      rw [binomNat, binomNat_eq n k, binomNat_eq n (k + 1), Nat.choose_succ_succ]

theorem fwdDiff_sub (f g : Nat → Int) : ∀ k t : Nat,
    OMA.S_mo_41414.fwdDiff k (fun s => f s - g s) t = OMA.S_mo_41414.fwdDiff k f t - OMA.S_mo_41414.fwdDiff k g t
  | 0, t => by simp [OMA.S_mo_41414.fwdDiff]
  | k + 1, t => by
      rw [OMA.S_mo_41414.fwdDiff, OMA.S_mo_41414.fwdDiff, OMA.S_mo_41414.fwdDiff, fwdDiff_sub f g k (t + 1), fwdDiff_sub f g k t]
      ring

theorem key (d c : Nat) : ∀ j r t : Nat, d ≤ t →
    OMA.S_mo_41414.fwdDiff j (fun s => ((Nat.choose (s - d + c) (r + j) : Nat) : Int)) t
      = ((Nat.choose (t - d + c) r : Nat) : Int)
  | 0, r, t, _ => by simp [OMA.S_mo_41414.fwdDiff]
  | j + 1, r, t, h => by
      have e : (fun s => ((Nat.choose (s - d + c) (r + (j + 1)) : Nat) : Int))
          = (fun s => ((Nat.choose (s - d + c) ((r + 1) + j) : Nat) : Int)) := by
        funext s
        rw [show r + (j + 1) = (r + 1) + j by omega]
      rw [e, OMA.S_mo_41414.fwdDiff, key d c j (r + 1) (t + 1) (by omega), key d c j (r + 1) t h]
      rw [show t + 1 - d + c = (t - d + c) + 1 by omega, Nat.choose_succ_succ']
      push_cast
      ring

theorem part1a (k d t : Nat) (h : d ≤ t) :
    OMA.S_mo_41414.fwdDiff k (hilbHyp (k + 1) d) t = (d : Int) := by
  have hfun : hilbHyp (k + 1) d =
      fun s => ((Nat.choose (s - 0 + (k + 1)) (1 + k) : Nat) : Int)
        - ((Nat.choose (s - d + (k + 1)) (1 + k) : Nat) : Int) := by
    funext s
    simp [hilbHyp, hilbPn, binomNat_eq, Nat.add_comm 1 k]
  rw [hfun, fwdDiff_sub, key 0 (k + 1) k 1 t (Nat.zero_le _), key d (k + 1) k 1 t h]
  simp only [Nat.choose_one_right]
  push_cast [Nat.cast_sub h]
  simp

theorem part1b (k d1 d2 : Nat) : hilbHyp (k + 1) d1 = hilbHyp (k + 1) d2 ↔ d1 = d2 := by
  constructor
  · intro h
    have h1 := part1a k d1 (max d1 d2) (le_max_left _ _)
    have h2 := part1a k d2 (max d1 d2) (le_max_right _ _)
    rw [h] at h1
    rw [h1] at h2
    exact_mod_cast h2
  · intro h
    rw [h]

end OMA.P_mo_41414

open OMA.P_mo_41414 in
theorem OMA.solution : type_of% @OMA.S_mo_41414.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    refine ⟨fun d t h => part1a k d t h, fun d1 d2 => part1b k d1 d2, ?_⟩
    rintro N ⟨f, hf, hinj⟩
    let g : Nat → Fin (N + 1) := fun i => ⟨f i, Nat.lt_succ_of_le (hf i)⟩
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite g
    apply hne
    apply hinj
    have : f i = f j := by
      have := congrArg Fin.val hij
      simpa [g] using this
    rw [this]
  · intro NS inter H K IsCurve m N hH hHodge hK
    have bound : ∀ (Y : NS) (pa : Int),
        IsCurve Y → 1 ≤ inter H Y → inter H Y ≤ (N : Int) → 0 ≤ pa →
        2 * pa - 2 = inter Y Y + inter K Y →
        2 * inter H H * pa ≤
          2 * inter H H + (N : Int) * (N : Int) + (m : Int) * (N : Int) * inter H H := by
      intro Y pa hc h1 h2 h0 hadj
      have hd := hHodge Y
      have hk := hK Y hc
      have hsq : inter H Y * inter H Y ≤ (N : Int) * (N : Int) := by nlinarith
      have hkN : inter K Y ≤ (m : Int) * (N : Int) := by
        have : (m : Int) * inter H Y ≤ (m : Int) * (N : Int) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      have e : 2 * inter H H * pa = 2 * inter H H + inter H H * inter Y Y
          + inter H H * inter K Y := by
        have : 2 * pa = 2 + inter Y Y + inter K Y := by linarith
        calc 2 * inter H H * pa = inter H H * (2 * pa) := by ring
          _ = _ := by rw [this]; ring
      have hKH : inter H H * inter K Y ≤ inter H H * ((m : Int) * (N : Int)) :=
        mul_le_mul_of_nonneg_left hkN (le_of_lt hH)
      nlinarith
    refine ⟨bound, ?_⟩
    rintro ⟨Y, pa, hc, hdeg, hpa, hadj, hinj⟩
    set C : Int := 2 * inter H H + (N : Int) * (N : Int) + (m : Int) * (N : Int) * inter H H
    have hpaC : ∀ i, pa i ≤ C := by
      intro i
      have := bound (Y i) (pa i) (hc i) (hdeg i).1 (hdeg i).2 (hpa i) (hadj i)
      have hp := hpa i
      nlinarith
    let g : Nat → Int × Int := fun i => (inter H (Y i), pa i)
    have ginj : Function.Injective g := by
      intro i j hij
      apply hinj
      simp only [g, Prod.mk.injEq] at hij
      rw [hij.1, hij.2]
    have hfin : (Set.range g).Finite := by
      apply Set.Finite.subset ((Set.finite_Icc (1 : Int) N).prod (Set.finite_Icc (0 : Int) C))
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(hdeg i).1, (hdeg i).2⟩, ⟨hpa i, hpaC i⟩⟩
    exact Set.infinite_range_of_injective ginj hfin
  · refine ⟨?_, ?_⟩
    · intro p q hp hq
      refine ⟨?_, ?_, ?_⟩
      · simp only [quadInter]; nlinarith [mul_pos hp hq]
      · rintro ⟨a, b⟩
        simp only [quadInter]
        nlinarith [sq_nonneg (p * b - q * a)]
      · rintro ⟨a, b⟩ ha hb
        simp only [quadInter, quadCanonical] at *
        nlinarith
    · refine ⟨fun k => ((k : Int) + 1, -(k : Int)), fun k => -((k : Int) * ((k : Int) + 1)), ?_, ?_, ?_⟩
      · intro k; simp only [quadInter]; ring
      · intro k; simp only [quadInter, quadCanonical]; ring
      · intro i j h
        have h0 := congrFun h 0
        simp only [surfHilb, quadInter] at h0
        have e : (i : Int) * ((i : Int) + 1) = (j : Int) * ((j : Int) + 1) := by linarith
        rcases lt_trichotomy i j with hl | hl | hl
        · have : (i : Int) < j := by exact_mod_cast hl
          nlinarith
        · exact hl
        · have : (j : Int) < i := by exact_mod_cast hl
          nlinarith
