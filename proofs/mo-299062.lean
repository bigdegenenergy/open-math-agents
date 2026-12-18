import OMAStatements.S_mo_299062
import Mathlib

open OMA.S_mo_299062
open Finset
open scoped BigOperators

namespace OMA.P_mo_299062

theorem cancel {A : Type*} [CommRing A] {u x y : A}
    (hu : ∀ a, u * a = 0 → a = 0) (h : u * x = u * y) : x = y := by
  apply sub_eq_zero.mp
  exact hu _ (by rw [mul_sub, h, sub_self])

theorem flat {A : Type*} [CommRing A] (p f : A)
    (hp : ∀ a, p * a = 0 → a = 0) (hf : ∀ a, f * a = 0 → a = 0) :
    IsFlatQuot p f ↔ IsNZDModPi p f := by
  constructor
  · rintro h g ⟨q, hq⟩
    obtain ⟨r, hr⟩ := h q ⟨g, hq.symm⟩
    exact ⟨r, cancel hf (by rw [hq, hr]; ring)⟩
  · rintro h g ⟨q, hq⟩
    obtain ⟨r, hr⟩ := h q ⟨g, hq.symm⟩
    exact ⟨r, cancel hp (by rw [hq, hr]; ring)⟩

theorem rangeSum {A : Type*} [CommRing A] (m : ℕ) (f : ℕ → A) :
    finSumR m f = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp [finSumR]
  | succ m ih => rw [finSumR, sum_range_succ, ih]

theorem nodeExt {A : Type*} {f g : NodeFiber A} (hc : f.const = g.const)
    (hx : ∀ i, f.xCoeff i = g.xCoeff i) (hy : ∀ i, f.yCoeff i = g.yCoeff i) : f = g := by
  have hx' := funext hx
  have hy' := funext hy
  cases f
  cases g
  simp_all

theorem convComm {A : Type*} [CommRing A] (f g : ℕ → A) (n : ℕ) :
    (∑ a ∈ range n, f a * g (n - 1 - a)) =
      ∑ a ∈ range n, g a * f (n - 1 - a) := by
  rw [← sum_range_reflect (fun a => g a * f (n - 1 - a)) n]
  apply sum_congr rfl
  intro a ha
  have ha' := mem_range.mp ha
  have hh : n - 1 - (n - 1 - a) = a := by omega
  simp [hh, mul_comm]

theorem laws (k : Type) [CommRing k] (f g h : NodeFiber k) :
    nfMul f g = nfMul g f ∧ nfMul nfOne f = f ∧
      nfMul f (nfAdd g h) = nfAdd (nfMul f g) (nfMul f h) ∧
      nfMul (nfX (k := k)) nfY = nfZero := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply nodeExt
    · exact mul_comm _ _
    · intro i
      simp only [nfMul, rangeSum, convComm f.xCoeff g.xCoeff]
      ring
    · intro i
      simp only [nfMul, rangeSum, convComm f.yCoeff g.yCoeff]
      ring
  · apply nodeExt <;> simp [nfMul, nfOne, rangeSum]
  · apply nodeExt
    · exact mul_add _ _ _
    · intro i
      simp only [nfMul, nfAdd, rangeSum, mul_add, sum_add_distrib]
      ring
    · intro i
      simp only [nfMul, nfAdd, rangeSum, mul_add, sum_add_distrib]
      ring
  · apply nodeExt <;> simp [nfMul, nfX, nfY, nfZero, rangeSum]

theorem linearCoeff {A : Type*} [CommRing A] (a c : A) (g : ℕ → A) (i : ℕ) :
    (if i = 0 then a else 0) * c + finSumR i (fun j => (if j = 0 then a else 0) *
      g (i - 1 - j)) = a * (if i = 0 then c else g (i - 1)) := by
  cases i with
  | zero => simp [finSumR]
  | succ i => simp [rangeSum, ite_mul]

theorem linearZero {k : Type*} [Field k] (a b : k) (g : NodeFiber k) :
    nfMul (linSection a b) g = nfZero ↔
      (∀ i, a * (if i = 0 then g.const else g.xCoeff (i - 1)) = 0) ∧
      (∀ i, b * (if i = 0 then g.const else g.yCoeff (i - 1)) = 0) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [nfMul, linSection, nfZero, zero_mul, zero_add, linearCoeff] using
        (congrArg (fun t : NodeFiber k => t.xCoeff i) h)
    · intro i
      simpa only [nfMul, linSection, nfZero, zero_mul, zero_add, linearCoeff] using
        (congrArg (fun t : NodeFiber k => t.yCoeff i) h)
  · rintro ⟨hx, hy⟩
    apply nodeExt
    · simp [nfMul, linSection, nfZero]
    · intro i
      simpa only [nfMul, linSection, nfZero, zero_mul, zero_add, linearCoeff] using hx i
    · intro i
      simpa only [nfMul, linSection, nfZero, zero_mul, zero_add, linearCoeff] using hy i

theorem nonzeroX {k : Type*} [Field k] : nfX (k := k) ≠ nfZero := by
  intro h
  have e := congrArg (fun t : NodeFiber k => t.xCoeff 0) h
  simpa [nfX, nfZero] using e

theorem nonzeroY {k : Type*} [Field k] : nfY (k := k) ≠ nfZero := by
  intro h
  have e := congrArg (fun t : NodeFiber k => t.yCoeff 0) h
  simpa [nfY, nfZero] using e

theorem killX {k : Type*} [Field k] (b : k) :
    nfMul (linSection 0 b) nfX = nfZero := by
  apply (linearZero ..).mpr
  simp [nfX]

theorem killY {k : Type*} [Field k] (a : k) :
    nfMul (linSection a 0) nfY = nfZero := by
  apply (linearZero ..).mpr
  simp [nfY]

theorem nzd (k : Type) [Field k] (a b : k) :
    (∀ g : NodeFiber k, nfMul (linSection a b) g = nfZero → g = nfZero) ↔
      (a ≠ 0 ∧ b ≠ 0) := by
  constructor
  · intro h
    exact ⟨fun e => nonzeroX (h _ (e ▸ killX b)), fun e => nonzeroY (h _ (e ▸ killY a))⟩
  · rintro ⟨ha, hb⟩ g hg
    obtain ⟨hx, hy⟩ := (linearZero a b g).mp hg
    apply nodeExt
    · simpa [nfZero] using (mul_eq_zero.mp (hx 0)).resolve_left ha
    · intro i
      simpa [nfZero] using (mul_eq_zero.mp (hx (i + 1))).resolve_left ha
    · intro i
      simpa [nfZero] using (mul_eq_zero.mp (hy (i + 1))).resolve_left hb

theorem dotSum {k : Type*} [CommRing k] {n : ℕ} (u v : Fin n → k) :
    finDot u v = ∑ i, u i * v i := by
  induction n with
  | zero => simp [finDot]
  | succ n ih => rw [Fin.sum_univ_castSucc, finDot, ih]

theorem hyperplane (k : Type) [Field k] (n : ℕ) (c : Fin (n + 2) → k)
    (hc : ∃ i, c i ≠ 0) :
    ∃ x : Fin (n + 2) → k, (∃ j, x j ≠ 0) ∧ finDot c x = 0 := by
  obtain ⟨i, hi⟩ := hc
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨fun t => (if t = j then c i else 0) + (if t = i then -c j else 0), ⟨j, ?_⟩, ?_⟩
  · simpa [hj] using hi
  · rw [dotSum]
    simp [mul_add, mul_ite, sum_add_distrib, mul_comm]

theorem affineDot {k : Type*} [Field k] {n : ℕ} (l w v : Fin n → k) (t : k) :
    finDot l (fun i => w i + t * v i) = finDot l w + t * finDot l v := by
  simp only [dotSum, mul_add, sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem avoid (k : Type) [Field k] [Infinite k] (n : ℕ) (ls : List (Fin n → k))
    (h : ∀ l ∈ ls, ∃ v : Fin n → k, finDot l v ≠ 0) :
    ∃ w : Fin n → k, ∀ l ∈ ls, finDot l w ≠ 0 := by
  classical
  induction ls with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons a ls ih =>
    obtain ⟨w, hw⟩ := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    obtain ⟨v, hv⟩ := h a (by simp)
    let bad := fun l : Fin n → k => -finDot l w / finDot l v
    obtain ⟨t, ht⟩ := ((a :: ls).toFinset.image bad).exists_notMem
    refine ⟨fun i => w i + t * v i, fun l hl hz => ?_⟩
    rw [affineDot] at hz
    by_cases hs : finDot l v = 0
    · rcases List.mem_cons.mp hl with rfl | hl'
      · exact hv hs
      · exact hw l hl' (by simpa [hs] using hz)
    · have he : t = bad l := (eq_div_iff hs).mpr (by linear_combination hz)
      exact ht (mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, he.symm⟩)

end OMA.P_mo_299062

open OMA.P_mo_299062

theorem OMA.solution : type_of% @OMA.S_mo_299062.main := by
  refine ⟨fun A _ => flat (A := A), ⟨laws, nzd, ?_⟩, hyperplane, ?_⟩
  · intro k _
    exact ⟨⟨nfY, nonzeroY, killY 1⟩, (nzd k 1 1).mpr ⟨one_ne_zero, one_ne_zero⟩⟩
  · intro k _ _ s hs
    letI : Infinite k := Infinite.of_injective s (fun _ _ h => hs _ _ h)
    exact avoid k
