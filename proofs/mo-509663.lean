import OMAStatements.S_mo_509663
import Mathlib

open OMA.S_mo_509663

namespace OMA.P_mo_509663

variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

theorem reconstruct (mul : A → A → A) (u : A) (Δ : A → List (A × A)) (ε : A → R)
    (h : IsFrobeniusAlg R mul u Δ ε) :
    (∀ a, a = (Δ u).foldr (fun p acc => ε (mul a p.1) • p.2 + acc) 0) ∧
    (∀ b, b = (Δ u).foldr (fun p acc => ε (mul p.2 b) • p.1 + acc) 0) := by
  obtain ⟨_, hu, hu', ha, hs, hl, hr, hL, hR⟩ := h
  have move (r : R) (x : A) (s : R) : r • s • x = s • r • x := smul_comm r s x
  constructor
  · intro a
    have hb : IsBilin R (fun x y : A => ε x • y) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ha, hs, add_smul, smul_add, mul_smul, move]
    have he := hL a u A _ hb
    rw [hu'] at he
    rw [← hl a]
    change evalTensor (fun x y => ε x • y) (Δ a) = _
    rw [he]
    simp [evalTensor, mapLeft, List.foldr_map, hl]
  · intro b
    have hb : IsBilin R (fun x y : A => ε y • x) := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ha, hs, add_smul, smul_add, mul_smul, move]
    have he := hR u b A _ hb
    rw [hu] at he
    rw [← hr b]
    change evalTensor (fun x y => ε y • x) (Δ b) = _
    rw [he]
    simp [evalTensor, mapRight, List.foldr_map, hr]

theorem vanish (f : A × A → R) (g : A × A → A) (t : List (A × A))
    (h : ∀ p, f p = 0) : t.foldr (fun p s => f p • g p + s) 0 = 0 := by
  induction t with
  | nil => rfl
  | cons p t ih => simp [h, ih]

theorem combine (f : A × A → R) (g : A × A → A) (t : List (A × A)) :
    t.foldr (fun p s => f p • g p + s) 0 = linComb (t.map f) (t.map g) := by
  induction t with
  | nil => rfl
  | cons p t ih => simp [linComb, ih]

def fs : Submodule ℤ (ℕ → ℤ) where
  carrier := {f | ∃ N : ℕ, ∀ n, N ≤ n → f n = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨N, hf⟩ ⟨K, hg⟩
    exact ⟨max N K, fun n hn => by
      change f n + g n = 0
      rw [hf n (by omega), hg n (by omega), add_zero]⟩
  smul_mem' := by
    rintro r f ⟨N, hf⟩
    exact ⟨N, fun n hn => by
      change r * f n = 0
      rw [hf n hn, mul_zero]⟩

theorem bound (gs : List fs) : ∃ N : ℕ, ∀ cs : List ℤ, ∀ n, N ≤ n → (linComb cs gs : fs).val n = 0 := by
  induction gs with
  | nil =>
    exact ⟨0, fun cs n hn => by cases cs <;> rfl⟩
  | cons g gs ih =>
    obtain ⟨N, hN⟩ := g.property
    obtain ⟨K, hK⟩ := ih
    refine ⟨max N K, ?_⟩
    intro cs n hn
    cases cs with
    | nil => rfl
    | cons r rs =>
      change r * g.val n + (linComb rs gs : fs).val n = 0
      rw [hN n (by omega), hK rs n (by omega), mul_zero, add_zero]

theorem sphereTensor {M : Type} [AddCommGroup M] [Module R M]
    (B : (R × R) → (R × R) → M) (h : IsBilin R B) (a b : R × R) :
    B a b =
      (a.1 * b.1) • B (1, 0) (1, 0) + (a.1 * b.2) • B (1, 0) (0, 1) +
      ((a.2 * b.1) • B (0, 1) (1, 0) + (a.2 * b.2) • B (0, 1) (0, 1)) := by
  obtain ⟨hl, hls, hr, hrs⟩ := h
  have split (p : R × R) : p = p.1 • ((1, 0) : R × R) + p.2 • ((0, 1) : R × R) := by
    ext <;> simp [Prod.smul_mk, smul_eq_mul]
  conv_lhs =>
    rw [show a = _ from split a, hl, hls, hls]
    rw [show b = _ from split b, hr, hr, hrs, hrs, hrs, hrs]
  simp only [smul_add, smul_smul]

theorem coassoc {M : Type} [AddCommGroup M] [Module R M]
    (T : (R × R) → (R × R) → (R × R) → M) (h : IsTrilin R T) (a : R × R) :
    evalCoassocLeft sphereDelta T a = evalCoassocRight sphereDelta T a := by
  obtain ⟨_, hx, _, hy, _, hz⟩ := h
  let E : R × R := (1, 0)
  let F : R × R := (0, 1)
  have e (r : R) : (r, 0) = r • E := by simp [E, Prod.smul_mk, smul_eq_mul]
  have f (r : R) : (0, r) = r • F := by simp [F, Prod.smul_mk, smul_eq_mul]
  simp only [evalCoassocLeft, evalCoassocRight, sphereDelta, List.foldr_cons, List.foldr_nil]
  simp (config := { singlePass := true }) only [e, f]
  simp only [hx, hy, hz, zero_smul, one_smul, zero_add, add_zero]
  have z1 (y z : R × R) : T 0 y z = 0 := by simpa using hx 0 E y z
  have z2 (x z : R × R) : T x 0 z = 0 := by simpa using hy 0 x E z
  have z3 (x y : R × R) : T x y 0 = 0 := by simpa using hz 0 x y E
  simp only [z1, z2, z3, smul_zero, add_zero, zero_add]
  abel

end OMA.P_mo_509663

open OMA.P_mo_509663

theorem OMA.solution : type_of% @OMA.S_mo_509663.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro R A _ _ _ mul u Δ ε h
    obtain ⟨hl, hr⟩ := reconstruct mul u Δ ε h
    refine ⟨hl, hr, ?_, ?_, ⟨(Δ u).map Prod.snd, ?_⟩⟩
    · intro a h0
      exact (hl a).trans (vanish _ _ _ fun p => h0 p.1)
    · intro b h0
      exact (hr b).trans (vanish _ _ _ fun p => h0 p.2)
    · intro a
      exact ⟨_, (hl a).trans (combine _ _ _)⟩
  · refine ⟨inferInstance, inferInstanceAs (AddCommGroup fs), inferInstanceAs (Module ℤ fs), ?_⟩
    intro mul u Δ ε h
    change IsFrobeniusAlg ℤ (A := fs) mul u Δ ε at h
    obtain ⟨hl, _⟩ := reconstruct (A := fs) mul u Δ ε h
    obtain ⟨N, hN⟩ := bound ((Δ u).map Prod.snd)
    let a : fs := ⟨fun n => if n = N then 1 else 0, N + 1, fun n hn => if_neg (by omega)⟩
    have he := (hl a).trans (combine (A := fs) (fun p => ε (mul a p.1)) Prod.snd (Δ u))
    have hz := hN ((Δ u).map fun p => ε (mul a p.1)) N le_rfl
    have ha := (congrArg (fun x : fs => x.val N) he).trans hz
    simpa [a] using ha
  · intro C _ d σ mul hd hdd hσ hσσ hds hl hr hder
    let D : C →+ C := ⟨⟨d, by have := hd 0 0; simp at this; exact this⟩, hd⟩
    let S : C →+ C := ⟨⟨σ, by have := hσ 0 0; simp at this; exact this⟩, hσ⟩
    let L (y : C) : C →+ C := ⟨⟨fun x => mul x y, by have := hl 0 0 y; simp at this; exact this⟩, fun x z => hl x z y⟩
    let P (x : C) : C →+ C := ⟨⟨mul x, by have := hr x 0 0; simp at this; exact this⟩, hr x⟩
    have d0 : d 0 = 0 := D.map_zero
    have s0 : σ 0 = 0 := S.map_zero
    have l0 (y : C) : mul 0 y = 0 := (L y).map_zero
    have r0 (x : C) : mul x 0 = 0 := (P x).map_zero
    let m (x y : Cycle d) : Cycle d :=
      ⟨mul x.val y.val, by rw [hder, x.property, y.property, l0, r0, add_zero]⟩
    have ml (x z y : Cycle d) (h : HomolRel d x z) : HomolRel d (m x y) (m z y) := by
      obtain ⟨u, hu⟩ := h
      refine ⟨mul u y.val, ?_⟩
      change L y.val x.val - L y.val z.val = _
      rw [← map_sub, hu]
      simp [hder, y.property, r0, L]
    have mr (x y z : Cycle d) (h : HomolRel d y z) : HomolRel d (m x y) (m x z) := by
      obtain ⟨u, hu⟩ := h
      refine ⟨mul (σ x.val) u, ?_⟩
      change P x.val y.val - P x.val z.val = _
      rw [← map_sub, hu]
      simp [hder, hds, x.property, s0, l0, hσσ, P]
    refine ⟨Quot.map₂ m mr ml, homolClass ⟨0, d0⟩, ?_, ?_, ?_, ?_⟩
    · intro u
      exact ⟨⟨d u, hdd u⟩, rfl, Quot.sound ⟨u, sub_zero _⟩⟩
    · refine Quot.ind fun y => congrArg homolClass (Subtype.ext (l0 y.val))
    · intros
      rfl
    · intro ha
      refine Quot.ind fun x => Quot.ind fun y => Quot.ind fun z => ?_
      exact congrArg homolClass (Subtype.ext (ha x.val y.val z.val))
  · intro R _
    refine ⟨inferInstance, inferInstance, ?_, ?_, (fun _ _ _ => coassoc), ?_⟩
    · intros
      ext <;> simp [sphereMul] <;> ring
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intros; ext <;> simp [sphereMul] <;> ring
      · intros; ext <;> simp [sphereMul, smul_eq_mul] <;> ring
      · intros; ext <;> simp [sphereMul] <;> ring
      · intros; ext <;> simp [sphereMul, smul_eq_mul] <;> ring
      · intros; ext <;> simp [sphereMul]
      · intros; ext <;> simp [sphereMul]
      · intros; rfl
      · intros; rfl
      · intros; ext <;> simp [applyCounitLeft, sphereDelta, sphereCounit, smul_eq_mul]
      · intros; ext <;> simp [applyCounitRight, sphereDelta, sphereCounit, smul_eq_mul]
      · intro a b M _ _ B hB
        simp only [evalTensor, mapLeft, sphereDelta, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, sphereMul]
        simp (config := { singlePass := true }) only [sphereTensor B hB]
        simp <;> module
      · intro a b M _ _ B hB
        simp only [evalTensor, mapRight, sphereDelta, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, sphereMul]
        simp (config := { singlePass := true }) only [sphereTensor B hB]
        simp <;> module
    · intro n
      by_cases hn : n % 2 = 0 <;> ext <;> simp [evalTensor, sphereDelta, hn, add_comm]
  · intro n A _ hn h A0 mul hadd u hu
    obtain ⟨x, hx⟩ := A0
    have hu0 := h n (by omega) u
    have hm := hadd n 0 0 0 x
    simp only [zero_add] at hm
    have hm0 : mul n 0 0 x = 0 := by
      exact add_left_cancel (hm.symm.trans (add_zero _).symm)
    have he := hu x
    rw [hu0, hm0] at he
    have castZero (i j : Int) (e : i = j) : cast (congrArg A e) (0 : A i) = (0 : A j) := by
      subst j
      rfl
    exact hx (by simpa [castZero] using (congrArg (cast (congrArg A (by omega : n + 0 - n = 0))) he).symm)
  · intro n A _ h op k hk x
    exact h (k - n) (by omega) (op k x)
