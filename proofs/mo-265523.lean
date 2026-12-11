import OMAStatements.S_mo_265523
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

open OMA.S_mo_265523
open TrivSqZeroExt

namespace OMA.P_mo_265523

variable {R E : Type} [CommRing R] [Ring E] [Algebra R E]
variable (D : S1DGA R E) (C : S1Connection D)

def hor (x : E) : E := x - C.θ * D.ι x

def prev {N : ℕ} (k : Fin (N+1)) : Fin (N+1) := ⟨k.val - 1, by omega⟩

lemma diff {N : ℕ} (f : Fin (N+1) → E) (k) :
    cartanDiff D N f k = D.d (f k) - if k.val = 0 then 0 else D.ι (f (prev k)) := by
  by_cases h : k.val = 0 <;> simp only [cartanDiff, LinearMap.coe_mk, AddHom.coe_mk, prev, h, dite_true, dite_false,
      if_true, if_false, sub_zero]

lemma cw {N : ℕ} (f : Fin (N+1) → E) :
    chernWeilMap D C N f = ∑ k, (D.d C.θ)^k.val * hor D C (f k) := by
  simp [chernWeilMap, hor, mul_sub, mul_assoc]

lemma identities (N : ℕ) (f : Fin (N+1) → E) (hf : ∀ k, f k ∈ invSubmodule D)
    (hn : (D.d C.θ)^(N+1) = 0) :
    cartanDiff D N (cartanDiff D N f) = 0 ∧
    chernWeilMap D C N f ∈ basicSubmodule D ∧
    D.d (chernWeilMap D C N f) = chernWeilMap D C N (cartanDiff D N f) := by
  let w := D.d C.θ
  have li (k : Fin (N+1)) : D.d (D.ι (f k)) + D.ι (D.d (f k)) = 0 := hf k
  have hi (x : E) : D.ι (hor D C x) = 0 := by
    simp [hor, D.ι_leibniz, C.ι_θ, D.ι_sq]
  have hp (n : ℕ) : D.d (w^n) = 0 ∧ D.ι (w^n) = 0 := by
    have h1 : ∀ l : E →ₗ[R] E, (∀ x y, l (x*y) = l x * y + D.ε x * l y) → l 1 = 0 := by
      intro l hl
      have h := hl 1 1
      simp only [mul_one, D.ε_one, one_mul] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    induction n with
    | zero => simpa using And.intro (h1 D.d D.d_leibniz) (h1 D.ι D.ι_leibniz)
    | succ n ih => simp [pow_succ, D.d_leibniz, D.ι_leibniz, ih.1, ih.2, w, D.d_sq, C.ι_curv]
  have he (n : ℕ) : D.ε (w^n) = w^n := by
    induction n with
    | zero => simp [D.ε_one]
    | succ n ih => simp [pow_succ, D.ε_mul, ih, w, D.ε_d, C.ε_θ]
  have hd (k : Fin (N+1)) :
      D.d (hor D C (f k)) = hor D C (D.d (f k)) - w * D.ι (f k) := by
    have hl := eq_neg_of_add_eq_zero_left (li k)
    simp only [hor, map_sub, D.d_leibniz, C.ε_θ, w, hl, mul_neg, neg_mul, neg_neg]
    abel
  have hmul (n : ℕ) (x : E) : D.ι (w^n * x) = w^n * D.ι x := by
    simp [D.ι_leibniz, (hp n).2, he]
  refine ⟨?_, ?_, ?_⟩
  · funext k
    by_cases hk : k.val = 0
    · simp [diff, hk, D.d_sq]
    · simp only [diff, hk, if_false, map_sub, D.d_sq]
      have hh := eq_neg_of_add_eq_zero_left (li (prev k))
      split_ifs <;> simp [map_sub, D.ι_sq, hh]
  · have hz : D.ι (chernWeilMap D C N f) = 0 := by
      simp [cw, map_sum, ← show w = D.d C.θ from rfl, hmul, hi]
    refine ⟨hz, ?_⟩
    change D.d (D.ι _) + D.ι (D.d _) = 0
    rw [hz, map_zero, zero_add, cw, map_sum, map_sum]
    change (∑ k : Fin (N+1), D.ι (D.d (w^k.val * hor D C (f k)))) = 0
    have hw (x : E) : D.ι (w * D.ι x) = 0 := by
      simp [D.ι_leibniz, w, C.ι_curv, D.ι_sq]
    simp [D.d_leibniz, (hp _).1, he, hd, hmul, hi, hw]
  · rw [cw, cw, map_sum]
    change (∑ k : Fin (N+1), D.d (w^k.val * hor D C (f k))) =
      ∑ k : Fin (N+1), w^k.val * hor D C (cartanDiff D N f k)
    simp only [D.d_leibniz, (hp _).1, he, zero_mul, zero_add, hd, mul_sub,
      Finset.sum_sub_distrib, diff]
    have hs (x y : E) : hor D C (x-y) = hor D C x - hor D C y := by
      simp only [hor, map_sub, mul_sub]
      abel
    have hs' (k : Fin (N+1)) :
        hor D C (if k.val = 0 then 0 else D.ι (f (prev k))) =
          if k.val = 0 then 0 else D.ι (f (prev k)) := by
      split_ifs <;> simp [hor, D.ι_sq]
    simp only [hs, hs', mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (N+1) => w^k.val * (w * D.ι (f k))),
      Fin.sum_univ_succ (f := fun k : Fin (N+1) => w^k.val *
        (if k.val = 0 then 0 else D.ι (f (prev k))))]
    change w^(N+1) = 0 at hn
    simp only [Fin.val_last, Fin.val_zero, if_true, mul_zero, zero_add, ← mul_assoc,
      ← pow_succ, hn, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have h : prev k.succ = k.castSucc := by apply Fin.ext; simp [prev]
    simp [h]

lemma descent (N : ℕ) (A : Submodule R E) (ha : A ≤ invSubmodule D)
    (hc : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) (hn : (D.d C.θ)^(N+1) = 0) :
    ∃ H : CartanCohomology D N A →ₗ[R] BasicCohomology D,
      ∀ f (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D N))
      (hΦ : chernWeilMap D C N f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
      H (Submodule.Quotient.mk ⟨f, hf⟩) = Submodule.Quotient.mk ⟨chernWeilMap D C N f, hΦ⟩ := by
  let P := Submodule.pi Set.univ (fun _ : Fin (N+1) => A)
  let Z := P ⊓ LinearMap.ker (cartanDiff D N)
  let B := basicSubmodule D ⊓ LinearMap.ker D.d
  have h (f : P) := identities D C N f (fun k => ha (f.2 k (Set.mem_univ k))) hn
  let L : Z →ₗ[R] B := ((chernWeilMap D C N).domRestrict Z).codRestrict B (fun f => by
    have e : cartanDiff D N f = 0 := f.2.2
    exact ⟨(h ⟨f, f.2.1⟩).2.1, by
      change D.d (chernWeilMap D C N f) = 0
      rw [(h ⟨f, f.2.1⟩).2.2, e, map_zero]⟩)
  refine ⟨Submodule.mapQ _ _ L ?_, fun _ _ _ => rfl⟩
  intro f hf
  obtain ⟨g, hg⟩ := hf
  refine ⟨⟨chernWeilMap D C N g, (h g).2.1⟩, ?_⟩
  change D.d (chernWeilMap D C N g) = chernWeilMap D C N f
  rw [(h g).2.2]
  exact congrArg (chernWeilMap D C N) hg

abbrev Model (K : Type) := DualNumber (K × K)

def grade {K : Type} [Field K] (x : Model K) : Model K := ⟨x.fst, -x.snd⟩

@[simp] lemma grade_fst {K : Type} [Field K] (x : Model K) : (grade x).fst = x.fst := rfl
@[simp] lemma grade_snd {K : Type} [Field K] (x : Model K) : (grade x).snd = -x.snd := rfl

def flat (K : Type) [Field K] : S1DGA K (Model K) where
  d := 0
  ι := {
    toFun := fun x => inl x.snd
    map_add' := by intros; apply TrivSqZeroExt.ext <;> simp
    map_smul' := by intros; apply TrivSqZeroExt.ext <;> simp }
  ε := {
    toFun := grade
    map_add' := by intros; apply TrivSqZeroExt.ext <;> simp [add_comm]
    map_smul' := by intros; apply TrivSqZeroExt.ext <;> simp }
  d_sq _ := rfl
  ι_sq _ := rfl
  ε_invol x := show grade (grade x) = x by apply TrivSqZeroExt.ext <;> simp
  ε_mul x y := show grade (x*y) = grade x * grade y by
    apply TrivSqZeroExt.ext <;> simp [add_comm, DualNumber.snd_mul]
  ε_one := show grade 1 = 1 by apply TrivSqZeroExt.ext <;> simp
  ε_d _ := show grade 0 = -0 by apply TrivSqZeroExt.ext <;> simp
  ε_ι x := show grade (inl x.snd) = -(inl (grade x).snd) by
    apply TrivSqZeroExt.ext <;> simp
  d_leibniz := by intros; simp
  ι_leibniz x y := show inl (snd (x*y)) = inl x.snd * y + grade x * inl y.snd by
    apply TrivSqZeroExt.ext <;> simp [DualNumber.snd_mul, add_comm]

def flatConn (K : Type) [Field K] : S1Connection (flat K) where
  θ := inr 1
  ε_θ := show grade (inr 1 : Model K) = -inr 1 by apply TrivSqZeroExt.ext <;> simp
  ι_θ := rfl
  ι_curv := rfl

def second (K : Type) [Field K] : Model K →ₗ[K] K where
  toFun x := x.fst.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma flatExample (K : Type) [Field K] (b : Bool) :
    ∃ (E : Type) (instR : Ring E) (instA : Algebra K E)
      (D : @S1DGA K E _ instR instA) (C : S1Connection D) (A : Submodule K E),
      A ≤ invSubmodule D ∧
      (∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A) ∧ (D.d C.θ)^3 = 0 ∧
      ∃ H : CartanCohomology D 2 A →ₗ[K] BasicCohomology D,
      (∀ f (hf : f ∈ Submodule.pi Set.univ (fun _ => A) ⊓ LinearMap.ker (cartanDiff D 2))
        (hΦ : chernWeilMap D C 2 f ∈ basicSubmodule D ⊓ LinearMap.ker D.d),
        H (Submodule.Quotient.mk ⟨f, hf⟩) = Submodule.Quotient.mk ⟨chernWeilMap D C 2 f, hΦ⟩) ∧
      (Function.Surjective H ↔ b = true) ∧ ¬ Function.Injective H := by
  classical
  let D := flat K
  let C := flatConn K
  let A := if b then LinearMap.ker D.ι else LinearMap.ker D.ι ⊓ LinearMap.ker (second K)
  let P := Submodule.pi Set.univ (fun _ : Fin 3 => A)
  let Z := P ⊓ LinearMap.ker (cartanDiff D 2)
  let B := basicSubmodule D ⊓ LinearMap.ker D.d
  have ha : A ≤ LinearMap.ker D.ι := by cases b <;> simp [A]
  have inv : A ≤ invSubmodule D := by
    intro x hx
    change D.d (D.ι x) + D.ι (D.d x) = 0
    simp [D, flat]
  have cl : ∀ a ∈ A, D.d a ∈ A ∧ D.ι a ∈ A := by
    intro a h
    have hi : D.ι a = 0 := ha h
    simp [hi, show D.d a = 0 from rfl]
  have hn : (D.d C.θ)^3 = 0 := zero_pow (by decide)
  obtain ⟨H, hH⟩ := descent D C 2 A inv cl (by exact hn)
  have hb (x : Model K) (hx : D.ι x = 0) : x ∈ B := by
    refine ⟨⟨hx, ?_⟩, rfl⟩
    change D.d (D.ι x) + D.ι (D.d x) = 0
    simp [D, flat]
  have hd (f : Fin 3 → Model K) (hf : f ∈ P) : cartanDiff D 2 f = 0 := by
    funext k
    have hi : ∀ k, D.ι (f k) = 0 := fun k => ha (hf k (Set.mem_univ k))
    simp [diff, hi, show D.d (f k) = 0 from rfl]
  have he (f : Fin 3 → Model K) (hf : f ∈ P) : chernWeilMap D C 2 f = f 0 := by
    have hi : ∀ k, D.ι (f k) = 0 := fun k => ha (hf k (Set.mem_univ k))
    simp [cw, hor, hi, show D.d C.θ = 0 from rfl, Fin.sum_univ_succ]
  have out (f : Z) :
      H (Submodule.Quotient.mk f) =
        Submodule.Quotient.mk (⟨f.val 0, hb _ (ha (f.2.1 0 (Set.mem_univ 0)))⟩ : B) := by
    have e := he f f.2.1
    have hm : chernWeilMap D C 2 f ∈ B := e.symm ▸ hb _ (ha (f.2.1 0 (Set.mem_univ 0)))
    rw [hH f f.2 hm]
    congr 1
    exact Subtype.ext e
  refine ⟨Model K, inferInstance, inferInstance, D, C, A, inv, cl, hn, H, hH, ?_, ?_⟩
  · cases b with
    | false =>
      simp only [Bool.false_eq_true, iff_false]
      intro hs
      let x : Model K := inl (0, 1)
      obtain ⟨z, hz⟩ := hs (Submodule.Quotient.mk (⟨x, hb x rfl⟩ : B))
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [out f] at hz
      obtain ⟨g, hg⟩ := (Submodule.Quotient.eq _).mp hz
      have e : (0 : Model K) = f.val 0 - x := hg
      have hzero : second K (f.val 0) = 0 := (f.2.1 0 (Set.mem_univ 0)).2
      have hx : second K x = 1 := rfl
      have h := congrArg (second K) e
      simp [hzero, hx] at h
    | true =>
      refine ⟨fun _ => rfl, fun _ z => ?_⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hf : (fun _ : Fin 3 => x.val) ∈ P := fun _ _ => x.2.1.1
      exact ⟨Submodule.Quotient.mk (⟨_, ⟨hf, hd _ hf⟩⟩ : Z), out _⟩
  · intro hi
    let x : Model K := inl (1, 0)
    have hx : x ∈ A := by cases b <;> first | exact ⟨rfl, rfl⟩ | rfl
    let f : Fin 3 → Model K := fun k => if k = 1 then x else 0
    have hf : f ∈ P := by intro k _; by_cases h : k = 1 <;> simp [f, h, hx]
    let z : Z := ⟨f, ⟨hf, hd _ hf⟩⟩
    have h : H (Submodule.Quotient.mk z) = H 0 := by
      rw [out z, map_zero]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (by
        refine ⟨0, ?_⟩
        change D.d 0 = f 0
        simp [f, D, flat])
    obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp (hi h)
    have e : cartanDiff D 2 g = f := hg
    have h := congrFun ((hd g g.2).symm.trans e) (1 : Fin 3)
    have h' := congrArg (fun a : Model K => a.fst.1) h
    simp [f, x] at h'

end OMA.P_mo_265523

open OMA.P_mo_265523

theorem OMA.solution : type_of% @OMA.S_mo_265523.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R E _ _ _ D C N A ha hc hn
    exact ⟨fun f hf => identities D C N f (fun k => ha (hf k)) hn, descent D C N A ha hc hn⟩
  · intro K _
    obtain ⟨E, iR, iA, D, C, A, ha, hc, hn, H, hH, hs, hi⟩ := flatExample K false
    exact ⟨E, iR, iA, D, C, A, ha, hc, hn, H, hH, fun h => by simpa using hs.mp h, hi⟩
  · intro K _
    obtain ⟨E, iR, iA, D, C, A, ha, hc, hn, H, hH, hs, hi⟩ := flatExample K true
    exact ⟨E, iR, iA, D, C, A, ha, hc, hn, H, hH, hs.mpr rfl, hi⟩
