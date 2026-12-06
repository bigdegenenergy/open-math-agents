import OMAStatements.S_mo_467718
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

open OMA.S_mo_467718

namespace OMA.P_mo_467718

lemma eps_app {V : Type} [AddCommGroup V] [Module K V]
    (T : V →ₗ[K] V) (p : V × V) :
    epsilonMatrix T p = (0, T p.1) := rfl

lemma hom_dim {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (T : V →ₗ[K] V) :
    homologyDim (epsilonMatrix T) = 2 * Module.finrank K (LinearMap.ker T) := by
  let D := epsilonMatrix T
  have hD : LinearMap.range D ≤ LinearMap.ker D := by
    rintro _ ⟨p, rfl⟩
    change epsilonMatrix T (epsilonMatrix T p) = 0
    simp [eps_app]
  let f : LinearMap.ker D →ₗ[K] LinearMap.ker T × V :=
    { toFun := fun p => (⟨p.val.1, by
        have h := LinearMap.mem_ker.mp p.property
        change epsilonMatrix T p.val = 0 at h
        exact congrArg (fun z : V × V => z.2) h⟩, p.val.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z : LinearMap.ker T × V => z.2) h)
    · rintro ⟨x,y⟩
      refine ⟨⟨(x.val,y), ?_⟩, rfl⟩
      change epsilonMatrix T (x.val,y) = 0
      simp [eps_app, LinearMap.mem_ker.mp x.property]
  have hk := (LinearEquiv.ofBijective f hf).finrank_eq
  rw [Module.finrank_prod] at hk
  have hr := D.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hr
  have hb := (Submodule.comapSubtypeEquivOfLe hD).finrank_eq
  change Module.finrank K (LinearMap.ker D ⧸ (LinearMap.range D).comap (LinearMap.ker D).subtype) = _
  have hq := ((LinearMap.range D).comap (LinearMap.ker D).subtype).finrank_quotient_add_finrank (R := K)
  omega

lemma same_of_sum : ∀ x y : K, x + y = 0 → x = y := by decide

def extend {n : ℕ} (g : Fin n → K) (a b : ℕ) : K :=
  if h : a + b < n then g ⟨a+b,h⟩ else 0

lemma extend_left {n : ℕ} (g : Fin n → K) (a b : Fin n) :
    next (fun c => extend g c.val b.val) a = extend g (a.val+1) b.val := by
  by_cases h : a.val + 1 < n
  · simp [next, h]
  · have hh : ¬ a.val + 1 + b.val < n := by omega
    simp [next, h, extend, hh]

lemma extend_right {n : ℕ} (g : Fin n → K) (a b : Fin n) :
    next (fun c => extend g a.val c.val) b = extend g (a.val+1) b.val := by
  by_cases h : b.val + 1 < n
  · simp [next, h, extend, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  · have hh : ¬ a.val + 1 + b.val < n := by omega
    simp [next, h, extend, hh]

lemma grid_reconstruct {n : ℕ} (hn : 0 < n) (f : LinearMap.ker (grid n)) :
    ∀ (a : ℕ) (ha : a < n) (b : Fin n),
      f.val ⟨a,ha⟩ b = extend (f.val ⟨0,hn⟩) a b.val := by
  have hf := LinearMap.mem_ker.mp f.property
  intro a
  induction a with
  | zero =>
    intro ha b
    simp [extend, b.isLt]
  | succ a ih =>
    intro ha b
    have ha' : a < n := by omega
    have h := congrFun (congrFun hf ⟨a,ha'⟩) b
    change next (fun c => f.val c b) ⟨a,ha'⟩ + next (f.val ⟨a,ha'⟩) b = 0 at h
    simp only [next, dif_pos ha] at h
    rw [same_of_sum _ _ h]
    by_cases hb : b.val+1<n
    · simp only [dif_pos hb]
      rw [ih ha' ⟨b.val+1,hb⟩]
      simp [extend, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    · simp only [dif_neg hb]
      have hh : ¬ a+1+b.val<n := by omega
      simp [extend, hh]

lemma grid_dim (n : ℕ) (hn : 0 < n) :
    Module.finrank K (LinearMap.ker (grid n)) = n := by
  let f : LinearMap.ker (grid n) →ₗ[K] (Fin n → K) :=
    { toFun := fun p => p.val ⟨0,hn⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext a b
      rw [grid_reconstruct hn x a.val a.isLt b, grid_reconstruct hn y a.val a.isLt b]
      change x.val ⟨0,hn⟩ = y.val ⟨0,hn⟩ at h
      rw [h]
    · intro g
      refine ⟨⟨fun a b => extend g a.val b.val, ?_⟩, ?_⟩
      · apply LinearMap.mem_ker.mpr
        funext a b
        change next (fun c => extend g c.val b.val) a + next (fun c => extend g a.val c.val) b = 0
        rw [extend_left, extend_right]
        exact (show ∀ x : K, x + x = 0 by decide) _
      · funext b
        change extend g 0 b.val = g b
        simp [extend, b.isLt]
  simpa [Module.finrank_pi] using (LinearEquiv.ofBijective f hf).finrank_eq

lemma row_dim (n : ℕ) (hn : 0 < n) :
    Module.finrank K (LinearMap.ker (periodic n)) = n+1 := by
  let f : LinearMap.ker (periodic n) →ₗ[K] (Fin n → K) × K :=
    { toFun := fun p => (fun a => (p.val a).1, (p.val ⟨0,hn⟩).2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have cond (p : LinearMap.ker (periodic n)) (a : Fin n) (ha : 0 < a.val) :
      (p.val a).2 = (p.val a).1 := by
    have h := congrFun (LinearMap.mem_ker.mp p.property) (⟨a.val-1, by omega⟩ : Fin n)
    change (next (fun c => (p.val c).1 + (p.val c).2) ⟨a.val-1, by omega⟩, _) = (0,0) at h
    have hh : a.val-1+1<n := by omega
    have he : (⟨a.val-1+1,hh⟩ : Fin n) = a := by apply Fin.ext; change a.val-1+1 = a.val; omega
    have hh' := congrArg Prod.fst h
    simp [next, hh, he] at hh'
    exact (same_of_sum _ _ hh').symm
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      change (x.val ⟨0,hn⟩).2 = (y.val ⟨0,hn⟩).2 at h2
      apply Subtype.ext
      funext a
      apply Prod.ext
      · exact congrFun h1 a
      · by_cases ha : a.val = 0
        · have he : a = ⟨0,hn⟩ := Fin.ext ha
          simpa [he] using h2
        · rw [cond x a (by omega), cond y a (by omega)]
          exact congrFun h1 a
    · rintro ⟨g,z⟩
      refine ⟨⟨fun a => (g a, if a.val=0 then z else g a), ?_⟩, ?_⟩
      · apply LinearMap.mem_ker.mpr
        funext a
        change (next (fun c => g c + if c.val=0 then z else g c) a,
          next (fun c => g c + if c.val=0 then z else g c) a) = (0,0)
        by_cases h : a.val+1<n
        · simp [next, h, show ¬ a.val+1=0 by omega, show ∀ x : K, x+x=0 by decide]
        · simp [next, h]
      · apply Prod.ext
        · rfl
        · change (if (0:ℕ)=0 then z else g ⟨0,hn⟩) = z
          simp
  simpa [Module.finrank_prod, Module.finrank_pi] using (LinearEquiv.ofBijective f hf).finrank_eq

end OMA.P_mo_467718

open OMA.P_mo_467718

theorem OMA.solution : type_of% @OMA.S_mo_467718.main := by
  have h (i : ℕ) (hi : 1 ≤ i) :
      ordinaryHomology i = 4*i ∧ periodicHomology i = 4*i+2 := by
    constructor
    · rw [ordinaryHomology, hom_dim, grid_dim _ (by omega)]
      omega
    · rw [periodicHomology, hom_dim, row_dim _ (by omega)]
      omega
  refine ⟨h, ?_⟩
  intro A B N
  let i := N+A+B+2
  have hi : 1 ≤ i := by dsimp [i]; omega
  refine ⟨i, by dsimp [i]; omega, ?_⟩
  rw [(h i hi).1, (h i hi).2]
  have hA : A ≤ i := by dsimp [i]; omega
  have hB : B ≤ i := by dsimp [i]; omega
  have h2 : 2 ≤ i := by dsimp [i]; omega
  nlinarith [Nat.mul_le_mul_right i hA, Nat.mul_le_mul_left i h2]
