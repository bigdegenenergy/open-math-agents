import OMAStatements.S_mo_321336
import Mathlib

open OMA.S_mo_321336
open CategoryTheory Filter Topology

namespace OMA.P_mo_321336

def digit (b : ℕ → Bool) (n : ℕ) : ℕ := if b n then (n+1).factorial else 0

def digits (b : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => digits b n + digit b n

lemma stable {R : Type} [CommRing R] (b : ℕ → Bool) {k n : ℕ}
    (h : ringChar R ∣ (k+1).factorial) (hn : k ≤ n) :
    (digits b n : R) = (digits b k : R) := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hz : ((n+1).factorial : R) = 0 :=
      (CharP.cast_eq_zero_iff R (ringChar R) _).2
        (dvd_trans h (Nat.factorial_dvd_factorial (Nat.succ_le_succ hn)))
    rw [digits, Nat.cast_add, ih]
    simp [digit, apply_ite, hz]

lemma cutoff (R : Type) [CommRing R] [Finite R] :
    ringChar R ∣ (ringChar R + 1).factorial :=
  Nat.dvd_factorial (Nat.pos_of_ne_zero (CharP.char_ne_zero_of_finite R (ringChar R))) (by omega)

noncomputable def op (b : ℕ → Bool) : FiniteRingOperation where
  run R _ x := (digits b (ringChar R) : R) * x
  natural R S _ _ f x := by
    let k := max (ringChar R) (ringChar S)
    have hr := stable (R := R) b (cutoff R) (le_max_left (ringChar R) (ringChar S))
    have hs := stable (R := S) b (cutoff S) (le_max_right (ringChar R) (ringChar S))
    change f ((digits b (ringChar R) : R) * x) = (digits b (ringChar S) : S) * f x
    rw [← hr, ← hs, map_mul, map_natCast]

lemma op_at (b : ℕ → Bool) (R : CommRingCat) [Finite R] (k : ℕ)
    (h : ringChar R ∣ (k+1).factorial) (x : R) :
    (op b).run R x = (digits b k : R) * x := by
  change (digits b (ringChar R) : R) * x = _
  rw [← stable (R := R) b (cutoff R) (le_max_left (ringChar R) k),
      stable (R := R) b h (le_max_right (ringChar R) k)]

lemma lift_tendsto {ι : Type} (D : FiniteRingDiagram ι) (b : ℕ → Bool) (x : LimitPoint D) :
    Tendsto (fun n => liftOperation D (integerOperation (digits b n)) x) atTop
      (𝓝 (liftOperation D (op b) x)) := by
  apply tendsto_subtype_rng.2
  apply tendsto_pi_nhds.2
  intro i
  letI := D.finiteRing i
  apply tendsto_atTop_of_eventually_const (i₀ := ringChar (D.ring i))
  intro n hn
  change (digits b n : D.ring i) * x.val i = (digits b (ringChar (D.ring i)) : D.ring i) * x.val i
  rw [stable b (cutoff (D.ring i)) hn]

lemma op_cont (b : ℕ → Bool) : continuousLimitNatural (op b) := by
  intro ι κ D E f hf h x
  apply tendsto_nhds_unique (hf.continuousAt.tendsto.comp (lift_tendsto D b x))
  exact (lift_tendsto E b (f x)).congr (fun n => (h (digits b n) x).symm)

noncomputable def embed (b : ℕ → Bool) : {τ : FiniteRingOperation // continuousLimitNatural τ} :=
  ⟨op b, op_cont b⟩

lemma digits_congr (b c : ℕ → Bool) (n : ℕ)
    (h : ∀ j < n, b j = c j) : digits b n = digits c n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [digits, digits, ih (fun j hj => h j (by omega)), digit, digit, h k (by omega)]

lemma embed_injective : Function.Injective embed := by
  intro b c h
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let M := (n+2).factorial
    have hM : M ≠ 0 := Nat.factorial_ne_zero _
    letI : NeZero M := ⟨hM⟩
    let R := CommRingCat.of (ZMod M)
    have he := congrArg (fun t : {τ : FiniteRingOperation // continuousLimitNatural τ} => t.val.run R 1) h
    have hd : ringChar R ∣ (n+1+1).factorial := by
      change ringChar (ZMod M) ∣ _
      rw [ZMod.ringChar_zmod_n]
    change (op b).run R 1 = (op c).run R 1 at he
    rw [op_at b R (n+1) hd, op_at c R (n+1) hd, mul_one, mul_one] at he
    have hh : digits b n = digits c n := digits_congr b c n ih
    change (digits b (n+1) : ZMod M) = (digits c (n+1) : ZMod M) at he
    rw [digits, digits, Nat.cast_add, Nat.cast_add, hh, add_left_cancel_iff] at he
    have hz : ((n+1).factorial : ZMod M) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).1 hz
      have hle := Nat.le_of_dvd (Nat.factorial_pos _) hdvd
      dsimp [M] at hle
      rw [show n+2 = (n+1)+1 by omega, Nat.factorial_succ] at hle
      have hp := Nat.factorial_pos (n+1)
      nlinarith
    cases hb : b n <;> cases hc : c n <;> simp_all [digit]

def arrowCode {m : ℕ} {X Y : Obj m} : Arrow m X Y → Fin m ⊕ Fin 5
  | .id _ => .inr 0
  | .copy => .inr 1
  | .scale i => .inl i
  | .first => .inr 2
  | .second => .inr 3
  | .add => .inr 4

lemma finiteArrow (m : ℕ) (X Y : Obj m) : Finite (Arrow m X Y) := by
  apply Finite.of_injective arrowCode
  intro a b h
  cases X <;> cases Y <;> cases a <;> cases b <;> simp_all [arrowCode]

lemma nat_apply {A : Type} [CommRing A] {m : ℕ} {s : Fin m → A}
    (η : ProbeEnd s) {X Y : Obj m} (a : Arrow m X Y) (x : values A X) :
    η.app Y (evaluate s a x) = evaluate s a (η.app X x) :=
  congrArg (fun f : values A X ⟶ values A Y => f x) (η.naturality a)

lemma determined {A : Type} [CommRing A] {m : ℕ} {s : Fin m → A}
    (hs : Algebra.adjoin ℤ (Set.range s) = ⊤) (η : ProbeEnd s) (x : A) :
    η.app .target x = endAtOne η * x := by
  have hc (x : A) : η.app .target x = η.app .single x := nat_apply η Arrow.copy x
  have hfst (p : A × A) : (η.app .pair p).1 = η.app .target p.1 :=
    (nat_apply η Arrow.first p).symm
  have hsnd (p : A × A) : (η.app .pair p).2 = η.app .target p.2 :=
    (nat_apply η Arrow.second p).symm
  let t : A →+ A :=
    { toFun := η.app .target
      map_add' := fun x y => by
        have h := nat_apply η Arrow.add (x,y)
        change η.app .target (x+y) = (η.app .pair (x,y)).1 + (η.app .pair (x,y)).2 at h
        rw [hfst, hsnd] at h
        exact h
      map_zero' := by
        have h := nat_apply η Arrow.add ((0,0) : A × A)
        change η.app .target (0+0) = (η.app .pair (0,0)).1 + (η.app .pair (0,0)).2 at h
        rw [hfst, hsnd] at h
        simp at h
        exact (add_left_cancel (show η.app .target 0 + 0 = η.app .target 0 + η.app .target 0 by simpa using h)).symm }
  have hscale (i : Fin m) (y : A) : t (y * s i) = t y * s i := by
    have h := nat_apply η (Arrow.scale i) y
    change η.app .target (y*s i) = η.app .single y * s i at h
    rw [← hc] at h
    exact h
  have hx : x ∈ Algebra.adjoin ℤ (Set.range s) := by rw [hs]; trivial
  have hall : ∀ y : A, t (y*x) = t y*x := by
    induction hx using Algebra.adjoin_induction with
    | mem z hz => obtain ⟨i,rfl⟩ := hz; exact hscale i
    | algebraMap r =>
      intro y
      change t (y * (r : A)) = t y * (r : A)
      simpa [zsmul_eq_mul, mul_comm] using t.map_zsmul r y
    | add u v hu hv ihu ihv =>
      intro y
      rw [mul_add, map_add, ihu, ihv, mul_add]
    | mul u v hu hv ihu ihv =>
      intro y
      rw [← mul_assoc, ihv, ihu, mul_assoc]
  have h := hall 1
  rw [one_mul] at h
  change η.app .target x = η.app .target 1 * x at h
  change η.app .target x = η.app .single 1 * x
  calc
    η.app .target x = η.app .target 1 * x := h
    _ = η.app .single 1 * x := congrArg (fun z => z * x) (hc 1)

def scalarEnd {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A) (a : A) : ProbeEnd s where
  app X := TypeCat.ofHom (match X with
    | .single => fun x => a*x
    | .target => fun x => a*x
    | .pair => fun x => (a*x.1,a*x.2))
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro x
    change Arrow m X Y at f
    change values A X at x
    cases f <;> try rfl
    · exact (mul_assoc _ _ _).symm
    · exact mul_add _ _ _

lemma bijective {A : Type} [CommRing A] {m : ℕ} (s : Fin m → A)
    (hs : Algebra.adjoin ℤ (Set.range s) = ⊤) : Function.Bijective (@endAtOne A _ m s) := by
  have hc (η : ProbeEnd s) (x : A) : η.app .single x = η.app .target x :=
    (nat_apply η Arrow.copy x).symm
  constructor
  · intro η θ h
    apply NatTrans.ext
    funext X
    apply ConcreteCategory.hom_ext
    intro x
    cases X with
    | single => rw [hc, hc, determined hs, determined hs, h]
    | target => rw [determined hs, determined hs, h]
    | pair =>
      apply Prod.ext
      · have e₁ : (η.app .pair x).1 = η.app .target x.1 := (nat_apply η Arrow.first x).symm
        have e₂ : (θ.app .pair x).1 = θ.app .target x.1 := (nat_apply θ Arrow.first x).symm
        rw [e₁, e₂, determined hs, determined hs, h]
      · have e₁ : (η.app .pair x).2 = η.app .target x.2 := (nat_apply η Arrow.second x).symm
        have e₂ : (θ.app .pair x).2 = θ.app .target x.2 := (nat_apply θ Arrow.second x).symm
        rw [e₁, e₂, determined hs, determined hs, h]
  · intro a
    refine ⟨scalarEnd s a, ?_⟩
    change a * 1 = a
    exact mul_one a

end OMA.P_mo_321336

open OMA.P_mo_321336

theorem OMA.solution : type_of% @OMA.S_mo_321336.main := by
  classical
  haveI : Uncountable (ℕ → Bool) := by
    rw [uncountable_iff_forall_not_surjective]
    intro f hf
    obtain ⟨n, hn⟩ := hf (fun n => !(f n n))
    have h := congrFun hn n
    change f n n = !(f n n) at h
    cases hh : f n n <;> rw [hh] at h <;> contradiction
  refine ⟨embed_injective.uncountable, ?_, finiteArrow, ?_⟩
  · intro ι D τ x hx
    exact (liftOperation D τ ⟨x,hx⟩).property
  · intro A inst m s hs
    exact bijective s hs
