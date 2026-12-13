import OMAStatements.S_mo_352276
import Mathlib.RingTheory.Finiteness.Ideal

open OMA.S_mo_352276

namespace OMA.P_mo_352276

variable {R B A : Type*} [CommRing R] [CommRing B] [CommRing A]
  [Algebra R B] [Algebra R A]

theorem primes_iff {I : Ideal B} (φ : B →ₐ[R] A) :
    (∀ p : Ideal A, p.IsPrime → I ≤ p.comap φ.toRingHom) ↔
      I ≤ (nilradical A).comap φ.toRingHom := by
  constructor
  · intro h x hx
    exact mem_nilradical.mpr (nilpotent_iff_mem_prime.mpr fun p hp => h p hp hx)
  · intro h p hp x hx
    exact (nilpotent_iff_mem_prime.mp (mem_nilradical.mp (h hx))) p hp

theorem pow_le_ker_of_nilpotent {I : Ideal B} {J : Ideal A}
    (φ : B →ₐ[R] A) (h : I ≤ J.comap φ.toRingHom) {n : ℕ} (hn : J ^ n = 0) :
    I ^ n ≤ RingHom.ker φ.toRingHom := by
  apply (Ideal.map_le_iff_le_comap (f := φ.toRingHom)).mp
  rw [Ideal.map_pow, ← Ideal.zero_eq_bot, ← hn]
  exact Ideal.pow_right_mono ((Ideal.map_le_iff_le_comap (f := φ.toRingHom)).mpr h) n

theorem pointEquiv (ε : B →ₐ[R] R)
    (hfin : (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A)) :
    ∃ e : FormalCompPt R B ε A ≃ SetTheoreticPt R B ε A,
      ∀ n ψ, (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
        ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))) := by
  let I := RingHom.ker ε.toRingHom
  let stage (x : InfinitesimalPt R B ε A) : B →ₐ[R] A :=
    x.2.comp (Ideal.Quotient.mkₐ R (I ^ (x.1 + 1)))
  have hstage (x : InfinitesimalPt R B ε A) :
      I ≤ (nilradical A).comap (stage x).toRingHom := by
    intro b hb
    apply mem_nilradical.mpr
    refine ⟨x.1 + 1, ?_⟩
    rw [← (stage x).map_pow]
    change x.2 (Ideal.Quotient.mk (I ^ (x.1 + 1)) (b ^ (x.1 + 1))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hb _), map_zero]
  let toPt : FormalCompPt R B ε A → SetTheoreticPt R B ε A :=
    Quotient.lift (fun x => ⟨stage x, (primes_iff _).mpr (hstage x)⟩)
      (fun _ _ h => Subtype.ext h)
  have hinj : Function.Injective toPt := by
    intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro h
        exact Quotient.sound (congrArg Subtype.val h)
  have hsurj : Function.Surjective toPt := by
    intro φ
    have hφ := (primes_iff φ.1).mp φ.2
    have hpow : ∃ n : ℕ, I ^ n ≤ RingHom.ker φ.1.toRingHom := by
      rcases hfin with hfg | ⟨n, hn⟩
      · apply Ideal.exists_pow_le_of_le_radical_of_fg _ hfg
        intro x hx
        obtain ⟨n, hn⟩ := mem_nilradical.mp (hφ hx)
        exact ⟨n, RingHom.mem_ker.mpr (by rw [map_pow]; exact hn)⟩
      · exact ⟨n, pow_le_ker_of_nilpotent φ.1 hφ hn⟩
    obtain ⟨n, hn⟩ := hpow
    have hz : ∀ b ∈ I ^ (n + 1), φ.1 b = 0 :=
      fun b hb => RingHom.mem_ker.mp (hn (Ideal.pow_le_pow_right (Nat.le_succ n) hb))
    refine ⟨Quotient.mk _ ⟨n, Ideal.Quotient.liftₐ _ φ.1 hz⟩, Subtype.ext ?_⟩
    exact Ideal.Quotient.liftₐ_comp _ _ _
  exact ⟨Equiv.ofBijective toPt ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

end OMA.P_mo_352276

open OMA.P_mo_352276

theorem OMA.solution : type_of% @OMA.S_mo_352276.main := by
  intro R B _ _ _ ε
  refine ⟨fun φ => primes_iff φ, fun h => pointEquiv ε h, ?_, ?_, ?_⟩
  · intro A A' _ _ _ _ f φ p hp x hx
    obtain ⟨n, hn⟩ := mem_nilradical.mp ((primes_iff φ.1).mp φ.2 hx)
    change φ.1 x ^ n = 0 at hn
    have h : IsNilpotent (f (φ.1 x)) := by
      refine ⟨n, ?_⟩
      simpa only [map_pow, map_zero] using congrArg f hn
    exact (nilpotent_iff_mem_prime.mp h) p hp
  · intro A _ _ J φ
    constructor
    · intro h x hx
      have hv := DFunLike.congr_fun h x
      change Ideal.Quotient.mk J (φ x) =
        Ideal.Quotient.mk J (algebraMap R A (ε x)) at hv
      have hx0 : ε x = 0 := RingHom.mem_ker.mp hx
      rw [hx0, map_zero, map_zero] at hv
      change φ x ∈ J
      exact Ideal.Quotient.eq_zero_iff_mem.mp hv
    · intro h
      ext x
      change Ideal.Quotient.mk J (φ x) =
        Ideal.Quotient.mk J (algebraMap R A (ε x))
      apply Ideal.Quotient.eq.mpr
      have hx : x - algebraMap R B (ε x) ∈ RingHom.ker ε.toRingHom := by
        apply RingHom.mem_ker.mpr
        change ε (x - algebraMap R B (ε x)) = 0
        rw [map_sub, ε.commutes, Algebra.algebraMap_self_apply, sub_self]
      have hh : φ (x - algebraMap R B (ε x)) ∈ J := h hx
      rwa [map_sub, φ.commutes] at hh
  · intro A _ _ J hnil hle
    obtain ⟨n, hn⟩ := hnil
    have hJ : J ≤ nilradical A := by
      intro x hx
      apply mem_nilradical.mpr
      refine ⟨n, ?_⟩
      have hm := Ideal.pow_mem_pow hx n
      rw [hn] at hm
      exact hm
    have heq := le_antisymm hJ hle
    subst J
    obtain ⟨e, he⟩ := pointEquiv (A := A) ε (Or.inr ⟨n, hn⟩)
    let e' : SetTheoreticPt R B ε A ≃
        {φ : B →ₐ[R] A // RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom} :=
      { toFun := fun φ => ⟨φ.1, (primes_iff φ.1).mp φ.2⟩
        invFun := fun φ => ⟨φ.1, (primes_iff φ.1).mpr φ.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ⟨e.trans e', he⟩
