import OMAStatements.S_mo_429669

namespace OMA.R_mo_429669_R1

open OMA.S_mo_429669 (Rel IsAdmissible)

-- Credit: @bigdegenenergy

/-- For groups of order two in characteristic two the one-loop presentation
has the single monomial relation given by the square of its loop. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] (G : Type) [Group G] [Finite G],
    Nat.card G = 2 →
      Nonempty (MonoidAlgebra K G ≃ₐ[K] RingQuot
        (Rel K 1 {MonoidAlgebra.single ((FreeMonoid.of (0 : Fin 1)) ^ 2) 1}))

/-- The complementary cases of the coefficient problem. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (G : Type) [Group G] [Finite G],
    IsPGroup p G → Nat.card G ≠ 2 →
      ∃ (d : ℕ) (S : Set (MonoidAlgebra K (FreeMonoid (Fin d)))),
        (∀ s ∈ S, ∀ w : FreeMonoid (Fin d), s.coeff w = 0 ∨ s.coeff w = 1 ∨ s.coeff w = -1) ∧
          IsAdmissible K d S ∧ Nonempty (MonoidAlgebra K G ≃ₐ[K] RingQuot (Rel K d S))

section

private theorem word_power (w : FreeMonoid (Fin 1)) :
    w = (FreeMonoid.of (0 : Fin 1)) ^ w.length := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of i =>
    rw [Subsingleton.elim i (0 : Fin 1), FreeMonoid.length_of, pow_one]
  | mul a b ha hb =>
    rw [FreeMonoid.length_mul, pow_add, ← ha, ← hb]

private theorem short_presentation (K : Type) [Field K] :
    let S : Set (MonoidAlgebra K (FreeMonoid (Fin 1))) :=
      {MonoidAlgebra.single ((FreeMonoid.of (0 : Fin 1)) ^ 2) 1}
    (∀ s ∈ S, ∀ w : FreeMonoid (Fin 1), s.coeff w = 0 ∨ s.coeff w = 1 ∨ s.coeff w = -1) ∧
      IsAdmissible K 1 S := by
  classical
  dsimp only
  let x : FreeMonoid (Fin 1) := FreeMonoid.of 0
  have hx : (x ^ 2).length = 2 := by simp [x, pow_two, FreeMonoid.length_mul]
  refine ⟨?_, ?_, 2, ?_⟩
  · intro s hs w
    have h : s = MonoidAlgebra.single (x ^ 2) 1 := hs
    rw [h, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  · intro s hs w hw
    have h : s = MonoidAlgebra.single (x ^ 2) 1 := hs
    have hne : w ≠ x ^ 2 := fun e => by rw [e, hx] at hw; exact (Nat.lt_irrefl _ hw)
    rw [h, MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (Ne.symm hne)]
  · intro w hw
    let mk := RingQuot.mkAlgHom K (Rel K 1 {MonoidAlgebra.single (x ^ 2) 1})
    change mk (MonoidAlgebra.single w 1) = 0
    have hz : mk (MonoidAlgebra.single (x ^ 2) 1) = 0 := by
      rw [← map_zero mk]
      exact RingQuot.mkAlgHom_rel K (s := Rel K 1 {MonoidAlgebra.single (x ^ 2) 1}) ⟨rfl, rfl⟩
    have he : w = x ^ 2 * x ^ (w.length - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hw]
      exact word_power w
    have hs : MonoidAlgebra.single w (1 : K) =
        MonoidAlgebra.single (x ^ 2) 1 * MonoidAlgebra.single (x ^ (w.length - 2)) 1 := by
      simp only [MonoidAlgebra.single_mul_single, mul_one]
      exact congrArg (fun u => MonoidAlgebra.single u (1 : K)) he
    rw [hs, map_mul, hz, zero_mul]

private theorem two_elements {G : Type} [Group G] [Finite G] (hc : Nat.card G = 2) :
    ∃ g : G, g ≠ 1 ∧ ∀ y : G, y = 1 ∨ y = g := by
  classical
  let := Fintype.ofFinite G
  have hu : (Finset.univ : Finset G).card = 2 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hc]
  obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp hu
  have casesG (y : G) : y = a ∨ y = b := by
    have hm := Finset.mem_univ y
    rw [h] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases casesG 1 with ha | hb
  · exact ⟨b, fun e => hab (ha.symm.trans e.symm), fun y => (casesG y).imp (·.trans ha.symm) id⟩
  · exact ⟨a, fun e => hab (e.trans hb), fun y => (casesG y).symm.imp (·.trans hb.symm) id⟩

/-- The two inverse maps send the loop to `g - 1` and the nonidentity group
basis element to `1 + x`, respectively. -/
theorem order_two_case : H1 := by
  intro K _ _ G _ _ hc
  classical
  obtain ⟨g, hg, casesG⟩ := two_elements hc
  have hgg : g * g = 1 := by
    have hp : g ^ Nat.card G = 1 := pow_card_eq_one'
    simpa [hc, pow_two] using hp
  let x : FreeMonoid (Fin 1) := FreeMonoid.of 0
  let S : Set (MonoidAlgebra K (FreeMonoid (Fin 1))) := {MonoidAlgebra.single (x ^ 2) 1}
  let mk := RingQuot.mkAlgHom K (Rel K 1 S)
  let xA := MonoidAlgebra.of K (FreeMonoid (Fin 1)) x
  let q := mk xA
  let a := MonoidAlgebra.of K G g
  have ha : a * a = 1 := by
    dsimp only [a]
    rw [← map_mul, hgg, map_one]
  have twoK : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have twoB : (2 : MonoidAlgebra K G) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap K (MonoidAlgebra K G)) twoK
  have twoQ : (2 : RingQuot (Rel K 1 S)) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (algebraMap K (RingQuot (Rel K 1 S))) twoK
  have hsq : (a - 1) * (a - 1) = 0 := by
    calc
      _ = a * a - (2 : MonoidAlgebra K G) * a + 1 := by noncomm_ring
      _ = 0 := by rw [ha, twoB, zero_mul, sub_zero, one_add_one_eq_two, twoB]
  have hrel : mk (MonoidAlgebra.single (x ^ 2) 1) = 0 := by
    rw [← map_zero mk]
    exact RingQuot.mkAlgHom_rel K (s := Rel K 1 S) ⟨rfl, rfl⟩
  have hqq : q * q = 0 := by
    change mk (MonoidAlgebra.of K _ x) * mk (MonoidAlgebra.of K _ x) = 0
    rw [← map_mul, ← map_mul, ← pow_two]
    exact hrel
  have hqq1 : (1 + q) * (1 + q) = 1 := by
    calc
      _ = 1 + (2 : RingQuot (Rel K 1 S)) * q + q * q := by noncomm_ring
      _ = 1 := by rw [twoQ, zero_mul, hqq, add_zero, add_zero]
  let F := MonoidAlgebra.lift K (MonoidAlgebra K G) (FreeMonoid (Fin 1))
    (FreeMonoid.lift fun _ => a - 1)
  have hF : F xA = a - 1 := by simp [F, xA, x]
  have hcompat : ∀ ⦃u v⦄, Rel K 1 S u v → F u = F v := by
    rintro u v ⟨hu, rfl⟩
    have he : u = (MonoidAlgebra.of K (FreeMonoid (Fin 1))) (x ^ 2) := hu
    rw [he, map_pow]
    change F (xA ^ 2) = F 0
    rw [map_pow, hF, pow_two, hsq, map_zero]
  let D := RingQuot.liftAlgHom K ⟨F, hcompat⟩
  have hD (u) : D (mk u) = F u := RingQuot.liftAlgHom_mkAlgHom_apply K F hcompat u
  let T : G →* RingQuot (Rel K 1 S) :=
    { toFun := fun y => if y = 1 then 1 else 1 + q
      map_one' := if_pos rfl
      map_mul' := by
        intro u v
        rcases casesG u with rfl | rfl <;> rcases casesG v with rfl | rfl <;>
          simp [hg, hgg, hqq1] }
  let U := MonoidAlgebra.lift K (RingQuot (Rel K 1 S)) G T
  have hU : U a = 1 + q := by simp [U, a, T, hg]
  have h1 : D.comp U = AlgHom.id K (MonoidAlgebra K G) := by
    apply MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _)
    intro y
    change D (U (MonoidAlgebra.of K G y)) = MonoidAlgebra.of K G y
    rcases casesG y with rfl | rfl
    · simp only [map_one]
    · change D (U a) = a
      rw [hU, map_add, map_one]
      change 1 + D (mk xA) = a
      rw [hD, hF]
      abel
  have hUF : U.comp F = mk := by
    apply MonoidAlgebra.algHom_ext (single_one_left := Subsingleton.elim _ _)
    intro w
    change U (F (MonoidAlgebra.of K _ w)) = mk (MonoidAlgebra.of K _ w)
    conv_lhs => rw [word_power w]
    conv_rhs => rw [word_power w]
    simp only [map_pow]
    change (U (F xA)) ^ w.length = q ^ w.length
    rw [hF, map_sub, hU, map_one, add_comm 1 q, add_sub_cancel_right]
  have h2 : U.comp D = AlgHom.id K (RingQuot (Rel K 1 S)) := by
    apply AlgHom.ext
    intro z
    obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective K (Rel K 1 S) z
    change U (D (mk u)) = mk u
    rw [hD]
    exact DFunLike.congr_fun hUF u
  exact ⟨AlgEquiv.ofAlgHom U D h2 h1⟩

end

/-- Split off the order-two group, whose characteristic must be two. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_429669.main := by
  intro h1 h2 p hp K hK hchar G hG hfin hpg
  by_cases hc : Nat.card G = 2
  · obtain ⟨n, hn⟩ := hpg.exists_card_dvd_pow
    rw [hc] at hn
    have hp2 : p = 2 := by
      have hd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow hn
      exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.out).mp hd |>.symm
    subst p
    exact ⟨1, _, (short_presentation K).1, (short_presentation K).2, h1 K G hc⟩
  · exact h2 p K G hpg hc

end OMA.R_mo_429669_R1
