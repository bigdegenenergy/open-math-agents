import OMAStatements.S_mo_263037
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

open OMA.S_mo_263037 Matrix

namespace OMA.P_mo_263037

variable {k : Type} [Field k] {c : k}

def b (c : k) (x y : Fin 5 → k) : k :=
  x 0 * y 4 + x 1 * y 3 + x 2 * (c * y 2) + x 3 * y 1 + x 4 * y 0

lemma jc (x : Fin 5 → k) (i : Fin 5) :
    (formJ k c *ᵥ x) i = (![x 4, x 3, c * x 2, x 1, x 0] : Fin 5 → k) i := by
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change formJ k c i 0 * x 0 + (formJ k c i 1 * x 1 + (formJ k c i 2 * x 2 +
    (formJ k c i 3 * x 3 + formJ k c i 4 * x 4))) = _
  fin_cases i <;> simp (disch := decide) [formJ]

lemma bb (x y : Fin 5 → k) : bilin c x y = b c x y := by
  simp [bilin, dotProduct, jc, Fin.sum_univ_succ, b, add_assoc]

lemma bs (x y : Fin 5 → k) : b c x y = b c y x := by unfold b; ring

def d (i : Fin 5) : Fin 5 → k := fun j => if i.val + j.val = 4 then 1 else 0

lemma bd (x : Fin 5 → k) (i : Fin 5) (hi : i ≠ 2) : b c x (d i) = x i := by
  fin_cases i <;> norm_num [b, d, Fin.ext_iff] at * <;> rfl

lemma dual (h2 : (2 : k) ≠ 0) (hc : c ≠ 0) (u z : Fin 5 → k)
    (un : u ≠ 0) (u2 : u 2 = 0) (uu : b c u u = 0) (zz : b c z z = 0)
    (uz : b c u z = 0) (zn : ∀ t : k, z ≠ t • u) :
    ∃ v : Fin 5 → k, v 2 = 0 ∧ b c u v = 1 ∧ b c z v = 0 ∧ b c v v = 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact un (funext h)
  have i2 : i ≠ 2 := by rintro rfl; exact hi u2
  let t := z i / u i
  have ti : t * u i = z i := by dsimp [t]; field_simp
  obtain ⟨j, j2, hj⟩ : ∃ j, j ≠ 2 ∧ z j - t * u j ≠ 0 := by
    by_contra! h
    have hz (j : Fin 5) (hj : j ≠ 2) : z j = t * u j := sub_eq_zero.mp (h j hj)
    have hz2 : z 2 = 0 := by
      have hprod : c * (z 2 * z 2) = 0 := by
        simp only [b, hz 0 (by decide), hz 1 (by decide), hz 3 (by decide),
          hz 4 (by decide)] at zz
        unfold b at uu
        rw [u2] at uu
        linear_combination zz - t^2 * uu
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hc)).elim id id
    apply zn t
    funext j
    by_cases h' : j = 2
    · subst j; simp [hz2, u2]
    · exact hz j h'
  let p : Fin 5 → k := d i - (z i / (z j - t * u j)) • (d j - (u j / u i) • d i)
  have bp (x : Fin 5 → k) : b c x p =
      x i - z i / (z j - t * u j) * (x j - u j / u i * x i) := by
    rw [← bd (c := c) x i i2, ← bd (c := c) x j j2]
    simp [p, b, Pi.sub_apply]; ring
  let w := (u i)⁻¹ • p
  have bw (x : Fin 5 → k) : b c x w = (u i)⁻¹ * b c x p := by
    simp [w, b]; ring
  have uw : b c u w = 1 := by rw [bw, bp]; field_simp; ring
  have zw : b c z w = 0 := by
    rw [bw, bp, ← ti]
    field_simp
    dsimp [t]
    ring
  have w2 : w 2 = 0 := by
    have h (l : Fin 5) (hl : l ≠ 2) : (d l : Fin 5 → k) 2 = 0 := by
      fin_cases l <;> norm_num [d, Fin.ext_iff] at *
    simp [w, p, h i i2, h j j2]
  refine ⟨w - (b c w w / 2) • u, by simp [w2, u2], ?_, ?_, ?_⟩
  · generalize b c w w / 2 = r
    unfold b at uw uu ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination uw - r * uu
  · generalize b c w w / 2 = r
    rw [bs u z] at uz
    unfold b at zw uz ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination zw - r * uz
  · have wu := (bs (c := c) w u).trans uw
    have ht : 2 * (b c w w / 2) = b c w w := by field_simp
    generalize b c w w / 2 = t' at ht ⊢
    unfold b at ht uw wu uu ⊢
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -ht - t' * uw - t' * wu + t'^2 * uu

lemma scale (u v z : Fin 5 → k) (u2 : u 2 = 0) (v2 : v 2 = 0)
    (uu : b c u u = 0) (vv : b c v v = 0) (uv : b c u v = 1)
    (uz : b c u z = 0) (zv : b c z v = 0) (a : kˣ) :
    ∃ g : SO5 k c, inSO4 g ∧ g.mat *ᵥ u = (a : k) • u ∧ g.mat *ᵥ z = z := by
  let s := (a : k) - 1
  let t := (↑a⁻¹ : k) - 1
  have ast : (a : k) * (↑a⁻¹ : k) = 1 := by simp
  have st : s + t + s * t = 0 := by dsimp [s, t]; linear_combination ast
  have vu : b c v u = 1 := (bs v u).trans uv
  let A : Matrix (Fin 5) (Fin 2) k := of fun i => ![s * u i, t * v i]
  let B : Matrix (Fin 2) (Fin 5) k :=
    of ![formJ k c *ᵥ v, formJ k c *ᵥ u]
  let M := 1 + A * B
  have bx (x : Fin 5 → k) (i : Fin 2) :
      (B *ᵥ x) i = (![b c v x, b c u x] : Fin 2 → k) i := by
    fin_cases i
    · change (formJ k c *ᵥ v) ⬝ᵥ x = b c v x
      exact (dotProduct_comm _ _).trans ((bb x v).trans (bs x v))
    · change (formJ k c *ᵥ u) ⬝ᵥ x = b c u x
      exact (dotProduct_comm _ _).trans ((bb x u).trans (bs x u))
  have mx (x : Fin 5 → k) (i : Fin 5) :
      (M *ᵥ x) i = x i + s * u i * b c v x + t * v i * b c u x := by
    rw [show M = 1 + A * B from rfl, add_mulVec, one_mulVec, ← mulVec_mulVec]
    change x i + (∑ j : Fin 2, A i j * (B *ᵥ x) j) = _
    simp [Fin.sum_univ_two, A, bx, add_assoc]
  have detM : M.det = 1 := by
    have ba (i j : Fin 2) : (B * A) i j =
        if j = 0 then s * (B *ᵥ u) i else t * (B *ᵥ v) i := by
      fin_cases j <;>
        simp [A, Matrix.mul_apply, mulVec, dotProduct, Finset.mul_sum] <;>
        apply Finset.sum_congr rfl <;> intros <;> ring
    rw [show M = 1 + A * B from rfl, det_one_add_mul_comm, det_fin_two]
    simp [ba, bx, uu, vv, uv, vu, s, t]
  have ort (x y : Fin 5 → k) : bilin c (M *ᵥ x) (M *ᵥ y) = bilin c x y := by
    rw [bb, bb]
    have h (x y : Fin 5 → k) :
        b c (M *ᵥ x) y = b c x y + s * b c v x * b c u y + t * b c u x * b c v y := by
      conv_lhs => unfold b; simp only [mx]
      generalize b c v x = p
      generalize b c u x = q
      unfold b
      ring
    rw [h, bs x (M *ᵥ y), bs u (M *ᵥ y), bs v (M *ᵥ y), h, h, h,
      uu, vv, vu, uv, bs y x, bs y u, bs y v]
    linear_combination (b c v x * b c u y + b c u x * b c v y) * st
  have orth : M.transpose * formJ k c * M = formJ k c := by
    ext i j
    have h : Pi.single i 1 ⬝ᵥ (M.transpose * formJ k c * M) *ᵥ Pi.single j 1 =
        Pi.single i 1 ⬝ᵥ formJ k c *ᵥ Pi.single j 1 := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
        transpose_transpose]
      exact ort (Pi.single i 1) (Pi.single j 1)
    simpa [mulVec_single_one] using h
  refine ⟨⟨M, orth, detM⟩, ?_, ?_, ?_⟩
  · unfold inSO4
    change M *ᵥ anisoVec k = anisoVec k
    ext i
    rw [mx]
    simp [b, anisoVec, u2, v2]
  · ext i
    rw [mx, vu, uu]
    simp [s]
    ring
  · ext i
    rw [mx, ← bs z v, zv, uz]
    simp

lemma torus (h2 : (2 : k) ≠ 0) (hc : c ≠ 0) (F : IsotropicFlag k c) :
    (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g a 1) ∨
    (∀ a : kˣ, ∃ g : SO5 k c, inSO4 g ∧ stabilizesFlag F g 1 a) := by
  have ee : b c F.e1 F.e1 = 0 := (bb _ _).symm.trans F.iso1
  have ff : b c F.e2 F.e2 = 0 := (bb _ _).symm.trans F.iso2
  have ef : b c F.e1 F.e2 = 0 := (bb _ _).symm.trans F.ortho12
  by_cases h : F.e1 2 = 0
  · left
    have hn : F.e1 ≠ 0 := by
      intro he
      exact one_ne_zero (F.indep 1 0 (by simp [he])).1
    have hz (t : k) : F.e2 ≠ t • F.e1 := by
      intro he
      exact one_ne_zero (F.indep (-t) 1 (by rw [he]; simp)).2
    obtain ⟨v, v2, uv, zv, vv⟩ := dual h2 hc F.e1 F.e2 hn h ee ff ef hz
    intro a
    obtain ⟨g, hg, h1, h2'⟩ := scale F.e1 v F.e2 h v2 ee vv uv ef zv a
    exact ⟨g, hg, h1, 0, by simpa using h2'⟩
  · right
    let t := F.e2 2 / F.e1 2
    let u := F.e2 - t • F.e1
    have eqp : F.e2 = u + t • F.e1 := by simp [u]
    have u2 : u 2 = 0 := by simp [u, t, div_mul_cancel₀ _ h]
    have un : u ≠ 0 := by
      intro hu
      exact one_ne_zero (F.indep (-t) 1 (by simpa [u, sub_eq_add_neg, add_comm] using hu)).2
    have ue : b c u F.e1 = 0 := by
      rw [bs (c := c) F.e1 F.e2] at ef
      unfold b at ee ef ⊢
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ef - t * ee
    have uu : b c u u = 0 := by
      have fe := (bs (c := c) F.e2 F.e1).trans ef
      unfold b at ff fe ef ee ⊢
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination ff - t * fe - t * ef + t^2 * ee
    have zn (r : k) : F.e1 ≠ r • u := by
      intro he
      exact h (by simpa [u2] using congrFun he 2)
    obtain ⟨v, v2, uv, zv, vv⟩ := dual h2 hc u F.e1 un u2 uu ee ue zn
    intro a
    obtain ⟨g, hg, h1, h2'⟩ := scale u v F.e1 u2 v2 uu vv uv ue zv a
    refine ⟨g, hg, by simpa using h2', t - (a : k) * t, ?_⟩
    rw [eqp, mulVec_add, mulVec_smul, h1, h2']
    ext i
    simp
    ring

lemma obst {E : Type} [Field E] (h2 : (2 : k) ≠ 0) (hc : c ≠ 0)
    (F : IsotropicFlag k c) (f g d e : kˣ →* Eˣ) (h : OrbitDistinguished F f g d e) :
    f = d ∨ g = e := by
  rcases torus h2 hc F with H | H
  · left; apply MonoidHom.ext; intro a
    obtain ⟨x, hx, hl⟩ := H a
    simpa only [map_one, mul_one] using h x a 1 hx hl
  · right; apply MonoidHom.ext; intro a
    obtain ⟨x, hx, hl⟩ := H a
    simpa only [map_one, one_mul] using h x 1 a hx hl

end OMA.P_mo_263037

open OMA.P_mo_263037

theorem OMA.solution : type_of% @OMA.S_mo_263037.main := by
  refine ⟨fun _ _ h2 _ hc => torus h2 hc, fun _ _ _ _ h2 _ hc => obst h2 hc, ?_, ?_⟩
  · intro H E V _ _ _ act m fil hl f hf
    have h (r : Fin (m + 1)) : ∀ x ∈ fil.step r, f x = 0 := by
      induction r using Fin.induction with
      | zero => simp [fil.bot_eq]
      | succ i ih => exact hl i f hf ih
    ext x
    exact h (Fin.last m) x (by rw [fil.top_eq]; trivial)
  · classical
    intro k E _ _ _ h2 c hc v m F d e bad
    let q (n : ℕ) : Eˣ := Units.mk0 (↑(n + 1) : E) (by exact_mod_cast Nat.succ_ne_zero n)
    let : Infinite Eˣ := Infinite.of_injective q (by
      intro i j h
      have h' := congrArg (fun a : Eˣ => (a : E)) h
      change (↑(i + 1) : E) = ↑(j + 1) at h'
      exact Nat.succ.inj (Nat.cast_injective h'))
    obtain ⟨p, hp⟩ := v.surj 1
    let D := Finset.univ.image fun r => d r p
    let T := Finset.univ.image fun r => e r p
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad ∪ D)
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
      (bad ∪ T ∪ bad.image (fun a => s⁻¹ * a) ∪ bad.image (fun a => a⁻¹ * s))
    simp only [Finset.mem_union, not_or] at hs ht
    refine ⟨s, t, hs.1, ht.1.1.1, ?_, ?_, ?_⟩
    · intro hb
      exact ht.1.2 (Finset.mem_image.mpr ⟨s * t, hb, by simp [mul_assoc]⟩)
    · intro hb
      exact ht.2 (Finset.mem_image.mpr ⟨s * t⁻¹, hb, by simp⟩)
    · intro r hr
      rcases obst h2 hc (F r) _ _ _ _ hr with h | h
      · apply hs.2
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by
          simpa [unramChar, hp] using (DFunLike.congr_fun h p).symm⟩
      · apply ht.1.1.2
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, by
          simpa [unramChar, hp] using (DFunLike.congr_fun h p).symm⟩
