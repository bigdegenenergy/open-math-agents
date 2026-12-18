import OMAReductions.R_mo_401040_R1

/- Credit: @bigdegenenergy. -/

open OMA.S_mo_401040 (semiPoly)

private lemma h1_prod {G : Type} [CommGroup G] (x : G) (l : List G) :
    (l.map fun a => x * a).prod = l.prod * x ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, ih, pow_succ]
      ac_rfl

private lemma h1_normal {G : Type} [CommGroup G] (l : List G) (x : G) :
    semiPoly l x = l.prod * x ^ (l.length - 1) := by
  cases l with
  | nil => simp [semiPoly]
  | cons a l => simp [semiPoly, h1_prod, mul_assoc]

private lemma h1_common {α : Type} (d : α → ℕ) (L : List α)
    (h : ∀ l ∈ L, 0 < d l) : ∃ D : ℕ, 0 < D ∧ ∀ l ∈ L, d l ∣ D := by
  induction L with
  | nil => exact ⟨1, Nat.one_pos, by simp⟩
  | cons a L ih =>
      obtain ⟨D, hD, hd⟩ := ih (fun l hl => h l (List.mem_cons_of_mem a hl))
      refine ⟨d a * D, Nat.mul_pos (h a (by simp)) hD, ?_⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · exact ⟨D, rfl⟩
      · obtain ⟨k, hk⟩ := hd l hl
        exact ⟨d a * k, by rw [hk]; ac_rfl⟩

theorem OMA.solution : OMA.R_mo_401040_R1.H1 := by
  classical
  intro G _ hG
  obtain ⟨L, hlen, hcover⟩ := hG
  let d (l : List G) := l.length - 1
  obtain ⟨D, hD, hd⟩ := h1_common d L (by
    intro l hl
    have h := hlen l hl
    dsimp [d]
    omega)
  let H := (powMonoidHom (α := G) D).range
  -- The image of the D-th power map has at most one value for each polynomial.
  let S := L.toFinset.image (fun l => (l.prod)⁻¹ ^ (D / d l))
  have hsub : (H : Set G) ⊆ (S : Set G) := by
    rintro y ⟨x, rfl⟩
    obtain ⟨l, hl, he⟩ := hcover x
    have he' : x ^ d l = (l.prod)⁻¹ := by
      apply mul_left_cancel (a := l.prod)
      rw [mul_inv_cancel]
      exact (h1_normal l x).symm.trans he
    change x ^ D ∈ S
    apply Finset.mem_image.mpr
    refine ⟨l, by simpa using hl, ?_⟩
    calc
      (l.prod)⁻¹ ^ (D / d l) = (x ^ d l) ^ (D / d l) := by rw [he']
      _ = x ^ D := by rw [← pow_mul, Nat.mul_div_cancel' (hd l hl)]
  have : Finite H := ((Finset.finite_toSet S).subset hsub).to_subtype
  refine ⟨D * Nat.card H, Nat.mul_pos hD Nat.card_pos, fun x => ?_⟩
  let y : H := ⟨x ^ D, ⟨x, rfl⟩⟩
  have hy := congrArg H.subtype (pow_card_eq_one' (x := y))
  rw [map_pow, map_one] at hy
  rw [pow_mul]
  exact hy
