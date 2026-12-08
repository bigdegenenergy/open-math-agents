import OMAStatements.S_mo_79528

open OMA.S_mo_79528

namespace OMA.P_mo_79528

def shift : Equiv.Perm (ℤ × FreeGroup ℤ) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def mark : Equiv.Perm (ℤ × FreeGroup ℤ) where
  toFun p := (p.1, FreeGroup.of p.1 * p.2)
  invFun p := (p.1, (FreeGroup.of p.1)⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem shift_pow (n : ℕ) (i : ℤ) (w : FreeGroup ℤ) :
    (shift ^ n) (i,w) = (i + (n : ℤ), w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change (i + (n : ℤ) + 1, w) = (i + ((n+1 : ℕ) : ℤ), w)
    push_cast
    rw [add_assoc]

theorem shift_back (n : ℕ) (i : ℤ) (w : FreeGroup ℤ) :
    (shift ^ n)⁻¹ (i + (n : ℤ),w) = (i,w) := by
  rw [← shift_pow n i w]
  exact (shift ^ n).symm_apply_apply (i,w)

def action (x : FreeGroup ℕ) : Equiv.Perm (ℤ × FreeGroup ℤ) where
  toFun p := (p.1, FreeGroup.map (fun j : ℕ => p.1 + (j : ℤ)) x * p.2)
  invFun p := (p.1, (FreeGroup.map (fun j : ℕ => p.1 + (j : ℤ)) x)⁻¹ * p.2)
  left_inv p := by simp
  right_inv p := by simp

def actionHom : FreeGroup ℕ →* Equiv.Perm (ℤ × FreeGroup ℤ) where
  toFun := action
  map_one' := by
    apply Equiv.ext
    intro p
    change (p.1, FreeGroup.map (fun j : ℕ => p.1 + (j : ℤ)) 1 * p.2) = p
    simp
  map_mul' x y := by
    apply Equiv.ext
    intro p
    change (p.1, FreeGroup.map (fun j : ℕ => p.1 + (j : ℤ)) (x*y) * p.2) =
      (p.1, FreeGroup.map (fun j : ℕ => p.1 + (j : ℤ)) x *
        (FreeGroup.map (fun j : ℕ => p.1 + (j : ℤ)) y * p.2))
    simp [mul_assoc]

theorem action_inj : Function.Injective actionHom := by
  intro x y h
  have h' := congrArg (fun e : Equiv.Perm (ℤ × FreeGroup ℤ) => (e (0,1)).2) h
  change FreeGroup.map (fun j : ℕ => 0 + (j : ℤ)) x * 1 =
    FreeGroup.map (fun j : ℕ => 0 + (j : ℤ)) y * 1 at h'
  simp only [zero_add, mul_one] at h'
  exact FreeGroup.map_injective Int.ofNat_injective h'

def embed : FreeGroup ℕ →* FreeGroup (Fin 2) :=
  FreeGroup.lift fun n =>
    (FreeGroup.of (0 : Fin 2) ^ n)⁻¹ * FreeGroup.of (1 : Fin 2) *
      FreeGroup.of (0 : Fin 2) ^ n

def model : FreeGroup (Fin 2) →* Equiv.Perm (ℤ × FreeGroup ℤ) :=
  FreeGroup.lift fun i => if i = 0 then shift else mark

theorem model_embed : model.comp embed = actionHom := by
  apply FreeGroup.ext_hom
  intro n
  have h0 : model (FreeGroup.of 0) = shift := by simp [model]
  have h1 : model (FreeGroup.of 1) = mark := by simp [model]
  simp only [MonoidHom.comp_apply, embed, FreeGroup.lift_apply_of, map_mul, map_inv, map_pow, h0, h1]
  apply Equiv.ext
  rintro ⟨i,w⟩
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, shift_pow]
  change (shift ^ n)⁻¹ (mark (i + (n : ℤ), w)) = action (FreeGroup.of n) (i,w)
  change (shift ^ n)⁻¹ (i + (n : ℤ), FreeGroup.of (i + (n : ℤ)) * w) =
    (i, FreeGroup.map (fun j : ℕ => i + (j : ℤ)) (FreeGroup.of n) * w)
  rw [shift_back, FreeGroup.map.of]

theorem embed_inj : Function.Injective embed := by
  intro x y h
  apply action_inj
  rw [← model_embed]
  exact congrArg model h

end OMA.P_mo_79528

open OMA.P_mo_79528

theorem OMA.solution : type_of% @OMA.S_mo_79528.main := by
  refine ⟨⟨embed, embed_inj⟩, fun n => ?_⟩
  exact ⟨embed.comp (FreeGroup.map (fun i : Fin n => i.val)),
    embed_inj.comp (FreeGroup.map_injective Fin.val_injective)⟩
