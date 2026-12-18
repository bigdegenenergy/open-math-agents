import OMAStatements.S_mse_2076778

open OMA.S_mse_2076778

namespace OMA.P_mse_2076778

lemma cell_residue (r : Fin 5) :
    ((cell r).1 - 2 * (cell r).2) % 5 = (r.val : ℤ) := by
  fin_cases r <;> decide

lemma place_residue (r : Fin 5) (i j : ℤ) :
    ((place r i j).1 - 2 * (place r i j).2) % 5 = (r.val : ℤ) := by
  change ((cell r).1 + 2 * i - j - 2 * ((cell r).2 + i + 2 * j)) % 5 = _
  rw [show (cell r).1 + 2 * i - j - 2 * ((cell r).2 + i + 2 * j) =
      ((cell r).1 - 2 * (cell r).2) + (-j) * 5 by ring,
    Int.add_mul_emod_self_right, cell_residue]

end OMA.P_mse_2076778

open OMA.P_mse_2076778

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  let t := x - 2 * y
  let r : Fin 5 := ⟨(t % 5).toNat, by omega⟩
  have hr : (r.val : ℤ) = t % 5 := by
    change ((t % 5).toNat : ℤ) = t % 5
    omega
  let d := (cell r).1 - 2 * (cell r).2
  let j := d / 5 - t / 5
  let i := y - (cell r).2 - 2 * j
  have hd : d % 5 = t % 5 := (cell_residue r).trans hr
  have hp : place r i j = (x, y) := by
    change ((cell r).1 + 2 * i - j, (cell r).2 + i + 2 * j) = (x, y)
    congr 1 <;> dsimp [i, j, d, t] at * <;> omega
  refine ⟨(r, i, j), hp, ?_⟩
  rintro ⟨s, k, l⟩ h
  change place s k l = (x, y) at h
  have hs := place_residue s k l
  rw [h] at hs
  have hsr : s = r := by
    apply Fin.ext
    change t % 5 = (s.val : ℤ) at hs
    omega
  subst s
  have hx := congrArg Prod.fst (h.trans hp.symm)
  have hy := congrArg Prod.snd (h.trans hp.symm)
  change (cell r).1 + 2 * k - l = (cell r).1 + 2 * i - j at hx
  change (cell r).2 + k + 2 * l = (cell r).2 + i + 2 * j at hy
  have hk : k = i := by omega
  have hl : l = j := by omega
  simp [hk, hl]
