import OMAStatements.S_mo_369019
import Mathlib.Tactic

open OMA.S_mo_369019

theorem OMA.solution : type_of% @OMA.S_mo_369019.main := by
  rintro ⟨f, hf⟩
  have hmap : ∀ i, f.simpleMap i = orbitBijection i := by
    intro i
    have hm : f.simpleMap i ∈ starOrbit (f.simpleMap i) := by simp [starOrbit]
    rw [hf i] at hm
    simpa [starOrbit] using hm
  have h0 : f.simpleMap 0 = 1 := by
    rw [hmap]
    decide
  have h2 : f.simpleMap 2 = 2 := by
    rw [hmap]
    decide
  have h := f.map_pairing (root (simple 0)) (coroot (simple 2))
  rw [f.map_root, f.map_coroot, f.map_simple, f.map_simple, h0, h2] at h
  have hx : pairing (root (simple 1)) (coroot (simple 2)) = -1 := by decide
  have hy : pairing (root (simple 0)) (coroot (simple 2)) = 0 := by decide
  rw [hx, hy] at h
  omega
