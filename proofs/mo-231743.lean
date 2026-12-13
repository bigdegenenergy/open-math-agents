import OMAStatements.S_mo_231743
import Mathlib.LinearAlgebra.Pi

open OMA.S_mo_231743

theorem OMA.solution : type_of% @OMA.S_mo_231743.main := by
  intro k V G _ _ _ _ ρ hone hscalar hfixed m T hbase hperm
  have vanishes (x : Fin m → V) (i : Fin m) (hi : x i = 0) : T x i = 0 := by
    apply hfixed
    intro g
    let a : Fin m → G := fun j => if j = i then g else 1
    have hax : (fun j => ρ (a j) (x j)) = x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simpa [a, hj] using hone (x j)
    have h := hbase a x i
    rw [hax] at h
    simpa [a] using h.symm
  let S (i : Fin m) : V →ₗ[k] V :=
    (LinearMap.proj i).comp (T.comp (LinearMap.single k (fun _ : Fin m => V) i))
  have coord (x : Fin m → V) (i : Fin m) : T x i = S i (x i) := by
    have h := vanishes (x - Pi.single i (x i)) i (by simp)
    rw [T.map_sub] at h
    exact sub_eq_zero.mp h
  have commute (i : Fin m) (g : G) : (S i).comp (ρ g) = (ρ g).comp (S i) := by
    apply LinearMap.ext
    intro v
    change T (Pi.single i (ρ g v)) i = ρ g (T (Pi.single i v) i)
    have h : (fun j => ρ g ((Pi.single i v : Fin m → V) j)) = Pi.single i (ρ g v) := by
      funext j
      exact LinearMap.apply_single (fun _ : Fin m => ρ g) i j v
    rw [← h]
    exact hbase (fun _ => g) (Pi.single i v) i
  by_cases hm : Nonempty (Fin m)
  · obtain ⟨i⟩ := hm
    obtain ⟨c, hc⟩ := hscalar (S i) (commute i)
    use c
    apply LinearMap.ext
    intro x
    funext j
    have h := hperm (Equiv.swap i j) (fun _ => x j) i
    have hs : S i (x j) = S j (x j) := by
      simpa only [Equiv.swap_apply_left, coord] using h
    rw [coord, ← hs, hc]
    rfl
  · use 0
    apply LinearMap.ext
    intro x
    funext i
    exact (hm ⟨i⟩).elim
