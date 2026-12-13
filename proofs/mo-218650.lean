import OMAStatements.S_mo_218650
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Vector

open OMA.S_mo_218650

namespace OMA.P_mo_218650

theorem finiteBoundedWords (r m : ℕ) : Finite {w : Word r // w.length ≤ m} := by
  let encode (w : {w : Word r // w.length ≤ m}) :
      Σ n : Fin (m + 1), List.Vector (Sym r) n.val :=
    ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, ⟨w.val, rfl⟩⟩
  apply Finite.of_injective encode
  intro a b h
  exact Subtype.ext (congrArg (fun v => v.2.toList) h)

theorem finitePresentations (r m : ℕ) : Finite (DehnPres r m) := by
  classical
  let Bounded := {w : Word r // w.length ≤ m}
  letI : Finite Bounded := finiteBoundedWords r m
  let Valid := {p : Word r × Word r // p.1.length + p.2.length ≤ m}
  let encodeRule (p : Valid) : Bounded × Bounded := by
    have h := p.property
    change p.val.1.length + p.val.2.length ≤ m at h
    exact (⟨p.val.1, by omega⟩, ⟨p.val.2, by omega⟩)
  letI : Finite Valid := Finite.of_injective encodeRule (by
    intro a b h
    exact Subtype.ext (congrArg (fun v => (v.1.val, v.2.val)) h))
  letI := Fintype.ofFinite Valid
  let encode (P : DehnPres r m) : Finset Valid :=
    P.rules.subtype (fun p => p.1.length + p.2.length ≤ m)
  apply Finite.of_injective encode
  intro a b h
  have hr : a.rules = b.rules := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      let q : Valid := ⟨p, (a.valid p hp).2⟩
      have hq : q ∈ encode a := Finset.mem_subtype.mpr hp
      rw [h] at hq
      exact Finset.mem_subtype.mp hq
    · intro hp
      let q : Valid := ⟨p, (b.valid p hp).2⟩
      have hq : q ∈ encode b := Finset.mem_subtype.mpr hp
      rw [← h] at hq
      exact Finset.mem_subtype.mp hq
  cases a
  cases b
  cases hr
  rfl

theorem stepShortens {r m : ℕ} {P : DehnPres r m} {u v : Word r}
    (h : DehnStep P u v) : v.length < u.length := by
  obtain ⟨pre, suf, p, hp, rfl, rfl⟩ := h
  have hlen := (P.valid p hp).1
  simp only [List.length_append]
  omega

end OMA.P_mo_218650

theorem OMA.solution : type_of% @OMA.S_mo_218650.main := by
  constructor
  · intro r m
    letI := OMA.P_mo_218650.finitePresentations r m
    exact ⟨inferInstance, fun δ => Finite.exists_le δ⟩
  · intro r m P k w₁ w₂ h
    induction h with
    | refl => simp
    | step hs _ ih =>
      have hlen := OMA.P_mo_218650.stepShortens hs
      omega
