import OMAStatements.S_mo_231796

open OMA.S_mo_231796

namespace OMA.P_mo_231796

def truncate (J : Finset ℕ) (p : ℕ × Bool) : C J :=
  ⟨(p.1, if p.1 ∈ J then p.2 else false), fun h => by simp [h]⟩

def family (p : ℕ × Bool) : LimC := by
  refine ⟨fun J => truncate J p, ?_⟩
  intro J K h
  apply Subtype.ext
  by_cases hn : p.1 ∈ J
  · have hk := h hn
    simp [transition, truncate, hn, hk]
  · simp [transition, truncate, hn]

def base (x : LimC) : ℕ := (x.val ∅).val.1

theorem base_eq (x : LimC) (J : Finset ℕ) :
    (x.val J).val.1 = base x :=
  congrArg (fun y : C ∅ => y.val.1) (x.property (Finset.empty_subset J))

def evaluate (x : LimC) : ℕ × Bool :=
  (base x, (x.val {base x}).val.2)

theorem evaluate_family (p : ℕ × Bool) : evaluate (family p) = p := by
  change (p.1, if p.1 ∈ ({p.1} : Finset ℕ) then p.2 else false) = p
  simp

theorem family_evaluate (x : LimC) : family (evaluate x) = x := by
  apply Subtype.ext
  funext J
  let S : Finset ℕ := {base x}
  let K := J ∪ S
  have hJ : J ⊆ K := Finset.subset_union_left
  have hS : S ⊆ K := Finset.subset_union_right
  have hvalue := congrArg (fun y : C S => y.val.2) (x.property hS)
  change (if (x.val K).val.1 ∈ S then (x.val K).val.2 else false) =
    (x.val S).val.2 at hvalue
  have hmem : base x ∈ S := Finset.mem_singleton_self _
  have hbase := base_eq x K
  rw [hbase, if_pos hmem] at hvalue
  change truncate J (evaluate x) = x.val J
  rw [← x.property hJ]
  apply Subtype.ext
  change (base x, if base x ∈ J then (x.val S).val.2 else false) =
    ((x.val K).val.1, if (x.val K).val.1 ∈ J then (x.val K).val.2 else false)
  rw [hbase, hvalue]

end OMA.P_mo_231796

open OMA.P_mo_231796

theorem OMA.solution : type_of% @OMA.S_mo_231796.main := by
  refine ⟨⟨evaluate, family, family_evaluate, evaluate_family⟩, fun J x => base_eq x J, ?_⟩
  rintro ⟨J, f, _, hf⟩
  obtain ⟨n, hn⟩ := J.exists_notMem
  have heq : truncate J (n, false) = truncate J (n, true) := by
    apply Subtype.ext
    simp [truncate, hn]
  have hfalse := hf (family (n, false))
  have htrue := hf (family (n, true))
  change f (truncate J (n, false)) = evaluate (family (n, false)) at hfalse
  change f (truncate J (n, true)) = evaluate (family (n, true)) at htrue
  rw [evaluate_family, heq, htrue, evaluate_family] at hfalse
  exact Bool.noConfusion (congrArg Prod.snd hfalse)
