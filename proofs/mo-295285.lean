import OMAStatements.S_mo_295285

open OMA.S_mo_295285

namespace OMA.P_mo_295285

abbrev Bits := Bool × Bool × Bool × Bool × Bool

def pack (f : Fin 5 → Bool) : Bits := (f 0, f 1, f 2, f 3, f 4)

def unpack (v : Bits) : Fin 5 → Bool
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2.1
  | 3 => v.2.2.2.1
  | 4 => v.2.2.2.2

lemma unpack_pack (f : Fin 5 → Bool) (i : Fin 5) : unpack (pack f) i = f i := by
  fin_cases i <;> rfl

def encode (s : Finset (Fin 5)) : Bits := pack (fun j => decide (j ∈ s))

lemma encode_injective : Function.Injective encode := by
  intro s t h
  ext j
  have hj := congrArg (fun v => unpack v j) h
  simpa [encode, unpack_pack] using hj

def bitStep (a b : Equiv.Perm (Fin 5)) (v : Bits) : Bits :=
  pack (fun j => unpack v j || unpack v (a.symm j) || unpack v (b.symm j))

lemma mem_image_perm (a : Equiv.Perm (Fin 5)) (s : Finset (Fin 5)) (j : Fin 5) :
    j ∈ s.image a ↔ a.symm j ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using hi
  · intro h
    exact ⟨a.symm j, h, a.apply_symm_apply j⟩

lemma encode_step (a b : Equiv.Perm (Fin 5)) :
    Function.Semiconj encode (step a b) (bitStep a b) := by
  intro s
  unfold encode bitStep
  simp only [unpack_pack]
  apply congrArg pack
  funext j
  rw [Bool.eq_iff_iff]
  simp only [step, Finset.mem_union, mem_image_perm, Bool.or_eq_true, decide_eq_true_eq]

def bitReach (a b : Equiv.Perm (Fin 5)) (i : Fin 5) : Bits :=
  (bitStep a b)^[4] (pack (fun j => decide (j = i)))

def bitOrbits (a b : Equiv.Perm (Fin 5)) : ℕ :=
  (Finset.univ.image (bitReach a b)).card

lemma numOrbits_eq (a b : Equiv.Perm (Fin 5)) : numOrbits a b = bitOrbits a b := by
  have he : encode ∘ reach a b = bitReach a b := by
    funext i
    have hinit : encode ({i} : Finset (Fin 5)) = pack (fun j => decide (j = i)) := by
      unfold encode
      apply congrArg pack
      funext j
      rw [Bool.eq_iff_iff]
      simp
    have hs := ((encode_step a b).iterate_right 4) ({i} : Finset (Fin 5))
    change encode (reach a b i) = (bitStep a b)^[4] (encode {i}) at hs
    rw [hinit] at hs
    exact hs
  unfold numOrbits bitOrbits
  rw [← Finset.card_image_of_injective _ encode_injective, Finset.image_image, he]

def orbitList (r : Fin 7) : List ℕ :=
  (permsOfList (List.finRange 5)).map fun s => bitOrbits s (s⁻¹ * rep r)

lemma factCount_eq (r : Fin 7) (k : ℕ) :
    factCount (rep r) k = ((orbitList r).filter (fun n => decide (n = k))).length := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 5))) =
      permsOfFinset (Finset.univ : Finset (Fin 5)) := by
    ext s
    simp [mem_perms_of_finset_iff]
  unfold factCount orbitList
  rw [huniv, List.filter_map, List.length_map]
  simp_rw [numOrbits_eq]
  rfl

def expected : Fin 7 → List ℕ
  | 0 => [5, 4, 4, 3, 4, 3, 4, 3, 3, 2, 3, 2, 4, 3, 3, 2, 3, 2, 4, 3, 3, 2, 3, 2, 4, 3, 3, 2, 3, 2,
      3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1,
      3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1,
      3, 2, 2, 1, 2, 1, 4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1]
  | 1 => [4, 3, 3, 2, 3, 2, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 4, 3, 3, 2, 3, 2,
      3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1,
      2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 3, 2, 2, 1, 2, 1,
      2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1, 3, 2, 2, 1, 2, 1]
  | 2 => [3, 2, 3, 2, 2, 2, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 3, 2, 3, 2, 2, 2,
      2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
      2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1]
  | 3 => [3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 2, 2, 1, 2, 1,
      3, 2, 2, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 3, 2, 2, 1, 2, 1, 3, 2, 2, 1, 2, 1,
      2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1]
  | 4 => [2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1,
      2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 5 => [2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1,
      2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
      2, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 6 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

set_option maxHeartbeats 0 in
lemma orbitList_eq (r : Fin 7) : orbitList r = expected r := by
  fin_cases r <;> decide_cbv

end OMA.P_mo_295285

open OMA.P_mo_295285

theorem OMA.solution : type_of% @OMA.S_mo_295285.main := by
  intro r k
  rw [factCount_eq, orbitList_eq]
  fin_cases r <;> fin_cases k <;> decide +kernel
