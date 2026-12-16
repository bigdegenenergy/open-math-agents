import OMAStatements.S_mo_355552

open OMA.S_mo_355552

namespace OMA.P_mo_355552

theorem mul_self {m : Nat} (a : Fin m → Bool) : charMul a a = charOne m := by
  funext i
  simp [charMul, charOne]

theorem mul_one {m : Nat} (a : Fin m → Bool) : charMul a (charOne m) = a := by
  funext i
  simp [charMul, charOne]

theorem prod_generic {m : Nat} (etas : List (Fin m → Bool))
    (h : IsGloballyGeneric etas) : globalProd etas = charOne m := by
  induction etas with
  | nil => rfl
  | cons η rest ih =>
    have h1 : η = charOne m := h η (List.mem_cons_self ..)
    have h2 : IsGloballyGeneric rest := fun x hx => h x (List.mem_cons_of_mem _ hx)
    show charMul η (globalProd rest) = charOne m
    rw [ih h2, h1, mul_one]

theorem eq_of_mul {m : Nat} (a b : Fin m → Bool) (h : charMul a b = charOne m) : a = b := by
  funext i
  have := congrFun h i
  simp only [charMul, charOne] at this
  cases ha : a i <;> cases hb : b i <;> simp_all

end OMA.P_mo_355552

open OMA.P_mo_355552 in
theorem OMA.solution : type_of% @OMA.S_mo_355552.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    refine ⟨mul_self, ?_, ?_, prod_generic⟩
    · intro a b
      funext i
      simp only [charMul]
      cases a i <;> cases b i <;> rfl
    · intro a b c
      funext i
      simp only [charMul]
      cases a i <;> cases b i <;> cases c i <;> rfl
  · intro m n hm hn
    refine ⟨(fun _ => true) :: (fun _ => true) :: List.replicate (n - 2) (charOne m), ?_, ?_, ?_⟩
    · simp only [List.length_cons, List.length_replicate]
      omega
    · have hr : globalProd (List.replicate (n - 2) (charOne m)) = charOne m :=
        prod_generic _ (fun x hx => List.eq_of_mem_replicate hx)
      show charMul (fun _ => true) (charMul (fun _ => true)
        (globalProd (List.replicate (n - 2) (charOne m)))) = charOne m
      rw [hr, mul_one, mul_self]
    · intro hg
      have h := hg (fun _ => true) (List.mem_cons_self ..)
      have := congrFun h ⟨0, hm⟩
      simp [charOne] at this
  · refine ⟨?_, ?_⟩
    · intro etas η _
      funext i
      exact i.elim0
    · intro m etas hl hs
      match etas, hl, hs with
      | [], _, _ => intro η hη; simp at hη
      | [η], _, hs =>
        intro x hx
        have hx' : x = η := by simpa using hx
        subst hx'
        have : globalProd [x] = x := mul_one x
        unfold SatisfiesArthurMult at hs
        rw [this] at hs
        exact hs
      | _ :: _ :: _, hl, _ => simp at hl
  · intro m pre
    refine ⟨mul_self _, ?_⟩
    intro η h
    exact eq_of_mul η (globalProd pre) h
