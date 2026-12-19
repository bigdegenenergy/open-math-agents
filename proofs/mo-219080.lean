import OMAStatements.S_mo_219080

open OMA.S_mo_219080

theorem OMA.solution : type_of% @OMA.S_mo_219080.main := by
  intro E _ _ M p ball H ext pair hM _ basis disc compose natural detects U hU hpU
  obtain ⟨V, hVball, hV, hpV, hVU⟩ := basis U hU hpU
  obtain ⟨D, hD, hpD, hDV, ⟨e⟩⟩ := disc V hV hpV
  obtain ⟨W, hWball, hW, hpW, hWD⟩ := basis D hD hpD
  have hWV := hWD.trans hDV
  let S : Set E := V \ M
  have hWS : W \ M ⊆ S := fun _ hx => ⟨hWV hx.1, hx.2⟩
  let C (a : ↥(W \ M : Set E)) := pathComponentIn S (a : E)
  let O : Set E := W ∪ ⋃ a, C a
  have hC (a : ↥(W \ M : Set E)) : C a ⊆ O \ M := by
    intro t ht
    have htS : t ∈ S := pathComponentIn_subset ht
    exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨a, ht⟩), htS.2⟩
  have hopen : IsOpen S := IsOpen.sdiff hV hM
  refine ⟨O, IsOpen.union hW (isOpen_iUnion fun a => hopen.pathComponentIn (a : E)),
    Or.inl hpW, ?_, ?_⟩
  · intro t ht
    rcases ht with ht | ht
    · exact hVU (hWV ht)
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp ht
      have htS : t ∈ S := pathComponentIn_subset ha
      exact hVU htS.1
  have liftPath (a : ↥(W \ M : Set E)) {t : E} (ht : t ∈ C a) :
      JoinedIn (O \ M) (a : E) t :=
    ((isPathConnected_pathComponentIn (hWS a.property)).joinedIn _
      (mem_pathComponentIn_self (hWS a.property)) _ ht).mono (hC a)
  have anchor {t : E} (ht : t ∈ O \ M) :
      ∃ a : ↥(W \ M : Set E), JoinedIn (O \ M) (a : E) t := by
    rcases ht.1 with hw | hc
    · let a : ↥(W \ M : Set E) := ⟨t, hw, ht.2⟩
      exact ⟨a, JoinedIn.refl ht⟩
    · obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hc
      exact ⟨a, liftPath a ha⟩
  intro x hx y hy z hz
  obtain ⟨a, hax⟩ := anchor hx
  obtain ⟨b, hby⟩ := anchor hy
  obtain ⟨c, hcz⟩ := anchor hz
  let code (t : ↥(W \ M : Set E)) := e (ext hWD (pair W a t))
  have codeEq (t u : ↥(W \ M : Set E)) (h : code t = code u) :
      JoinedIn (O \ M) (t : E) (u : E) := by
    have hDpair : ext hWD (pair W a t) = ext hWD (pair W a u) := e.injective h
    have transfer (v : ↥(W \ M : Set E)) : pair V a v = ext hDV (ext hWD (pair W a v)) :=
      (natural hWball hVball hWV a v a.property v.property).symm.trans
        (compose hWD hDV (pair W a v))
    have hVpair : pair V a t = pair V a u := by rw [transfer t, transfer u, hDpair]
    have hj := (detects V hVball a t u (hWS a.property) (hWS t.property)
      (hWS u.property)).mp hVpair
    exact liftPath t hj
  have boolThree : ∀ i j k : Bool, i = j ∨ i = k ∨ j = k := by decide
  rcases boolThree (code a) (code b) (code c) with hab | hac | hbc
  · exact Or.inl (hax.symm.trans ((codeEq a b hab).trans hby))
  · exact Or.inr (Or.inl (hax.symm.trans ((codeEq a c hac).trans hcz)))
  · exact Or.inr (Or.inr (hby.symm.trans ((codeEq b c hbc).trans hcz)))
