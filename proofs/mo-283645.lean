import OMAStatements.S_mo_283645

open OMA.S_mo_283645
open Finset

namespace OMA.P_mo_283645

abbrev V (n : ℕ) := Fin 3 × ZMod (n+2)

def graph (n : ℕ) : SimpleGraph (V n) where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

noncomputable def K (n : ℕ) : Simplicial2Complex (V n) := by
  classical
  exact {
    skeleton := graph n
    faces := univ.filter fun t => t.card = 3 ∧
      (∀ u ∈ t, ∀ v ∈ t, u ≠ v → u.1 ≠ v.1) ∧
      ((∑ v ∈ t, v.2) = 1 ∨ (∑ v ∈ t, v.2) = 0 ∧ ∃ v ∈ t, v.2 ≠ 0)
    faces_card := fun _ h => (mem_filter.mp h).2.1
    faces_edges := fun _ h => (mem_filter.mp h).2.2.1 }

lemma color (i j : Fin 3) (h : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧ ∀ l : Fin 3, l ≠ i → l ≠ j → l = k := by
  revert i j
  decide

lemma tri {n : ℕ} (u v w : V n) (huv : u.1 ≠ v.1)
    (huw : u.1 ≠ w.1) (hvw : v.1 ≠ w.1) :
    ({u,v,w} : Finset (V n)) ∈ (K n).faces ↔
    u.2+v.2+w.2 = 1 ∨ u.2+v.2+w.2 = 0 ∧ (u.2 ≠ 0 ∨ v.2 ≠ 0 ∨ w.2 ≠ 0) := by
  classical
  have h₁ : u ≠ v := fun h => huv (congrArg Prod.fst h)
  have h₂ : u ≠ w := fun h => huw (congrArg Prod.fst h)
  have h₃ : v ≠ w := fun h => hvw (congrArg Prod.fst h)
  have hc : ({u,v,w} : Finset (V n)).card = 3 := card_eq_three.mpr ⟨u,v,w,h₁,h₂,h₃,rfl⟩
  have hp : ∀ a ∈ ({u,v,w} : Finset (V n)), ∀ b ∈ ({u,v,w} : Finset (V n)), a ≠ b → a.1 ≠ b.1 := by
    simp only [mem_insert, mem_singleton]
    grind
  have he : (∃ a ∈ ({u,v,w} : Finset (V n)), a.2 ≠ 0) ↔
      u.2 ≠ 0 ∨ v.2 ≠ 0 ∨ w.2 ≠ 0 := by
    simp only [mem_insert,mem_singleton]
    grind
  simp only [K, mem_filter, mem_univ, true_and, hc, hp, he]
  simp [sum_insert, h₁, h₂, h₃, add_assoc] <;> grind

lemma incident {n : ℕ} (u v : V n) (huv : u.1 ≠ v.1) (k : Fin 3)
    (hki : k ≠ u.1) (hkj : k ≠ v.1) (hk : ∀ l : Fin 3, l ≠ u.1 → l ≠ v.1 → l = k) :
    incidentFaces (K n) u v =
      insert ({u,v,(k,1-u.2-v.2)} : Finset (V n))
        (if u.2 = 0 ∧ v.2 = 0 then ∅ else {{u,v,(k,-u.2-v.2)}}) := by
  classical
  let w₁ : V n := (k,1-u.2-v.2)
  let w₀ : V n := (k,-u.2-v.2)
  have h₁ : ({u,v,w₁} : Finset (V n)) ∈ (K n).faces :=
    (tri u v w₁ huv hki.symm hkj.symm).mpr (Or.inl (by dsimp [w₁]; ring))
  have h₀ : ({u,v,w₀} : Finset (V n)) ∈ (K n).faces ↔ ¬(u.2 = 0 ∧ v.2 = 0) := by
    rw [tri u v w₀ huv hki.symm hkj.symm]
    dsimp [w₀]
    have hs : u.2+v.2+(-u.2-v.2) = 0 := by ring
    rw [hs]
    constructor
    · intro h hz
      rcases hz with ⟨hu,hv⟩
      haveI : Fact (1 < n+2) := ⟨by omega⟩
      simp [hu,hv] at h
    · intro h
      right
      exact ⟨rfl, by push_neg at h; tauto⟩
  change incidentFaces (K n) u v = insert {u,v,w₁} (if u.2 = 0 ∧ v.2 = 0 then ∅ else {{u,v,w₀}})
  ext t
  simp only [incidentFaces, mem_filter, mem_insert]
  constructor
  · rintro ⟨ht,hu,hv⟩
    have hc := (K n).faces_card t ht
    have hn : u ≠ v := fun h => huv (congrArg Prod.fst h)
    have hv' : v ∈ t.erase u := mem_erase.mpr ⟨Ne.symm hn,hv⟩
    have hh : ((t.erase u).erase v).card = 1 := by rw [card_erase_of_mem hv',card_erase_of_mem hu,hc]
    obtain ⟨w,hw⟩ := card_eq_one.mp hh
    have hwm : w ∈ (t.erase u).erase v := by rw [hw]; simp
    simp only [mem_erase] at hwm
    have htu : t = {u,v,w} := by
      ext a
      have he := congrArg (fun s : Finset (V n) => a ∈ s) hw
      simp only [mem_erase, mem_singleton, mem_insert] at he ⊢
      grind
    have huw := (K n).faces_edges t ht u hu w hwm.2.2 hwm.2.1.symm
    have hvw := (K n).faces_edges t ht v hv w hwm.2.2 hwm.1.symm
    change u.1 ≠ w.1 at huw
    change v.1 ≠ w.1 at hvw
    have hwk := hk w.1 huw.symm hvw.symm
    rw [htu,tri u v w huv huw hvw] at ht
    rcases ht with hs | ⟨hs,hnz⟩
    · left
      rw [htu]
      have : w = w₁ := Prod.ext hwk (by dsimp [w₁]; linear_combination hs)
      rw [this]
    · have : w = w₀ := Prod.ext hwk (by dsimp [w₀]; linear_combination hs)
      right
      rw [htu,this]
      simp [(h₀.mp (by rw [← this]; exact (tri u v w huv huw hvw).mpr (Or.inr ⟨hs,hnz⟩)))]
  · intro h
    rcases h with rfl | h
    · exact ⟨h₁,by simp,by simp⟩
    · split_ifs at h with hz
      · simp at h
      · simp only [mem_singleton] at h
        subst t
        exact ⟨h₀.mpr hz,by simp,by simp⟩

lemma surface (n : ℕ) : IsSurfaceWithBoundary (K n) := by
  classical
  constructor
  · intro u v huv
    change u.1 ≠ v.1 at huv
    obtain ⟨k,hki,hkj,hk⟩ := color u.1 v.1 huv
    rw [incident u v huv k hki hkj hk]
    split_ifs
    · simp
    · exact ⟨card_pos.mpr ⟨_,mem_insert_self _ _⟩,card_insert_le _ _ |>.trans (by simp)⟩
  · intro v
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, i ≠ v.1 := by
      revert v
      intro v
      exact exists_ne v.1
    obtain ⟨j,hj,hji,hall⟩ := color v.1 i hi.symm
    let L (x : ZMod (n+2)) : {u : V n // (K n).skeleton.Adj v u} := ⟨(i,x),hi.symm⟩
    let R (x : ZMod (n+2)) : {u : V n // (K n).skeleton.Adj v u} := ⟨(j,x),hj.symm⟩
    have A (x : ZMod (n+2)) : (linkGraph (K n) v).Adj (L x) (R (1-v.2-x)) := by
      refine ⟨fun e => hji (congrArg Prod.fst e).symm, (tri v _ _ hi.symm hj.symm hji.symm).mpr (Or.inl ?_)⟩
      dsimp [L,R]
      ring
    have B (x : ZMod (n+2)) (hx : x ≠ 0) : (linkGraph (K n) v).Adj (L x) (R (-v.2-x)) := by
      refine ⟨fun e => hji (congrArg Prod.fst e).symm, (tri v _ _ hi.symm hj.symm hji.symm).mpr (Or.inr ⟨?_,Or.inr (Or.inl hx)⟩)⟩
      dsimp [L,R]
      ring
    have reach (m : ℕ) (hm : m < n+2) : (linkGraph (K n) v).Reachable (L 0) (L (-(m : ZMod (n+2)))) := by
      induction m with
      | zero => simpa using SimpleGraph.Reachable.refl (G := linkGraph (K n) v) (L 0)
      | succ m ih =>
        have hn : (-((m+1 : ℕ) : ZMod (n+2))) ≠ 0 := by
          rw [neg_ne_zero]
          intro e
          have he := congrArg ZMod.val e
          rw [ZMod.val_natCast_of_lt hm,ZMod.val_zero] at he
          omega
        have hr : 1-v.2-(-(m : ZMod (n+2))) = -v.2-(-((m+1 : ℕ) : ZMod (n+2))) := by push_cast; ring
        exact (ih (by omega)).trans ((A _).reachable.trans (hr ▸ (B _ hn).reachable.symm))
    have allL (x : ZMod (n+2)) : (linkGraph (K n) v).Reachable (L 0) (L x) := by
      have h := reach (-x).val (ZMod.val_lt _)
      simpa [ZMod.natCast_zmod_val] using h
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨L 0, fun w => ?_⟩
    by_cases e : w.1.1 = i
    · have he : w = L w.1.2 := Subtype.ext (Prod.ext e rfl)
      rw [he]
      exact allL _
    · have hw : w.1.1 = j := hall _ (Ne.symm w.2) e
      have he : w = R (1-v.2-(1-v.2-w.1.2)) := Subtype.ext (Prod.ext hw (by ring))
      rw [he]
      exact (allL _).trans (A _).reachable

lemma boundary (n : ℕ) (i : Fin 3) : IsBoundaryVertex (K n) (i,0) := by
  obtain ⟨j,hj⟩ := exists_ne i
  obtain ⟨k,hki,hkj,hk⟩ := color i j hj.symm
  refine ⟨(j,0),hj.symm,?_⟩
  rw [incident (i,0) (j,0) hj.symm k hki hkj hk]
  simp

lemma near (n : ℕ) (v : V n) :
    ∃ b : V n, IsBoundaryVertex (K n) b ∧ (K n).skeleton.Reachable v b ∧ (K n).skeleton.dist v b ≤ 1 := by
  obtain ⟨j,hj⟩ := exists_ne v.1
  have h : (K n).skeleton.Adj v (j,0) := hj.symm
  exact ⟨_,boundary n j,h.reachable,(SimpleGraph.dist_eq_one_iff_adj.mpr h).le⟩

lemma lower (C : ℕ) : ¬ IsQuasiOneDim (K (3*C)) C := by
  classical
  rintro ⟨W,dW,G,f,_,hf,hC⟩
  letI : DecidableEq W := dW
  let X := ZMod (3*C+2)
  let a (x : X) : V (3*C) := (0,x)
  let b (y : X) : V (3*C) := (1,y)
  let c (x y : X) : V (3*C) := (2,1-x-y)
  have h (x y : X) : f (a x) = f (b y) ∨ f (a x) = f (c x y) ∨ f (b y) = f (c x y) := by
    apply hf {a x,b y,c x y} ((tri _ _ _ (by change (0 : Fin 3) ≠ 1; decide) (by change (0 : Fin 3) ≠ 2; decide) (by change (1 : Fin 3) ≠ 2; decide)).mpr (Or.inl (by dsimp [a,b,c]; ring))) <;> simp
  let F (p : X × X) : V (3*C) × V (3*C) :=
    if f (a p.1) = f (b p.2) then (a p.1,b p.2)
    else if f (a p.1) = f (c p.1 p.2) then (a p.1,c p.1 p.2)
    else (b p.2,c p.1 p.2)
  have inj : Function.Injective F := by
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    dsimp [F] at e
    split_ifs at e <;> simp [a,b,c] at e ⊢ <;> grind
  let S : Finset (V (3*C) × V (3*C)) :=
    univ.biUnion fun u => (univ.filter fun v => f v = f u).image (fun v => (u,v))
  have hs : ∀ p : X × X, F p ∈ S := by
    rintro ⟨x,y⟩
    have hh := h x y
    dsimp [F]
    split_ifs <;> simp [S,mem_biUnion,mem_image,mem_filter] <;> grind
  have hl := card_le_card_of_injOn F (s := (univ : Finset (X × X))) (t := S) (fun p _ => hs p) inj.injOn
  have hu : S.card ≤ (3*(3*C+2))*C := by
    calc
      _ ≤ ∑ u : V (3*C), ((univ.filter fun v => f v = f u).image (fun v => (u,v))).card := card_biUnion_le
      _ ≤ ∑ _u : V (3*C), C := sum_le_sum fun u _ => card_image_le.trans (hC (f u))
      _ = _ := by simp [V,ZMod.card]
  simp [X,ZMod.card] at hl
  nlinarith

end OMA.P_mo_283645

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283645.main) := by
  intro h
  obtain ⟨C,hC⟩ := h 1
  exact OMA.P_mo_283645.lower C (hC _ _ (OMA.P_mo_283645.surface _) (OMA.P_mo_283645.near _))
