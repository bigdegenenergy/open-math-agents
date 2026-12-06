import OMAStatements.S_mo_309566

open OMA.S_mo_309566
open scoped Matrix
open Function Topology

namespace OMA.P_mo_309566

lemma root_pow (n : ℕ) (x : roots n) : x.1 ^ n = 1 := x.2

lemma scalar_inj : Injective scalarSU := by
  intro x y h
  apply Subtype.ext
  apply Circle.ext
  exact congrArg (fun a : SU => a.1 0 0) h

lemma scalar_comm (r : roots 3) (a : SU) : Commute (scalarSU r) a :=
  Subtype.ext (Matrix.scalar_commute (r.1 : ℂ) (fun _ => Commute.all _ _) a.1).eq

lemma su_star (r : roots 3) : σ (scalarSU r) = scalarSU r⁻¹ := by
  apply Subtype.ext
  ext i j
  by_cases h : i = j
  · subst j
    change star (Matrix.diagonal (fun _ : Fin 3 => (r.1 : ℂ)) i i) = _
    simp [scalarSU, scalarU, Matrix.scalar, ← Circle.coe_inv_eq_conj]
  · change star (Matrix.diagonal (fun _ : Fin 3 => (r.1 : ℂ)) i j) = _
    simp [scalarSU, scalarU, Matrix.scalar, Matrix.diagonal_apply_ne _ h]

lemma root_gen (r : roots 3) : ∃ n : ℕ, r = rootOfUnity ^ n := by
  have h : (r.1 : ℂ) ^ 3 = 1 := by
    rw [← Circle.coe_pow, root_pow, Circle.coe_one]
  obtain ⟨n, hn, he⟩ := (Complex.isPrimitiveRoot_exp 3 (by decide)).eq_pow_of_pow_eq_one h
  refine ⟨n, Subtype.ext (Circle.ext ?_)⟩
  exact he.symm

lemma closure_eq : K = Subgroup.closure {centerEmbedding (rootOfUnity, 1), centerEmbedding (1, rootOfUnity)} := by
  apply le_antisymm
  · rintro x ⟨⟨r,s⟩, rfl⟩
    obtain ⟨i, rfl⟩ := root_gen r
    obtain ⟨j, rfl⟩ := root_gen s
    have he : (rootOfUnity ^ i, rootOfUnity ^ j) =
        (rootOfUnity, (1 : roots 3)) ^ i * ((1 : roots 3), rootOfUnity) ^ j := by simp
    rw [he, map_mul, map_pow, map_pow]
    exact (Subgroup.closure _).mul_mem ((Subgroup.closure _).pow_mem
      (Subgroup.subset_closure (by simp)) _) ((Subgroup.closure _).pow_mem
      (Subgroup.subset_closure (by simp)) _)
  · apply (Subgroup.closure_le K).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩

lemma roots_two (z : Circle) : z ∈ roots 2 ↔ z = 1 ∨ z = -1 := by
  change z ^ 2 = 1 ↔ _
  constructor
  · intro hz
    have h : (z : ℂ) ^ 2 = 1 := by rw [← Circle.coe_pow, hz, Circle.coe_one]
    rcases sq_eq_one_iff.mp h with h | h
    · exact Or.inl (Circle.ext h)
    · exact Or.inr (Circle.ext h)
  · rintro (rfl | rfl) <;> apply Circle.ext <;> simp

lemma graph_ker (g : SU × roots 2) : QuotientGroup.mk' K (graphEmbedding g) = 1 ↔
      ∃ r : roots 3, g.1 = scalarSU r ∧ g.2 = 1 := by
  change (graphEmbedding g : G) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨⟨r,s⟩, h⟩
    have h1 : scalarSU r = g.1 := congrArg Prod.fst h
    have h2 : scalarSU s = σ g.1 := congrArg (fun x : G₀ => x.2.1) h
    rw [← h1, su_star] at h2
    have hs := scalar_inj h2
    subst s
    exact ⟨r, h1.symm, Subtype.ext (by simpa [centerEmbedding, graphEmbedding] using
      (congrArg (fun x : G₀ => x.2.2.2) h).symm)⟩
  · rintro ⟨r, hr, ht⟩
    refine ⟨(r,r⁻¹), ?_⟩
    rcases g with ⟨a,t⟩
    change a = scalarSU r at hr
    change t = 1 at ht
    subst a
    subst t
    simp [graphEmbedding, centerEmbedding, su_star]

lemma scalarU_comm (z : Circle) (u : U) : Commute (scalarU z) u :=
  Subtype.ext (Matrix.scalar_commute (z : ℂ) (fun _ => Commute.all _ _) u.1).eq

lemma coords_graph (x : G₀) (g : SU × roots 2) :
    coordinates (x * graphEmbedding g) = coordinates x := by
  rcases x with ⟨a,b,c,t⟩
  rcases g with ⟨v,e⟩
  change (includeSU ((b * σ v) * (σ (a * v))⁻¹) * scalarU ((t * e.1) ^ 2)⁻¹,
    (c * σ v) * (b * σ v)⁻¹) = _
  simp [coordinates, mul_pow, root_pow, mul_assoc]

lemma coords_center (x : G₀) (z : roots 3 × roots 3) :
    coordinates (x * centerEmbedding z) = coordinates x := by
  rcases x with ⟨a,b,c,t⟩
  rcases z with ⟨r,s⟩
  change (includeSU ((b * scalarSU s) * (σ (a * scalarSU r))⁻¹) *
    scalarU ((t * (r.1 * s.1)⁻¹) ^ 2)⁻¹, (c * scalarSU s) * (b * scalarSU s)⁻¹) = _
  rw [map_mul σ, su_star, mul_inv_rev, map_inv scalarSU, inv_inv]
  apply Prod.ext
  · change includeSU ((b * scalarSU s) * (scalarSU r * (σ a)⁻¹)) * _ =
      includeSU (b * (σ a)⁻¹) * scalarU (t ^ 2)⁻¹
    have h : b * scalarSU s * (scalarSU r * (σ a)⁻¹) =
      (b * (σ a)⁻¹) * (scalarSU s * scalarSU r) := by
      rw [mul_assoc b, (scalar_comm r ((σ a)⁻¹)).eq, ← mul_assoc (scalarSU s), (scalar_comm s ((σ a)⁻¹)).eq, mul_assoc (σ a)⁻¹, ← mul_assoc b]
    rw [h, map_mul includeSU (b * (σ a)⁻¹), map_mul includeSU (scalarSU s)]
    change _ * (scalarU s.1 * scalarU r.1) * _ = _
    have he : s.1 * r.1 * ((t * (r.1 * s.1)⁻¹) ^ 2)⁻¹ = (t ^ 2)⁻¹ := by
      have h3 : (r.1 * s.1) ^ 3 = 1 := by rw [mul_pow, root_pow, root_pow, one_mul]
      calc
        _ = (r.1 * s.1)^3 * (t ^ 2)⁻¹ := by rw [mul_comm s.1 r.1, mul_pow, mul_inv_rev, inv_pow, inv_inv, ← mul_assoc, ← pow_succ' (r.1 * s.1) 2]
        _ = _ := by rw [h3, one_mul]
    rw [mul_assoc (includeSU (b * (σ a)⁻¹)), ← map_mul scalarU, ← map_mul scalarU, he]
  · change c * scalarSU s * (b * scalarSU s)⁻¹ = c * b⁻¹
    group

lemma proj_graph (x : G₀) (g : SU × roots 2) :
    project (x * graphEmbedding g) = project x := by
  change (QuotientGroup.mk (QuotientGroup.mk' K (x * graphEmbedding g)) : G ⧸ H) = _
  rw [map_mul]
  exact QuotientGroup.mk_mul_of_mem _ ⟨g,rfl⟩

lemma proj_center (x : G₀) (z : roots 3 × roots 3) :
    project (x * centerEmbedding z) = project x := by
  have h : QuotientGroup.mk' K (centerEmbedding z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨z,rfl⟩
  change QuotientGroup.mk (QuotientGroup.mk' K (x * centerEmbedding z)) = QuotientGroup.mk (QuotientGroup.mk' K x)
  rw [map_mul, h, mul_one]

lemma proj_coords (x y : G₀) (h : project x = project y) : coordinates x = coordinates y := by
  obtain ⟨g,hg⟩ := QuotientGroup.eq.mp h
  change QuotientGroup.mk' K (graphEmbedding g) =
    (QuotientGroup.mk' K x)⁻¹ * QuotientGroup.mk' K y at hg
  have he : QuotientGroup.mk' K (x * graphEmbedding g) = QuotientGroup.mk' K y := by
    rw [map_mul, hg, mul_inv_cancel_left]
  obtain ⟨z,hz⟩ := QuotientGroup.eq.mp he
  have hy : y = (x * graphEmbedding g) * centerEmbedding z := by
    rw [hz, mul_inv_cancel_left]
  rw [hy, coords_center, coords_graph]

lemma det_scalar (z : Circle) : (scalarU z).1.det = (z : ℂ)^3 := by
  change (Matrix.diagonal (fun _ : Fin 3 => (z : ℂ))).det = _
  simp [Matrix.det_diagonal]

lemma coords_det (b : SU) (t : Circle) :
    (includeSU b * scalarU (t ^ 2)⁻¹).1.det = ((t ^ 2)⁻¹ : Circle) ^ 3 := by
  change (b.1 * (scalarU (t ^ 2)⁻¹).1).det = _
  rw [Matrix.det_mul, show b.1.det = 1 from b.2.2, one_mul, det_scalar]

lemma normalized_eq (b c b' c' : SU) (t t' : Circle)
    (h : coordinates (1,b,c,t) = coordinates (1,b',c',t')) :
    project (1,b,c,t) = project (1,b',c',t') := by
  have h1 : includeSU b * scalarU (t ^ 2)⁻¹ = includeSU b' * scalarU (t' ^ 2)⁻¹ := by
    simpa [coordinates] using congrArg Prod.fst h
  have h2 : c * b⁻¹ = c' * b'⁻¹ := congrArg Prod.snd h
  have hd := congrArg (fun u : U => u.1.det) h1
  rw [coords_det, coords_det] at hd
  let d : Circle := t' / t
  have hd6 : d ^ 6 = 1 := by
    have hh : ((t ^ 2)⁻¹ : Circle)^3 = ((t' ^ 2)⁻¹ : Circle)^3 := by
      apply Circle.ext
      simpa only [Circle.coe_pow] using hd
    have hh' := congrArg Inv.inv hh
    simp only [← inv_pow, inv_inv, ← pow_mul] at hh'
    change (t' / t)^6 = 1
    rw [div_pow, ← hh', div_self']
  let r : roots 3 := ⟨d^2, by change (d^2)^3 = 1; rw [← pow_mul]; exact hd6⟩
  let e : roots 2 := ⟨d^3, by change (d^3)^2 = 1; rw [← pow_mul]; exact hd6⟩
  have hb : b' = b * scalarSU r := by
    apply Subtype.ext
    have hh : includeSU b' = includeSU b * scalarU r.1 := by
      calc
        includeSU b' = (includeSU b' * scalarU (t' ^ 2)⁻¹) * scalarU (t'^2) := by simp
        _ = _ := by rw [← h1, mul_assoc, ← map_mul]; congr 1; dsimp [r,d]; rw [div_pow, div_eq_mul_inv, mul_comm]
    exact congrArg (fun u : U => u.1) hh
  have hc : c' = c * scalarSU r := by rw [← mul_inv_cancel_right c' b'⁻¹, inv_inv, ← h2, hb]; group
  have he : (1,b,c,t) * centerEmbedding (r,1) * graphEmbedding (scalarSU r⁻¹,e) =
    (1,b',c',t') := by
    rw [hb,hc]
    change (_,_,_,_) = (_,_,_,_)
    simp [centerEmbedding, graphEmbedding, su_star]
    dsimp [r,e,d]
    group
    exact mul_div_cancel t t'
  rw [← he, proj_graph, proj_center]

lemma norm_coords (a b c : SU) (t : Circle) :
    coordinates (a,b,c,t) = coordinates (1,b * (σ a)⁻¹,c * (σ a)⁻¹,t) := by
  simp [coordinates, mul_assoc]

lemma norm_proj (a b c : SU) (t : Circle) :
    project (a,b,c,t) = project (1,b * (σ a)⁻¹,c * (σ a)⁻¹,t) := by
  have h : (a,b,c,t) * graphEmbedding (a⁻¹,1) =
      (1,b * (σ a)⁻¹,c * (σ a)⁻¹,t) := by simp [graphEmbedding]
  rw [← h, proj_graph]

set_option maxHeartbeats 1000000 in
lemma coords_proj (x y : G₀) (h : coordinates x = coordinates y) : project x = project y := by
  rcases x with ⟨a,b,c,t⟩
  rcases y with ⟨a',b',c',t'⟩
  rw [norm_proj a b c t, norm_proj a' b' c' t']
  rw [norm_coords a b c t, norm_coords a' b' c' t'] at h
  exact normalized_eq (b * (σ a)⁻¹) (c * (σ a)⁻¹) (b' * (σ a')⁻¹) (c' * (σ a')⁻¹) t t' h

lemma coords_surj : Surjective coordinates := by
  rintro ⟨u,v⟩
  have hn : ‖u.1.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary u.2)
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff _).mp hn
  let t : Circle := Circle.exp (-θ/6)
  have ht : ((t : ℂ)^2)^3 = u.1.det⁻¹ := by
    rw [← pow_mul, ← Circle.coe_pow, show (2*3:ℕ) = 6 by decide]
    dsimp [t]
    rw [← Complex.exp_nat_mul, ← hθ, ← Complex.exp_neg]
    congr 1
    push_cast
    ring
  let w : U := u * scalarU (t^2)
  have hw : w.1.det = 1 := by
    change (u.1 * (scalarU (t^2)).1).det = 1
    rw [Matrix.det_mul, det_scalar, Circle.coe_pow, ht, mul_inv_cancel₀]
    exact norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  let b : SU := ⟨w.1, w.2, hw⟩
  refine ⟨(1,b,v*b,t), ?_⟩
  change coordinates (1,b,v*b,t) = _
  simp only [coordinates, map_one, inv_one, mul_one, mul_inv_cancel_right]
  change (w * scalarU (t^2)⁻¹,v) = _
  rw [show w = u * scalarU (t^2) from rfl, map_inv scalarU, mul_inv_cancel_right]

instance compactSU : CompactSpace SU := by
  apply (isCompact_iff_compactSpace (s := (Matrix.specialUnitaryGroup (Fin 3) ℂ : Set Mat))).mp
  apply IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin 3 =>
    isCompact_univ_pi fun _ : Fin 3 => isCompact_closedBall (0 : ℂ) 1)
  · change IsClosed {A : Mat | A ∈ Matrix.specialUnitaryGroup _ _}
    simp only [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    exact (isClosed_eq (continuous_id.mul continuous_star) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  · intro A hA i hi j hj
    exact mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hA.1 i j)

lemma cont_coords : Continuous coordinates := by
  have hσ : Continuous σ := by
    apply Continuous.subtype_mk
    exact continuous_matrix fun i j => continuous_star.comp ((continuous_subtype_val.matrix_elem i j))
  have hs : Continuous scalarU := by
    apply Continuous.subtype_mk
    exact (continuous_pi fun _ : Fin 3 => (continuous_subtype_val : Continuous fun z : Circle => (z : ℂ))).matrix_diagonal
  have hi : Continuous includeSU := continuous_subtype_val.subtype_mk _
  have hm : Continuous fun p : SU × SU => p.1 * p.2 := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hn : Continuous fun u : SU => u⁻¹ := by
    apply Continuous.subtype_mk
    exact continuous_star.comp continuous_subtype_val
  have hu : Continuous fun p : U × U => p.1 * p.2 := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  exact (hu.comp ((hi.comp (hm.comp (continuous_fst.comp continuous_snd |>.prodMk
    (hn.comp (hσ.comp continuous_fst))))).prodMk
    (hs.comp ((continuous_snd.comp (continuous_snd.comp continuous_snd)).pow 2 |>.inv)))).prodMk
    (hm.comp ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
      (hn.comp (continuous_fst.comp continuous_snd))))

end OMA.P_mo_309566
open OMA.P_mo_309566

theorem OMA.solution : type_of% @OMA.S_mo_309566.main := by
  refine ⟨closure_eq, roots_two, graph_ker, ?_⟩
  let p : G₀ → G ⧸ H := project
  have hp : IsQuotientMap p := (QuotientGroup.isQuotientMap_mk H).comp
    (QuotientGroup.isQuotientMap_mk K)
  let f : G ⧸ H → U × SU := fun y => coordinates (Classical.choose (hp.surjective y))
  have hf (x : G₀) : f (p x) = coordinates x :=
    proj_coords _ _ (Classical.choose_spec (hp.surjective (p x)))
  have hb : Bijective f := by
    constructor
    · intro x y h
      obtain ⟨a,rfl⟩ := hp.surjective x
      obtain ⟨b,rfl⟩ := hp.surjective y
      exact coords_proj _ _ (by simpa only [hf] using h)
    · intro y
      obtain ⟨a,ha⟩ := coords_surj y
      exact ⟨p a, (hf a).trans ha⟩
  have hc : Continuous f := hp.continuous_iff.mpr (by simpa only [Function.comp_def, hf] using cont_coords)
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb), hf⟩
