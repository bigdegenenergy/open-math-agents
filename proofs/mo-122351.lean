import OMAStatements.S_mo_122351
import Mathlib

open OMA.S_mo_122351

namespace OMA.P_mo_122351

instance (G : GroupData) : Group G.carrier where
  one := G.one
  mul := G.mul
  inv := G.inv
  mul_assoc := G.mul_assoc
  one_mul := G.one_mul
  mul_one := G.mul_one
  inv_mul_cancel := G.mul_left_inv

instance (A : AbGroupData) : AddCommGroup A.carrier where
  zero := A.zero
  add := A.add
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero := A.add_zero
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)

variable {G : GroupData} {I H : OMA.S_mo_122351.Subgroup G}

def conj (g h : G.carrier) : G.carrier := g * h * g⁻¹

theorem pack {α : Type} [Fintype α] (q : α → Nat) (f : ∀ i, G.carrier → Fin (q i)) :
    ∃ (n : Nat) (c : G.carrier → Fin n), ∀ x y, c x = c y ↔ ∀ i, f i x = f i y := by
  classical
  let e := Fintype.equivFin (∀ i, Fin (q i))
  exact ⟨_, fun x => e (fun i => f i x), fun x y =>
    e.injective.eq_iff.trans ⟨congrFun, funext⟩⟩

theorem core (hn : IsNormalIn G I) (hi : HasFiniteIndexIn I H) (cs : List G.carrier)
    (hc : ∀ g h, (∀ c ∈ cs, H.mem (conj c h)) → H.mem (conj g h)) :
    ∃ K : OMA.S_mo_122351.Subgroup G, SubLe K H ∧ IsNormalIn G K ∧ HasFiniteIndexIn I K := by
  classical
  have cm (g a b : G.carrier) : conj g (a * b) = conj g a * conj g b := by unfold conj; group
  have ci (g a : G.carrier) : conj g a⁻¹ = (conj g a)⁻¹ := by unfold conj; group
  let K : OMA.S_mo_122351.Subgroup G :=
    ⟨fun h => ∀ g, H.mem (conj g h),
      fun g => by
        have e : conj g G.one = G.one := by change conj g 1 = 1; simp [conj]
        exact e.symm ▸ H.one_mem,
      fun ha hb g => by rw [show G.mul _ _ = _ * _ from rfl, cm]; exact H.mul_mem (ha g) (hb g),
      fun ha g => by rw [show G.inv _ = _⁻¹ from rfl, ci]; exact H.inv_mem (ha g)⟩
  have kh : SubLe K H := fun h hh => by simpa [conj] using hh (1 : G.carrier)
  obtain ⟨hi, q, f, hf⟩ := hi
  obtain ⟨n, c, hf'⟩ := pack (fun _ : Fin cs.length => q) (fun i x => f (conj cs[i] x))
  refine ⟨K, kh, ?_, fun h hh => hi h (kh h hh), n, c, ?_⟩
  · intro g h hh a
    change H.mem (conj a (conj g h))
    convert hh (a * g) using 1 <;> unfold conj <;> group
  · intro x y hx hy
    rw [hf']
    change (∀ g, H.mem (conj g (x⁻¹ * y))) ↔ _
    have he (g : G.carrier) : H.mem (conj g (x⁻¹ * y)) ↔ f (conj g x) = f (conj g y) := by
      rw [cm, ci]
      exact hf (conj g x) (conj g y) (hn g x hx) (hn g y hy)
    exact ⟨fun h i => (he cs[i]).mp (h cs[i]), fun h g => hc g _ (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (he _).mpr (h ⟨i, hi⟩))⟩

variable (C : ConstructibleSheaf G I)

def transport {a b : C.pt} (e : a = b) : (C.stalk a).carrier →+ (C.stalk b).carrier := by
  subst b
  exact AddMonoidHom.id _

def actHom (g : G.carrier) (s : C.pt) : (C.stalk s).carrier →+ (C.stalk (C.actPt g s)).carrier :=
  ⟨⟨C.act g s, C.act_zero g s⟩, C.act_add g s⟩

def transHom (e : C.edge) : (C.stalk (C.src e)).carrier →+ (C.stalk (C.tgt e)).carrier :=
  ⟨⟨C.trans e, C.trans_zero e⟩, C.trans_add e⟩

theorem transport_apply {a b : C.pt} (e : a = b) (u : (C.stalk a).carrier) :
    transport C e u = Eq.rec (motive := fun s _ => (C.stalk s).carrier) u e := by
  subst b
  rfl

def inertiaHom (g : G.carrier) (hg : I.mem g) (s : C.pt) :
    (C.stalk s).carrier →+ (C.stalk s).carrier :=
  (transport C (C.actPt_inertia g hg s)).comp (actHom C g s)

theorem inertiaHom_apply (g : G.carrier) (hg : I.mem g) (s : C.pt) (u : (C.stalk s).carrier) :
    inertiaHom C g hg s u = inertiaAct C g hg s u := transport_apply C _ _

def delta (g : G.carrier) (hg : I.mem g) (s : C.pt) :
    (C.stalk s).carrier →+ (C.stalk s).carrier :=
  inertiaHom C g hg s - AddMonoidHom.id _

def liftAct (g : G.carrier) (p : Σ s, (C.stalk s).carrier) : Σ s, (C.stalk s).carrier :=
  ⟨C.actPt g p.1, C.act g p.1 p.2⟩

theorem lift_mul (g h : G.carrier) (p : Σ s, (C.stalk s).carrier) :
    liftAct C (g * h) p = liftAct C g (liftAct C h p) :=
  Sigma.ext (C.actPt_mul g h p.1)
    ((heq_of_eq (C.act_mul g h p.1 p.2)).trans (eqRec_heq (φ := fun s => (C.stalk s).carrier) _ _))

theorem lift_inertia (g : G.carrier) (hg : I.mem g) (s : C.pt) (u : (C.stalk s).carrier) :
    liftAct C g ⟨s, u⟩ = ⟨s, inertiaHom C g hg s u⟩ := by
  rw [inertiaHom_apply]
  exact Sigma.ext (C.actPt_inertia g hg s) (eqRec_heq (φ := fun s => (C.stalk s).carrier) _ _).symm

theorem act_inertia {g h k : G.carrier} (hh : I.mem h) (hk : I.mem k)
    (he : g * k = h * g) (s : C.pt) (u : (C.stalk s).carrier) :
    actHom C g s (inertiaHom C k hk s u) =
      inertiaHom C h hh (C.actPt g s) (actHom C g s u) := by
  have eq := congrArg (fun a => liftAct C a ⟨s, u⟩) he
  rw [lift_mul, lift_mul, lift_inertia C k hk, show liftAct C g ⟨s,u⟩ =
    ⟨C.actPt g s, actHom C g s u⟩ from rfl, lift_inertia C h hh] at eq
  exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

theorem soc_succ (hHI : SubLe H I) (s : C.pt) (n : Nat) (u : (C.stalk s).carrier) :
    socleMem C H hHI s (n+1) u ↔ ∀ g (hg : H.mem g),
      socleMem C H hHI s n (delta C g (hHI g hg) s u) := by
  simp [socleMem, delta, inertiaHom_apply, sub_eq_add_neg]
  rfl

theorem soc_subgroup (hHI : SubLe H I) (s : C.pt) (n : Nat) :
    ∃ A : AddSubgroup (C.stalk s).carrier, ∀ u, u ∈ A ↔ socleMem C H hHI s n u := by
  induction n with
  | zero => exact ⟨⊥, fun u => AddSubgroup.mem_bot⟩
  | succ n ih =>
    obtain ⟨A, ha⟩ := ih
    exact ⟨⨅ g : {g // H.mem g}, A.comap (delta C g (hHI g g.property) s),
      fun u => by simp [soc_succ, ha]⟩

theorem soc_map {K : OMA.S_mo_122351.Subgroup G} (hHI : SubLe H I) (hKI : SubLe K I)
    {s t : C.pt} (f : (C.stalk s).carrier →+ (C.stalk t).carrier)
    (hf : ∀ k (hk : K.mem k), ∃ (h : G.carrier) (hh : H.mem h), ∀ u,
      f (inertiaHom C h (hHI h hh) s u) = inertiaHom C k (hKI k hk) t (f u))
    (n : Nat) (u : (C.stalk s).carrier) (hu : socleMem C H hHI s n u) :
    socleMem C K hKI t n (f u) := by
  induction n generalizing u with
  | zero =>
    change u = 0 at hu
    change f u = 0
    rw [hu, map_zero]
  | succ n ih =>
    rw [soc_succ] at hu ⊢
    intro k hk
    obtain ⟨h, hh, he⟩ := hf k hk
    convert ih _ (hu h hh) using 1
    simp [delta, map_sub, he]

theorem soc_mono (hHI : SubLe H I) (s : C.pt) (n : Nat) (u : (C.stalk s).carrier) :
    socleMem C H hHI s n u → socleMem C H hHI s (n+1) u := by
  induction n generalizing u with
  | zero =>
    intro hu
    change u = 0 at hu
    subst u
    rw [soc_succ]
    intro g hg
    exact map_zero _
  | succ n ih =>
    intro hu
    rw [soc_succ] at hu ⊢
    exact fun g hg => ih _ (hu g hg)

theorem filtration (hHI : SubLe H I) (hn : IsNormalIn G H)
    (N q : Nat) (f : G.carrier → Fin q)
    (hf : ∀ x y, I.mem x → I.mem y → f x = f y → H.mem (x⁻¹ * y))
    (ht : ∀ s u, socleMem C H hHI s N u) :
    ∃ F : FiniteQuotientFiltration C, F.len = N ∧
      ∀ i s u, (F.step i).mem s u ↔ socleMem C H hHI s i u := by
  classical
  choose A ha using soc_subgroup C hHI
  refine ⟨⟨N, fun i => ⟨fun s u => socleMem C H hHI s i u, ?_, ?_, ?_, ?_, ?_⟩,
    fun _ _ => Iff.rfl, ht, fun i s u => soc_mono C hHI s i u, q, f, ?_⟩, rfl, fun _ _ _ => Iff.rfl⟩
  · exact fun s => (ha s i _).mp (A s i).zero_mem
  · exact fun s {_ _} hu hv => (ha s i _).mp ((A s i).add_mem ((ha s i _).mpr hu) ((ha s i _).mpr hv))
  · exact fun s {_} hu => (ha s i _).mp ((A s i).neg_mem ((ha s i _).mpr hu))
  · intro g s u hu
    refine soc_map C hHI hHI (actHom C g s) (fun k hk => ?_) _ _ hu
    exact ⟨conj g⁻¹ k, hn g⁻¹ k hk, act_inertia C _ _ (by unfold conj; group) s⟩
  · intro e u hu
    refine soc_map C hHI hHI (transHom C e) (fun k hk => ⟨k, hk, fun v => ?_⟩) _ _ hu
    rw [inertiaHom_apply, inertiaHom_apply]
    exact C.trans_inertia e k (hHI k hk) v
  · intro i s u hu x y hx hy hxy
    have hk := hf x y hx hy hxy
    have hu' := (soc_succ C hHI s i u).mp hu _ hk
    have h := soc_map C hHI hHI (inertiaHom C x hx s) (fun k hk => ?_) _ _ hu'
    · have eq := congrArg (fun a => liftAct C a ⟨s, u⟩)
        (show x * (x⁻¹ * y) = y from by group)
      rw [lift_mul, lift_inertia C _ (hHI _ hk), lift_inertia C x hx, lift_inertia C y hy] at eq
      have eq' := eq_of_heq (Sigma.mk.inj_iff.mp eq).2
      change socleMem C H hHI s i (inertiaHom C x hx s
        (inertiaHom C (x⁻¹ * y) (hHI _ hk) s u - u)) at h
      rw [map_sub, eq', sub_eq_add_neg, inertiaHom_apply, inertiaHom_apply] at h
      exact h
    · refine ⟨conj x⁻¹ k, hn x⁻¹ k hk, fun v => ?_⟩
      have eq := congrArg (fun a => liftAct C a ⟨s, v⟩)
        (show x * conj x⁻¹ k = k * x from by unfold conj; group)
      rw [lift_mul, lift_mul, lift_inertia C (conj x⁻¹ k) (hHI _ (hn x⁻¹ k hk)), lift_inertia C x hx,
        lift_inertia C x hx, lift_inertia C k (hHI k hk)] at eq
      exact eq_of_heq (Sigma.mk.inj_iff.mp eq).2

theorem general (hnI : IsNormalIn G I) (C : ConstructibleSheaf G I) (hc : StratumwiseQuasiUnipotent C) :
    Nonempty (FiniteQuotientFiltration C) := by
  classical
  choose Hr hr d hn hi hu using hc
  choose qi fi hf using fun r => (hi r).2
  let H : OMA.S_mo_122351.Subgroup G :=
    ⟨fun g => I.mem g ∧ ∀ r, (Hr r).mem g,
      ⟨I.one_mem, fun r => (Hr r).one_mem⟩,
      fun ha hb => ⟨I.mul_mem ha.1 hb.1, fun r => (Hr r).mul_mem (ha.2 r) (hb.2 r)⟩,
      fun ha => ⟨I.inv_mem ha.1, fun r => (Hr r).inv_mem (ha.2 r)⟩⟩
  obtain ⟨q, f, hq⟩ := pack qi fi
  have normalH (hnI : IsNormalIn G I) : IsNormalIn G H :=
    fun g a ha => ⟨hnI g a ha.1, fun r => hn r g a (ha.2 r)⟩
  have hHI : SubLe H I := fun _ h => h.1
  have ht (s : C.pt) (u : (C.stalk s).carrier) :
      socleMem C H hHI s (Finset.univ.sup d) u := by
    refine Nat.le_induction ?_ (fun n _ => soc_mono C hHI s n u) _ (Finset.le_sup (Finset.mem_univ (C.stratum s)))
    exact soc_map C (hr (C.stratum s)) hHI (AddMonoidHom.id _)
      (fun k hk => ⟨k, hk.2 _, fun _ => rfl⟩) _ _ (hu _ s rfl u)
  obtain ⟨F, _⟩ := filtration C hHI (normalH hnI) _ q f
    (fun x y hx hy he => ⟨I.mul_mem (I.inv_mem hx) hy, fun r => (hf r x y hx hy).mpr ((hq x y).mp he r)⟩) ht

  exact ⟨F⟩

def signKernel : OMA.S_mo_122351.Subgroup zTimesZ2 where
  mem g := g.2 = false
  one_mem := rfl
  mul_mem := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hb hd
    change b = false at hb
    change d = false at hd
    subst b
    subst d
    rfl
  inv_mem := fun h => h

theorem signLe : SubLe signKernel (fullSubgroup zTimesZ2) := fun _ _ => trivial

theorem signNormal : IsNormalIn zTimesZ2 signKernel := by
  rintro ⟨a, b⟩ ⟨c, d⟩ hd
  change d = false at hd
  subst d
  cases b <;> rfl

def signClass (g : zTimesZ2.carrier) : Fin 2 := if g.2 then 1 else 0

theorem signIndex : HasFiniteIndexIn (fullSubgroup zTimesZ2) signKernel := by
  refine ⟨signLe, 2, signClass, ?_⟩
  rintro ⟨a, b⟩ ⟨c, d⟩ _ _
  change xor b d = false ↔ signClass (a,b) = signClass (c,d)
  cases b <;> cases d <;> simp [signClass]

theorem signSocOpen (u : (witnessSheaf.stalk false).carrier) :
    socleMem witnessSheaf signKernel signLe false 1 u ↔ u.2 = 0 := by
  constructor
  · intro hu
    have h := hu (1, false) rfl
    change (u.1 + 1 * u.2 + -u.1, u.2 + -u.2) = (0, 0) at h
    have h' := congrArg Prod.fst h
    dsimp at h'
    omega
  · rintro hu ⟨a, b⟩ hb
    change b = false at hb
    subst b
    change (u.1 + a * u.2 + -u.1, u.2 + -u.2) = (0, 0)
    simp [hu]

theorem signSocTop (s : witnessSheaf.pt) (u : (witnessSheaf.stalk s).carrier) :
    socleMem witnessSheaf signKernel signLe s 2 u := by
  rintro ⟨a, b⟩ hb
  change b = false at hb
  subst b
  cases s
  · apply (signSocOpen _).mpr
    change u.2 + -u.2 = 0
    omega
  · rintro ⟨c, d⟩ hd
    change d = false at hd
    subst d
    change Int.add (Int.add u (Int.neg u)) (Int.neg (Int.add u (Int.neg u))) = 0
    exact Int.add_right_neg (Int.add u (Int.neg u))

theorem witness :
    StratumwiseQuasiUnipotent witnessSheaf ∧
      (¬ ∃ (q : Nat) (f : zTimesZ2.carrier → Fin q),
        ∀ x y, f x = f y → ∀ u : (witnessSheaf.stalk false).carrier,
          witnessSheaf.act x false u = witnessSheaf.act y false u) ∧
      ∃ (F : FiniteQuotientFiltration witnessSheaf) (hlen : F.len = 2),
        (∃ u, (F.step ⟨1, by omega⟩).mem false u ∧ u ≠ (witnessSheaf.stalk false).zero) ∧
        (∃ u, ¬ (F.step ⟨1, by omega⟩).mem false u) := by
  refine ⟨fun _ => ⟨signKernel, signLe, 2, signNormal, signIndex, fun s _ u => signSocTop s u⟩, ?_, ?_⟩
  · rintro ⟨q, f, hf⟩
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun a : Int => f (a, false))
    apply hab
    have h := hf (a,false) (b,false) he (0,1)
    change (0 + a * 1, (1 : Int)) = (0 + b * 1, (1 : Int)) at h
    simpa using congrArg Prod.fst h
  · have hm (x y : zTimesZ2.carrier) (hx : (fullSubgroup zTimesZ2).mem x)
        (hy : (fullSubgroup zTimesZ2).mem y) (he : signClass x = signClass y) :
        signKernel.mem (x⁻¹ * y) := by
      obtain ⟨a,b⟩ := x
      obtain ⟨c,d⟩ := y
      change xor b d = false
      cases b <;> cases d <;> simp [signClass] at he ⊢
    obtain ⟨F, hlen, hF⟩ := filtration witnessSheaf signLe signNormal 2 2 signClass hm signSocTop
    refine ⟨F, hlen, ⟨(1,0), (hF _ _ _).mpr ((signSocOpen _).mpr rfl), by change ((1, 0) : Int × Int) ≠ (0, 0); decide⟩,
      ⟨(0,1), fun h => by
        have he := (signSocOpen _).mp ((hF _ _ _).mp h)
        exact (by decide : (1 : Int) ≠ 0) he⟩⟩

end OMA.P_mo_122351

theorem OMA.solution : type_of% @OMA.S_mo_122351.main :=
  ⟨fun _ _ h C => OMA.P_mo_122351.general h C, fun _ _ _ => OMA.P_mo_122351.core,
    OMA.P_mo_122351.witness⟩
