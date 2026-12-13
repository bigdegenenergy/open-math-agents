import OMAStatements.S_mo_472789

open OMA.S_mo_472789

namespace OMA.P_mo_472789

variable {S : SiteData} {G : GroupSheaf S} {T U V : S.Obj}
variable {E F : GTorsor G T} {f : S.Hom U T}

theorem mor_ext {p q : LocalTorsorMor E F f}
    (h : ∀ W (k : S.Hom W U) (kf : S.Hom W T) (e : S.comp k f = kf) x,
      p.map k e x = q.map k e x) : p = q := by
  cases p
  cases q
  congr
  funext W k kf e x
  exact h W k kf e x

theorem map_eq (p : LocalTorsorMor E F f) {k l : S.Hom V U}
    (h : k = l) {v : S.Hom V T} (hk : S.comp k f = v) (hl : S.comp l f = v)
    (x : E.presheaf.Sect v) : p.map k hk x = p.map l hl x := by
  subst l
  rfl

noncomputable def diff (E : GTorsor G T) {v : S.Hom V T} (x y : E.presheaf.Sect v) : G.Sect V :=
  Classical.choose (E.act_surj x y)

theorem diff_spec (E : GTorsor G T) {v : S.Hom V T} (x y : E.presheaf.Sect v) :
    E.act x (diff E x y) = y := Classical.choose_spec (E.act_surj x y)

theorem diff_nat (E : GTorsor G T) {v : S.Hom V T} (k : S.Hom U V)
    {w : S.Hom U T} (hk : S.comp k v = w) (x y : E.presheaf.Sect v) :
    diff E (E.presheaf.res k hk x) (E.presheaf.res k hk y) = G.res k (diff E x y) := by
  apply E.act_inj (E.presheaf.res k hk x)
  rw [diff_spec, ← E.act_nat, diff_spec]

def ev (p : LocalTorsorMor E F f) (x : E.presheaf.Sect f) : F.presheaf.Sect f :=
  p.map (S.id U) (S.id_comp f) x

theorem ev_nat (p : LocalTorsorMor E F f) (k : S.Hom V U) {w : S.Hom V T}
    (hk : S.comp k f = w) (x : E.presheaf.Sect f) :
    p.map k hk (E.presheaf.res k hk x) = F.presheaf.res k hk (ev p x) :=
  p.map_nat k (S.comp_id k) hk (S.id_comp f) x

theorem ev_res {g : S.Hom V T} (k : S.Hom U V) (hk : S.comp k g = f)
    (p : LocalTorsorMor E F g) (x : E.presheaf.Sect g) :
    ev (resLocalTorsorMor k hk p) (E.presheaf.res k hk x) =
      F.presheaf.res k hk (ev p x) :=
  (map_eq p (S.id_comp k) _ hk _).trans (ev_nat p k hk x)

noncomputable def build (x : E.presheaf.Sect f) (y : F.presheaf.Sect f) : LocalTorsorMor E F f where
  map := fun {_} k {_} hk z => F.act (F.presheaf.res k hk y) (diff E (E.presheaf.res k hk x) z)
  map_nat := by
    intro W Z k l w v m hm hk hl z
    subst k
    have hmv : S.comp m v = w := by rw [← hl, ← S.comp_assoc, hk]
    rw [F.act_nat, ← diff_nat E m hmv, E.presheaf.res_comp, F.presheaf.res_comp]
  map_act := by
    intro W k w hk z a
    rw [F.act_mul]
    congr 1
    apply E.act_inj (E.presheaf.res k hk x)
    rw [diff_spec, ← E.act_mul, diff_spec]

theorem ev_build (x : E.presheaf.Sect f) (y : F.presheaf.Sect f) :
    ev (build x y) x = y := by
  simp only [ev, build, E.presheaf.res_id, F.presheaf.res_id]
  have h : diff E x x = G.one := E.act_inj x ((diff_spec E x x).trans (E.act_one x).symm)
  rw [h, F.act_one]

theorem ev_inj (x : E.presheaf.Sect f) {p q : LocalTorsorMor E F f}
    (h : ev p x = ev q x) : p = q := by
  apply mor_ext
  intro W k w hk z
  obtain ⟨a, rfl⟩ := E.act_surj (E.presheaf.res k hk x) z
  rw [p.map_act, q.map_act, ev_nat, ev_nat, h]

noncomputable def localIso (u : S.Hom U T) (x : E.presheaf.Sect u) (y : F.presheaf.Sect u) :
    PresheafIso (pullbackPresheaf (isomPresheaf E F) u) (groupPresheaf G U) where
  toFun k p := diff F (F.presheaf.res k rfl y) (ev p (E.presheaf.res k rfl x))
  invFun k a := build (E.presheaf.res k rfl x) (F.act (F.presheaf.res k rfl y) a)
  toFun_nat := by
    intro W Z k l m hm p
    subst k
    change LocalTorsorMor E F (S.comp l u) at p
    dsimp only [pullbackPresheaf, isomPresheaf, groupPresheaf]
    rw [← E.presheaf.res_comp, ev_res, ← F.presheaf.res_comp, diff_nat] <;> first | exact (S.comp_assoc m l u).symm | rfl
  invFun_nat := by
    intro W Z k l m hm a
    subst k
    change G.Sect Z at a
    dsimp only [pullbackPresheaf, isomPresheaf, groupPresheaf]
    apply ev_inj (E.presheaf.res (S.comp m _) rfl x)
    rw [← E.presheaf.res_comp, ev_res, ev_build, ev_build, F.act_nat, F.presheaf.res_comp] <;> first | exact (S.comp_assoc m l u).symm | rfl
  left_inv k p := ev_inj (E.presheaf.res k rfl x) (by rw [ev_build, diff_spec])
  right_inv k a := by
    change diff F _ (ev (build _ _) _) = a
    rw [ev_build]
    apply F.act_inj
    exact diff_spec F _ _

def trivialIso (T : S.Obj) :
    PresheafIso (isomPresheaf (trivialTorsor G T) (trivialTorsor G T))
      (groupPresheaf G T) where
  toFun _ p := ev p G.one
  invFun := by
    intro U f a
    change G.Sect U at a
    refine { map := fun {_} k {_} _ z => G.mul (G.res k a) z
             map_nat := ?_
             map_act := ?_ }
    · intro W Z k l w z m hm hk hl x
      change G.Sect Z at x
      change G.mul (G.res k a) (G.res m x) = G.res m (G.mul (G.res l a) x)
      rw [G.res_mul, G.res_comp, hm]
    · intro W k w hk x b
      exact (G.mul_assoc (G.res k a) x b).symm
  toFun_nat m hm p := by
    change ev (resLocalTorsorMor m hm p) G.one = G.res m (ev p G.one)
    simpa only [groupPresheaf, trivialTorsor, G.res_one] using ev_res m hm p G.one
  invFun_nat := by
    intro X Y f g m hm a
    change G.Sect Y at a
    apply mor_ext
    intro W k w hk z
    change G.Sect W at z
    change G.mul (G.res k (G.res m a)) z = G.mul (G.res (S.comp k m) a) z
    rw [G.res_comp]
  left_inv := by
    intro U f p
    change LocalTorsorMor (trivialTorsor G T) (trivialTorsor G T) f at p
    apply ev_inj G.one
    let v : G.Sect U := ev p G.one
    exact (congrArg (fun a : G.Sect U => G.mul a G.one) (G.res_id v)).trans (G.mul_one v)
  right_inv := by
    intro U f a
    change G.Sect U at a
    change G.mul (G.res (S.id _) a) G.one = a
    rw [G.res_id, G.mul_one]

theorem local_exists (E F : GTorsor G T) :
    ∃ (U : S.Obj) (u : S.Hom U T), S.isFppfCover u ∧
      Nonempty (E.presheaf.Sect u) ∧ Nonempty (F.presheaf.Sect u) := by
  obtain ⟨U, u, hu, ⟨x⟩⟩ := E.fppf_nonempty
  obtain ⟨V, v, hv, ⟨y⟩⟩ := F.fppf_nonempty
  obtain ⟨W, p, q, hpq, hq⟩ := S.fppf_pullback u v hu
  exact ⟨W, S.comp q v, S.fppf_comp hq hv, ⟨E.presheaf.res p hpq x⟩, ⟨F.presheaf.res q rfl y⟩⟩

def shift (hc : isCommutativeGroupSheaf G) (p : LocalTorsorMor E F f) (a : G.Sect U) :
    LocalTorsorMor E F f where
  map := fun {_} k {_} hk x => F.act (p.map k hk x) (G.res k a)
  map_nat m hm hk₁ hk₂ x := by
    rw [p.map_nat m hm hk₁ hk₂, F.act_nat]
    congr 1
    exact (congrArg (fun k => G.res k a) hm.symm).trans (G.res_comp m _ a).symm
  map_act := by
    intro W k w hk x b
    rw [p.map_act, F.act_mul, F.act_mul, hc _ b]

noncomputable def cmp (p q : LocalTorsorMor E F f) (k : S.Hom V U) {v : S.Hom V T}
    (hk : S.comp k f = v) (x : E.presheaf.Sect v) : G.Sect V :=
  diff F (p.map k hk x) (q.map k hk x)

theorem cmp_indep (hc : isCommutativeGroupSheaf G) (p q : LocalTorsorMor E F f)
    (k : S.Hom V U) {v : S.Hom V T} (hk : S.comp k f = v)
    (x y : E.presheaf.Sect v) : cmp p q k hk x = cmp p q k hk y := by
  obtain ⟨a, rfl⟩ := E.act_surj x y
  unfold cmp
  rw [p.map_act, q.map_act]
  symm
  apply F.act_inj (F.act (p.map k hk x) a)
  rw [diff_spec, F.act_mul, hc _ a, ← F.act_mul, diff_spec]

theorem cmp_nat (p q : LocalTorsorMor E F f) {W : S.Obj}
    (m : S.Hom W V) {k : S.Hom V U} {l : S.Hom W U} (hm : S.comp m k = l)
    {v : S.Hom V T} {w : S.Hom W T} (hk : S.comp k f = v) (hl : S.comp l f = w)
    (x : E.presheaf.Sect v) :
    cmp p q l hl (E.presheaf.res m (by rw [← hk, ← S.comp_assoc, hm, hl]) x) =
      G.res m (cmp p q k hk x) := by
  unfold cmp
  rw [p.map_nat m hm hl hk, q.map_nat m hm hl hk, diff_nat]

theorem cmp_eq (hc : isCommutativeGroupSheaf G) (p q : LocalTorsorMor E F f)
    {k l : S.Hom V U} (h : k = l) {v : S.Hom V T} (hk : S.comp k f = v)
    (hl : S.comp l f = v) (x y : E.presheaf.Sect v) :
    cmp p q k hk x = cmp p q l hl y := by
  subst l
  exact cmp_indep hc p q k hk x y

theorem cover_point (E : GTorsor G T) (f : S.Hom U T) :
    ∃ (V : S.Obj) (u : S.Hom V U), S.isFppfCover u ∧ Nonempty (E.presheaf.Sect (S.comp u f)) := by
  obtain ⟨W, w, hw, ⟨x⟩⟩ := E.fppf_nonempty
  obtain ⟨V, v, u, hvu, hu⟩ := S.fppf_pullback w f hw
  exact ⟨V, u, hu, ⟨E.presheaf.res v hvu x⟩⟩

theorem shift_surj (hc : isCommutativeGroupSheaf G) (p q : LocalTorsorMor E F f) :
    ∃ a : G.Sect U, shift hc p a = q := by
  obtain ⟨V, u, hu, ⟨x⟩⟩ := cover_point E f
  let b := cmp p q u rfl x
  have hb {W : S.Obj} (i j : S.Hom W V) (h : S.comp i u = S.comp j u) :
      G.res i b = G.res j b := by
    rw [← cmp_nat p q i rfl rfl rfl x, ← cmp_nat p q j rfl rfl (congrArg (fun k => S.comp k f) h.symm) x]
    exact cmp_eq hc p q h _ _ _ _
  obtain ⟨a, ha⟩ := G.sheaf_glue u b hu hb
  refine ⟨a, mor_ext ?_⟩
  intro W k w hk z
  obtain ⟨X, i, j, h, hj⟩ := S.fppf_pullback u k hu
  have hh : S.comp (S.comp i u) f = S.comp (S.comp j k) f :=
    congrArg (fun l => S.comp l f) h
  have hcmp : G.res k a = cmp p q k hk z := by
    apply G.sheaf_sep j _ _ hj
    rw [G.res_comp, ← h, ← G.res_comp, ha, ← cmp_nat p q j rfl hk rfl z,
      ← cmp_nat p q i rfl rfl hh x]
    exact cmp_eq hc p q h _ _ _ _
  change F.act (p.map k hk z) (G.res k a) = q.map k hk z
  rw [hcmp]
  exact diff_spec F _ _

def isomTorsor (hc : isCommutativeGroupSheaf G) (E F : GTorsor G T) : GTorsor G T where
  presheaf := isomPresheaf E F
  act := shift hc
  act_one p := by
    apply mor_ext
    intro W k w hk x
    change F.act (p.map k hk x) (G.res k G.one) = _
    rw [G.res_one, F.act_one]
  act_mul p a b := by
    apply mor_ext
    intro W k w hk x
    change F.act (F.act (p.map k hk x) (G.res k a)) (G.res k b) =
      F.act (p.map k hk x) (G.res k (G.mul a b))
    rw [F.act_mul, G.res_mul]
  act_nat m hm p a := by
    apply mor_ext
    intro W k w hk x
    change F.act (p.map (S.comp k m) _ x) (G.res (S.comp k m) a) =
      F.act (p.map (S.comp k m) _ x) (G.res k (G.res m a))
    rw [G.res_comp]
  act_inj := by
    intro W w p a b h
    obtain ⟨V, u, hu, ⟨x⟩⟩ := cover_point E w
    apply G.sheaf_sep u _ _ hu
    apply F.act_inj (p.map u rfl x)
    exact congrArg (fun q : LocalTorsorMor E F _ => q.map u rfl x) h
  act_surj p q := shift_surj hc p q
  fppf_nonempty := by
    obtain ⟨U, u, hu, ⟨x⟩, ⟨y⟩⟩ := local_exists E F
    exact ⟨U, u, hu, ⟨build x y⟩⟩

end OMA.P_mo_472789

open OMA.P_mo_472789

theorem OMA.solution : type_of% @OMA.S_mo_472789.main := by
  intro S P G
  have proper_iff : isSeparatedBG P G ↔ P.isProper S.base (groupPresheaf G S.base) := by
    constructor
    · intro h
      let e := trivialIso (G := G) S.base
      exact P.proper_of_iso ⟨e.invFun, e.toFun, e.invFun_nat, e.toFun_nat,
        e.right_inv, e.left_inv⟩ (h _ _ _)
    · intro h T E F
      obtain ⟨U, u, hu, ⟨x⟩, ⟨y⟩⟩ := local_exists E F
      exact P.proper_fppf_local u _ hu (P.proper_of_iso (localIso u x y)
        (P.proper_base_change (S.toBase U) _ h))
  refine ⟨fun T => ⟨trivialIso T⟩, ?_, fun hc T E F => ⟨isomTorsor hc E F, rfl⟩, proper_iff, ?_⟩
  · intro T E F
    obtain ⟨U, u, hu, ⟨x⟩, ⟨y⟩⟩ := local_exists E F
    exact ⟨U, u, hu, ⟨localIso u x y⟩⟩
  · rintro ⟨hc, hp⟩
    have h := proper_iff.mpr hp
    exact ⟨h, fun T E F => ⟨h T E F, isomTorsor hc E F, rfl⟩⟩
