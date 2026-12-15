import OMAStatements.S_mo_451766
import Mathlib.Order.Zorn
import Mathlib.Data.Finset.Fold

open OMA.S_mo_451766

namespace OMA.P_mo_451766

/-! ### Basic AbGrp and AbHom lemmas -/

lemma abHom_ext {A B : AbGrp} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

lemma add_zero (A : AbGrp) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

lemma add_right_neg (A : AbGrp) (a : A.Carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

lemma neg_zero (A : AbGrp) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [add_zero] at h
  exact h

lemma add_left_cancel {A : AbGrp} {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

lemma neg_neg (A : AbGrp) (a : A.Carrier) : A.neg (A.neg a) = a := by
  apply add_left_cancel (a := A.neg a)
  rw [add_right_neg, A.add_left_neg]

lemma neg_add (A : AbGrp) (a b : A.Carrier) : A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply add_left_cancel (a := A.add a b)
  rw [add_right_neg]
  rw [A.add_assoc, ← A.add_assoc b (A.neg a) (A.neg b), A.add_comm b (A.neg a),
      A.add_assoc (A.neg a) b (A.neg b), add_right_neg, add_zero, add_right_neg]

lemma sub_eq_zero (A : AbGrp) (a b : A.Carrier) : A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => A.add t b) h
    rw [A.add_assoc, A.add_left_neg, add_zero, A.zero_add] at h1
    exact h1
  · intro h; subst h; exact add_right_neg A a

lemma add_comm_4 (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b c d, A.add_comm b c, A.add_assoc c b d, ← A.add_assoc]

lemma map_zero {A B : AbGrp} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply add_left_cancel (a := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, add_zero]

lemma map_neg {A B : AbGrp} (f : AbHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply add_left_cancel (a := f.toFun a)
  rw [← f.map_add, add_right_neg, add_right_neg, map_zero]

lemma abHom_comp_assoc {A B C D : AbGrp} (h : AbHom C D) (g : AbHom B C) (f : AbHom A B) :
    AbHom.comp (AbHom.comp h g) f = AbHom.comp h (AbHom.comp g f) := by
  apply abHom_ext; intro x; rfl

lemma abHom_id_comp {A B : AbGrp} (f : AbHom A B) : AbHom.comp (AbHom.id B) f = f := by
  apply abHom_ext; intro x; rfl

lemma abHom_comp_id {A B : AbGrp} (f : AbHom A B) : AbHom.comp f (AbHom.id A) = f := by
  apply abHom_ext; intro x; rfl

/-! ### Finset fold helpers for AbGrp -/

lemma fold_union_right {ι : Type} [DecidableEq ι] (T : AbGrp) (f : ι → T.Carrier) (s t : Finset ι)
    [Std.Commutative T.add] [Std.Associative T.add]
    (ht : ∀ i ∈ t, i ∉ s → f i = T.zero) :
    (s ∪ t).fold T.add T.zero f = s.fold T.add T.zero f := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hsub : ∀ i ∈ t, i ∉ s → f i = T.zero := fun i hi his =>
      ht i (Finset.mem_insert_of_mem hi) his
    by_cases has : a ∈ s
    · have heq : s ∪ insert a t = s ∪ t := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; constructor
        · rintro (hx | rfl | hx); exact Or.inl hx; exact Or.inl has; exact Or.inr hx
        · rintro (hx | hx); exact Or.inl hx; exact Or.inr (Or.inr hx)
      rw [heq]; exact ih hsub
    · have ha_notin : a ∉ s ∪ t := by
        simp only [Finset.mem_union, not_or]; exact ⟨has, ha⟩
      have heq : s ∪ insert a t = insert a (s ∪ t) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [heq, Finset.fold_insert ha_notin, ht a (Finset.mem_insert_self a t) has,
          T.zero_add, ih hsub]

lemma fold_eq_of_subset {ι : Type} (T : AbGrp) (f : ι → T.Carrier) (s t : Finset ι)
    [Std.Commutative T.add] [Std.Associative T.add]
    (h1 : ∀ i, i ∉ s → f i = T.zero) (h2 : ∀ i, i ∉ t → f i = T.zero) :
    s.fold T.add T.zero f = t.fold T.add T.zero f := by
  classical
  have hs := fold_union_right T f s t (fun i _ his => h1 i his)
  have ht := fold_union_right T f t s (fun i _ hit => h2 i hit)
  rw [Finset.union_comm] at ht
  rw [← hs, ht]

lemma fold_add_dist {ι : Type} (T : AbGrp) (f g : ι → T.Carrier) (s : Finset ι)
    [Std.Commutative T.add] [Std.Associative T.add] :
    s.fold T.add T.zero (fun i => T.add (f i) (g i)) =
      T.add (s.fold T.add T.zero f) (s.fold T.add T.zero g) := by
  have h := Finset.fold_op_distrib (op := T.add) (s := s) (f := f) (g := g) (b₁ := T.zero) (b₂ := T.zero)
  rw [T.zero_add] at h
  exact h

lemma fold_map_hom {ι : Type} {T U : AbGrp} (φ : AbHom T U) (f : ι → T.Carrier) (s : Finset ι)
    [Std.Commutative T.add] [Std.Associative T.add]
    [Std.Commutative U.add] [Std.Associative U.add] :
    φ.toFun (s.fold T.add T.zero f) = s.fold U.add U.zero (fun i => φ.toFun (f i)) := by
  have h := Finset.fold_hom (op := T.add) (op' := U.add) (s := s) (f := f) (b := T.zero) (m := φ.toFun) φ.map_add
  rw [map_zero φ] at h
  exact h.symm

lemma fold_single {ι : Type} (T : AbGrp) (f : ι → T.Carrier) (s : Finset ι) (i : ι)
    [Std.Commutative T.add] [Std.Associative T.add]
    (hs : ∀ j, j ∉ s → f j = T.zero) (hi : ∀ j, j ≠ i → f j = T.zero) :
    s.fold T.add T.zero f = f i := by
  classical
  rw [fold_eq_of_subset T f s {i} hs (fun j hj => hi j (by simpa using hj))]
  simp [add_zero]

/-! ### Part 1: Exact splitting characterization -/

lemma part1 {Obj : Type 1} {Hom : Obj → Obj → Type}
    (C : CofiberCategory Obj Hom) (h : KainenHomologyFunctor C)
    {A X B : Obj} (f : Hom A X) (g : Hom X B)
    (hcof : C.CofiberSeq f g) :
    IsWeakCokernel (h.map f) (h.map g) ↔ ImageSplits (h.map g) := by
  have hex := h.exact_on_cofiber hcof
  constructor
  · intro hwc
    let u : AbHom (h.obj X) (imageSubgroup (h.map g)) :=
      { toFun := fun x => ⟨(h.map g).toFun x, ⟨x, rfl⟩⟩
        map_add := fun x y => Subtype.ext ((h.map g).map_add x y) }
    have hcomp0 : AbHom.comp u (h.map f) = AbHom.zero (h.obj A) (imageSubgroup (h.map g)) := by
      apply abHom_ext
      intro a
      apply Subtype.ext
      exact (hex ((h.map f).toFun a)).mpr ⟨a, rfl⟩
    obtain ⟨r, hr⟩ := hwc.2 (imageSubgroup (h.map g)) u hcomp0
    refine ⟨r, abHom_ext fun b => ?_⟩
    rcases b with ⟨y, ⟨x, hx⟩⟩
    have hrx : r.toFun ((h.map g).toFun x) = u.toFun x :=
      congrArg (fun φ : AbHom (h.obj X) (imageSubgroup (h.map g)) => φ.toFun x) hr
    apply Subtype.ext
    show (r.toFun y).val = y
    rw [← hx, hrx]
  · rintro ⟨r, hr⟩
    refine ⟨?_, ?_⟩
    · apply abHom_ext
      intro a
      exact (hex ((h.map f).toFun a)).mpr ⟨a, rfl⟩
    · intro T u hu
      have hwd : ∀ x1 x2 : (h.obj X).Carrier,
          (h.map g).toFun x1 = (h.map g).toFun x2 → u.toFun x1 = u.toFun x2 := by
        intro x1 x2 hgx
        have hdiff0 : (h.map g).toFun ((h.obj X).add x1 ((h.obj X).neg x2)) = (h.obj B).zero := by
          rw [(h.map g).map_add, map_neg, hgx, add_right_neg]
        obtain ⟨a, ha⟩ := (hex _).mp hdiff0
        have hu0 : u.toFun ((h.obj X).add x1 ((h.obj X).neg x2)) = T.zero := by
          rw [← ha]
          exact congrArg (fun φ : AbHom (h.obj A) T => φ.toFun a) hu
        rw [u.map_add, map_neg, sub_eq_zero] at hu0
        exact hu0
      let uBar : AbHom (imageSubgroup (h.map g)) T :=
        { toFun := fun b => u.toFun (Classical.choose b.property)
          map_add := fun b1 b2 => by
            let x1 := Classical.choose b1.property
            let x2 := Classical.choose b2.property
            let x12 := Classical.choose (AbGrp.add (imageSubgroup (h.map g)) b1 b2).property
            have hx1 : (h.map g).toFun x1 = b1.val := Classical.choose_spec b1.property
            have hx2 : (h.map g).toFun x2 = b2.val := Classical.choose_spec b2.property
            have hx12 : (h.map g).toFun x12 = (h.obj B).add b1.val b2.val :=
              Classical.choose_spec (AbGrp.add (imageSubgroup (h.map g)) b1 b2).property
            have hsame : (h.map g).toFun x12 = (h.map g).toFun ((h.obj X).add x1 x2) := by
              rw [hx12, (h.map g).map_add, hx1, hx2]
            rw [hwd x12 ((h.obj X).add x1 x2) hsame, u.map_add] }
      refine ⟨AbHom.comp uBar r, abHom_ext fun x => ?_⟩
      let b : (imageSubgroup (h.map g)).Carrier := ⟨(h.map g).toFun x, ⟨x, rfl⟩⟩
      have hrb : r.toFun ((h.map g).toFun x) = b :=
        congrArg (fun φ : AbHom (imageSubgroup (h.map g)) (imageSubgroup (h.map g)) => φ.toFun b) hr
      show uBar.toFun (r.toFun ((h.map g).toFun x)) = u.toFun x
      rw [hrb]
      exact hwd (Classical.choose b.property) x (Classical.choose_spec b.property)

/-! ### Part 2: F2-valued homology functors split all image inclusions -/

lemma f2_image_splits {Obj : Type 1} {Hom : Obj → Obj → Type}
    (C : CofiberCategory Obj Hom) (h : KainenHomologyFunctor C)
    (hf2 : IsF2Valued h)
    {X B : Obj} (g : Hom X B) :
    ImageSplits (h.map g) := by
  let G := h.obj B
  have h2 : ∀ x : G.Carrier, G.add x x = G.zero := hf2 B
  have hneg_self : ∀ x : G.Carrier, G.neg x = x := by
    intro x
    apply add_left_cancel (a := x)
    rw [add_right_neg, h2]
  let P : G.Carrier → Prop := fun b => ∃ x : (h.obj X).Carrier, (h.map g).toFun x = b
  have hP0 : P G.zero := ⟨(h.obj X).zero, map_zero (h.map g)⟩
  have hPadd : ∀ a b, P a → P b → P (G.add a b) := by
    rintro a b ⟨x1, hx1⟩ ⟨x2, hx2⟩
    exact ⟨(h.obj X).add x1 x2, by rw [(h.map g).map_add, hx1, hx2]⟩
  let S : Set (Set G.Carrier) :=
    { K | G.zero ∈ K ∧ (∀ x y, x ∈ K → y ∈ K → G.add x y ∈ K) ∧ (∀ x ∈ K, P x → x = G.zero) }
  have h0_mem : ({G.zero} : Set G.Carrier) ∈ S := by
    refine ⟨rfl, ?_, ?_⟩
    · rintro x y rfl rfl; simp [G.zero_add]
    · rintro x rfl _; rfl
  have hzorn : ∃ K, ({G.zero} : Set G.Carrier) ⊆ K ∧ Maximal (· ∈ S) K := by
    refine zorn_subset_nonempty S (fun c hcS hcChain hcNe => ?_) {G.zero} h0_mem
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun _ hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨s, hs⟩ := hcNe
      exact Set.mem_sUnion.mpr ⟨s, hs, (hcS hs).1⟩
    · rintro x y ⟨sx, hsx, hx⟩ ⟨sy, hsy, hy⟩
      rcases hcChain.total hsx hsy with hxy | hyx
      · exact Set.mem_sUnion.mpr ⟨sy, hsy, (hcS hsy).2.1 x y (hxy hx) hy⟩
      · exact Set.mem_sUnion.mpr ⟨sx, hsx, (hcS hsx).2.1 x y hx (hyx hy)⟩
    · rintro x ⟨s, hs, hx⟩ hPx
      exact (hcS hs).2.2 x hx hPx
  obtain ⟨K, _, hKmax⟩ := hzorn
  have hK := hKmax.prop
  have hspan : ∀ b : G.Carrier, ∃ p, P p ∧ ∃ k ∈ K, G.add k p = b := by
    intro b
    by_contra hnot
    let K' : Set G.Carrier := { x | x ∈ K ∨ ∃ k ∈ K, x = G.add k b }
    have hK' : K' ∈ S := by
      refine ⟨Or.inl hK.1, ?_, ?_⟩
      · rintro x y (hx | ⟨kx, hkx, rfl⟩) (hy | ⟨ky, hky, rfl⟩)
        · exact Or.inl (hK.2.1 x y hx hy)
        · exact Or.inr ⟨G.add x ky, hK.2.1 x ky hx hky, (G.add_assoc x ky b).symm⟩
        · refine Or.inr ⟨G.add kx y, hK.2.1 kx y hkx hy, ?_⟩
          rw [G.add_assoc kx b y, G.add_comm b y, ← G.add_assoc kx y b]
        · refine Or.inl ?_
          rw [add_comm_4 G kx b ky b, h2 b, add_zero]
          exact hK.2.1 kx ky hkx hky
      · rintro x (hx | ⟨kx, hkx, rfl⟩) hPx
        · exact hK.2.2 x hx hPx
        · exfalso; apply hnot
          refine ⟨G.add kx b, hPx, kx, hkx, ?_⟩
          rw [← G.add_assoc, h2 kx, G.zero_add]
    have hKK' : K ⊆ K' := fun x hx => Or.inl hx
    have hbK' : b ∈ K' := Or.inr ⟨G.zero, hK.1, (G.zero_add b).symm⟩
    have hK'K : K' ⊆ K := hKmax.2 hK' hKK'
    exact hnot ⟨G.zero, hP0, b, hK'K hbK', add_zero G b⟩
  have huniq : ∀ b p1 p2, P p1 → P p2 →
      (∃ k1 ∈ K, G.add k1 p1 = b) → (∃ k2 ∈ K, G.add k2 p2 = b) → p1 = p2 := by
    rintro b p1 p2 hp1 hp2 ⟨k1, hk1, h1⟩ ⟨k2, hk2, h2eq⟩
    have heq : G.add k1 p1 = G.add k2 p2 := h1.trans h2eq.symm
    have hdiff : G.add k1 k2 = G.add p1 p2 := by
      have h' := congrArg (fun t => G.add (G.add k2 t) p1) heq
      have lhs_eq : G.add (G.add k2 (G.add k1 p1)) p1 = G.add k1 k2 := by
        rw [G.add_assoc k2 (G.add k1 p1) p1, G.add_assoc k1 p1 p1,
            h2 p1, add_zero, G.add_comm k2 k1]
      have rhs_eq : G.add (G.add k2 (G.add k2 p2)) p1 = G.add p1 p2 := by
        rw [← G.add_assoc k2 k2 p2, h2 k2, G.zero_add, G.add_comm p2 p1]
      rw [lhs_eq, rhs_eq] at h'
      exact h'
    have hp12 : G.add p1 p2 ∈ K := by
      rw [← hdiff]; exact hK.2.1 k1 k2 hk1 hk2
    have hz := hK.2.2 (G.add p1 p2) hp12 (hPadd p1 p2 hp1 hp2)
    rw [← hneg_self p2, sub_eq_zero] at hz
    exact hz
  let rFun : G.Carrier → (imageSubgroup (h.map g)).Carrier := fun b =>
    ⟨Classical.choose (hspan b), (Classical.choose_spec (hspan b)).1⟩
  have hrAdd : ∀ b1 b2 : G.Carrier,
      rFun (G.add b1 b2) = (imageSubgroup (h.map g)).add (rFun b1) (rFun b2) := by
    intro b1 b2
    apply Subtype.ext
    have hs1 := Classical.choose_spec (hspan b1)
    have hs2 := Classical.choose_spec (hspan b2)
    have hs12 := Classical.choose_spec (hspan (G.add b1 b2))
    obtain ⟨k1, hk1, hkp1⟩ := hs1.2
    obtain ⟨k2, hk2, hkp2⟩ := hs2.2
    refine huniq (G.add b1 b2) _ (G.add (rFun b1).val (rFun b2).val) hs12.1 (hPadd _ _ hs1.1 hs2.1) hs12.2 ?_
    refine ⟨G.add k1 k2, hK.2.1 k1 k2 hk1 hk2, ?_⟩
    rw [add_comm_4 G k1 k2 (rFun b1).val (rFun b2).val, hkp1, hkp2]
  refine ⟨⟨rFun, hrAdd⟩, abHom_ext fun b => ?_⟩
  apply Subtype.ext
  have hs := Classical.choose_spec (hspan b.val)
  exact huniq b.val _ b.val hs.1 b.property hs.2 ⟨G.zero, hK.1, G.zero_add b.val⟩

lemma part2 {Obj : Type 1} {Hom : Obj → Obj → Type}
    (C : CofiberCategory Obj Hom) (h : KainenHomologyFunctor C)
    (hf2 : IsF2Valued h)
    {A X B : Obj} (f : Hom A X) (g : Hom X B)
    (hcof : C.CofiberSeq f g) :
    ImageSplits (h.map g) ∧ IsWeakCokernel (h.map f) (h.map g) := by
  have his := f2_image_splits C h hf2 g
  exact ⟨his, (part1 C h f g hcof).mpr his⟩

/-! ### Standard Homotopy Category K(Ab) -/

def grpCast (G : Int → AbGrp) {m n : Int} (h : m = n) : AbHom (G m) (G n) where
  toFun := fun x => h ▸ x
  map_add := fun x y => by cases h; rfl

lemma fn_cast_apply {A B : ChainComplex} (f : ChainMap A B) {m n : Int} (h : m = n)
    (x : (A.grp n).Carrier) :
    h ▸ (f.fn m).toFun (h.symm ▸ x) = (f.fn n).toFun x := by
  cases h; rfl

lemma d_cast_apply (A : ChainComplex) {m n : Int} (h : m = n) (x : (A.grp n).Carrier) :
    (congrArg (· - 1) h) ▸ (A.d m).toFun (h.symm ▸ x) = (A.d n).toFun x := by
  cases h; rfl

lemma d_cast_in (A : ChainComplex) {m n : Int} (h : m = n) (x : (A.grp m).Carrier) :
    (A.d n).toFun (h ▸ x) = (congrArg (· - 1) h) ▸ (A.d m).toFun x := by
  cases h; rfl

lemma cast_add (G : Int → AbGrp) {m n : Int} (h : m = n) (x y : (G m).Carrier) :
    h ▸ (G m).add x y = (G n).add (h ▸ x) (h ▸ y) := by
  cases h; rfl

lemma cast_neg (G : Int → AbGrp) {m n : Int} (h : m = n) (x : (G m).Carrier) :
    h ▸ (G m).neg x = (G n).neg (h ▸ x) := by
  cases h; rfl

lemma cast_zero (G : Int → AbGrp) {m n : Int} (h : m = n) :
    h ▸ (G m).zero = (G n).zero := by
  cases h; rfl

lemma cast_fn_cast {A B : ChainComplex} (f : ChainMap A B) {m n : Int} (h : m = n)
    (x : (A.grp m).Carrier) :
    (f.fn n).toFun (h ▸ x) = h ▸ (f.fn m).toFun x := by
  cases h; rfl

lemma eq_rec_cone {A X : ChainComplex} {f : ChainMap A X} {m n : Int} (h : m = n)
    (x : (X.grp m).Carrier) (a : (A.grp (m - 1)).Carrier) :
    (h ▸ ((x, a) : ((mappingCone f).grp m).Carrier)) =
      (h ▸ x, (congrArg (· - 1) h) ▸ a) := by
  cases h; rfl

lemma cast_compose {G : Int → AbGrp} {k m n : Int} (h1 : k = m) (h2 : m = n) (x : (G k).Carrier) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  cases h1; cases h2; rfl

lemma cast_proof_irrel (G : Int → AbGrp) {m n : Int} (h1 h2 : m = n) (y : (G m).Carrier) :
    h1 ▸ y = h2 ▸ y := by
  cases h1
  have : h2 = Eq.refl m := Subsingleton.elim _ _
  rw [this]

lemma chainMap_ext {A B : ChainComplex} {f g : ChainMap A B}
    (h : ∀ n x, (f.fn n).toFun x = (g.fn n).toFun x) : f = g := by
  cases f; cases g; congr; funext n; exact abHom_ext (h n)

lemma chainMap_id_comp {A B : ChainComplex} (f : ChainMap A B) :
    ChainMap.comp (ChainMap.id B) f = f :=
  chainMap_ext fun _ _ => rfl

lemma chainMap_comp_id {A B : ChainComplex} (f : ChainMap A B) :
    ChainMap.comp f (ChainMap.id A) = f :=
  chainMap_ext fun _ _ => rfl

lemma chainMap_comp_assoc {A B D E : ChainComplex}
    (h : ChainMap D E) (g : ChainMap B D) (f : ChainMap A B) :
    ChainMap.comp (ChainMap.comp h g) f = ChainMap.comp h (ChainMap.comp g f) :=
  chainMap_ext fun _ _ => rfl

lemma chainMap_comp_zero {A B D : ChainComplex} (f : ChainMap A B) :
    ChainMap.comp (ChainMap.zero B D) f = ChainMap.zero A D :=
  chainMap_ext fun _ _ => rfl

lemma chainMap_zero_comp {A B D : ChainComplex} (g : ChainMap B D) :
    ChainMap.comp g (ChainMap.zero A B) = ChainMap.zero A D :=
  chainMap_ext fun n _ => map_zero (g.fn n)

lemma chainHomotopy_refl {A B : ChainComplex} (f : ChainMap A B) : ChainHomotopy f f := by
  refine ⟨fun n => AbHom.zero (A.grp n) (B.grp (n + 1)), fun n x => ?_⟩
  rw [add_right_neg]
  change (B.grp n).zero = (B.grp n).add
    ((Int.add_sub_cancel n 1) ▸ (B.d (n + 1)).toFun (B.grp (n + 1)).zero)
    ((Int.sub_add_cancel n 1) ▸ (B.grp (n - 1 + 1)).zero)
  rw [map_zero, cast_zero B.grp, cast_zero B.grp, (B.grp n).zero_add]

lemma chainHomotopy_symm {A B : ChainComplex} {f g : ChainMap A B}
    (h : ChainHomotopy f g) : ChainHomotopy g f := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n =>
    { toFun := fun x => (B.grp (n + 1)).neg ((s n).toFun x)
      map_add := fun x y => by rw [(s n).map_add, neg_add] },
    fun n x => ?_⟩
  have h1 := congrArg (B.grp n).neg (hs n x)
  rw [neg_add, neg_neg, (B.grp n).add_comm] at h1
  rw [h1, neg_add]
  congr 1
  · rw [map_neg, cast_neg B.grp]
  · rw [cast_neg B.grp]

lemma chainHomotopy_trans {A B : ChainComplex} {f g k : ChainMap A B}
    (h1 : ChainHomotopy f g) (h2 : ChainHomotopy g k) : ChainHomotopy f k := by
  obtain ⟨s1, hs1⟩ := h1
  obtain ⟨s2, hs2⟩ := h2
  refine ⟨fun n =>
    { toFun := fun x => (B.grp (n + 1)).add ((s1 n).toFun x) ((s2 n).toFun x)
      map_add := fun x y => by rw [(s1 n).map_add, (s2 n).map_add, add_comm_4] },
    fun n x => ?_⟩
  have hsum : (B.grp n).add ((f.fn n).toFun x) ((B.grp n).neg ((k.fn n).toFun x)) =
      (B.grp n).add
        ((B.grp n).add ((f.fn n).toFun x) ((B.grp n).neg ((g.fn n).toFun x)))
        ((B.grp n).add ((g.fn n).toFun x) ((B.grp n).neg ((k.fn n).toFun x))) := by
    rw [(B.grp n).add_assoc, ← (B.grp n).add_assoc ((B.grp n).neg ((g.fn n).toFun x)),
        (B.grp n).add_left_neg, (B.grp n).zero_add]
  rw [hsum, hs1 n x, hs2 n x]
  dsimp only
  rw [(B.d (n + 1)).map_add, cast_add B.grp, cast_add B.grp, add_comm_4]

lemma chainHomotopy_comp_left {A B D : ChainComplex} (k : ChainMap B D)
    {f g : ChainMap A B} (h : ChainHomotopy f g) :
    ChainHomotopy (ChainMap.comp k f) (ChainMap.comp k g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => AbHom.comp (k.fn (n + 1)) (s n), fun n x => ?_⟩
  show (D.grp n).add ((k.fn n).toFun ((f.fn n).toFun x))
      ((D.grp n).neg ((k.fn n).toFun ((g.fn n).toFun x))) =
    (D.grp n).add
      ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((k.fn (n + 1)).toFun ((s n).toFun x)))
      ((Int.sub_add_cancel n 1) ▸ (k.fn (n - 1 + 1)).toFun ((s (n - 1)).toFun ((A.d n).toFun x)))
  rw [← map_neg (k.fn n), ← (k.fn n).map_add, hs n x, (k.fn n).map_add]
  congr 1
  · rw [k.comm (n + 1), cast_fn_cast k (Int.add_sub_cancel n 1)]
  · rw [cast_fn_cast k (Int.sub_add_cancel n 1)]

lemma chainHomotopy_comp_right {A B D : ChainComplex} {g1 g2 : ChainMap B D}
    (f : ChainMap A B) (h : ChainHomotopy g1 g2) :
    ChainHomotopy (ChainMap.comp g1 f) (ChainMap.comp g2 f) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => AbHom.comp (s n) (f.fn n), fun n x => ?_⟩
  show (D.grp n).add ((g1.fn n).toFun ((f.fn n).toFun x))
      ((D.grp n).neg ((g2.fn n).toFun ((f.fn n).toFun x))) =
    (D.grp n).add
      ((Int.add_sub_cancel n 1) ▸ (D.d (n + 1)).toFun ((s n).toFun ((f.fn n).toFun x)))
      ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun ((f.fn (n - 1)).toFun ((A.d n).toFun x)))
  rw [← f.comm n x]
  exact hs n ((f.fn n).toFun x)

lemma quot_mk_eq_of_equiv {α : Type*} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {x y : α} (h : Quot.mk r x = Quot.mk r y) : r x y := by
  let f : Quot r → Prop := Quot.lift (fun z => r x z)
    (fun _ _ hab => propext ⟨fun ha => htrans ha hab, fun hb => htrans hb (hsymm hab)⟩)
  have hfx : f (Quot.mk r x) := hrefl x
  rw [h] at hfx
  exact hfx

lemma quot_eq_iff_chainHomotopy {A B : ChainComplex} (f g : ChainMap A B) :
    (Quot.mk (@ChainHomotopy A B) f = Quot.mk _ g) ↔ ChainHomotopy f g :=
  ⟨quot_mk_eq_of_equiv chainHomotopy_refl chainHomotopy_symm chainHomotopy_trans, Quot.sound⟩

def stdComp {A B D : ChainComplex} (g : ChainHoHom B D) (f : ChainHoHom A B) : ChainHoHom A D :=
  Quot.lift
    (fun g0 => Quot.lift (fun f0 => Quot.mk (@ChainHomotopy A D) (ChainMap.comp g0 f0))
      (fun _ _ h => Quot.sound (chainHomotopy_comp_left g0 h)) f)
    (fun _ _ h => Quot.inductionOn f fun f0 =>
      Quot.sound (chainHomotopy_comp_right f0 h))
    g

lemma stdComp_mk {A B D : ChainComplex} (g : ChainMap B D) (f : ChainMap A B) :
    stdComp (Quot.mk (@ChainHomotopy B D) g) (Quot.mk (@ChainHomotopy A B) f) =
      Quot.mk (@ChainHomotopy A D) (ChainMap.comp g f) := rfl

lemma mappingCone_comp_zero {A X : ChainComplex} (f0 : ChainMap A X) :
    ChainHomotopy (ChainMap.comp (mappingConeIncl f0) f0) (ChainMap.zero A (mappingCone f0)) := by
  let s : ∀ n : Int, AbHom (A.grp n) ((mappingCone f0).grp (n + 1)) := fun n =>
    { toFun := fun a => ((X.grp (n + 1)).zero, (Int.add_sub_cancel n 1).symm ▸ a)
      map_add := fun a b => by
        apply Prod.ext
        · exact ((X.grp (n + 1)).zero_add _).symm
        · change (Int.add_sub_cancel n 1).symm ▸ (A.grp n).add a b =
            (A.grp (n + 1 - 1)).add ((Int.add_sub_cancel n 1).symm ▸ a) ((Int.add_sub_cancel n 1).symm ▸ b)
          exact cast_add A.grp (Int.add_sub_cancel n 1).symm a b }
  refine ⟨s, fun n a => ?_⟩
  have lhs_eq : ((mappingCone f0).grp n).add ((ChainMap.comp (mappingConeIncl f0) f0).fn n |>.toFun a)
      (((mappingCone f0).grp n).neg ((ChainMap.zero A (mappingCone f0)).fn n |>.toFun a)) =
      ((f0.fn n).toFun a, (A.grp (n - 1)).zero) := by
    apply Prod.ext
    · show (X.grp n).add ((f0.fn n).toFun a) ((X.grp n).neg (X.grp n).zero) = (f0.fn n).toFun a
      rw [neg_zero, add_zero]
    · show (A.grp (n - 1)).add (A.grp (n - 1)).zero ((A.grp (n - 1)).neg (A.grp (n - 1)).zero) =
        (A.grp (n - 1)).zero
      rw [neg_zero, (A.grp (n - 1)).zero_add]
  have h1 : (Int.add_sub_cancel n 1) ▸ ((mappingCone f0).d (n + 1)).toFun ((s n).toFun a) =
      ((f0.fn n).toFun a, (A.grp (n - 1)).neg ((A.d n).toFun a)) := by
    change (Int.add_sub_cancel n 1) ▸
      (((X.grp (n + 1 - 1)).add ((X.d (n + 1)).toFun (X.grp (n + 1)).zero)
          ((f0.fn (n + 1 - 1)).toFun ((Int.add_sub_cancel n 1).symm ▸ a)),
        (A.grp (n + 1 - 1 - 1)).neg ((A.d (n + 1 - 1)).toFun ((Int.add_sub_cancel n 1).symm ▸ a))) :
        ((mappingCone f0).grp (n + 1 - 1)).Carrier) = _
    rw [eq_rec_cone (f := f0) (Int.add_sub_cancel n 1)]
    apply Prod.ext
    · rw [map_zero (X.d (n + 1)), (X.grp (n + 1 - 1)).zero_add,
          fn_cast_apply f0 (Int.add_sub_cancel n 1) a]
    · rw [cast_neg A.grp, d_cast_apply A (Int.add_sub_cancel n 1) a]
  have h2 : (Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun ((A.d n).toFun a) =
      ((X.grp n).zero, (A.d n).toFun a) := by
    change (Int.sub_add_cancel n 1) ▸
      (((X.grp (n - 1 + 1)).zero, (Int.add_sub_cancel (n - 1) 1).symm ▸ (A.d n).toFun a) :
        ((mappingCone f0).grp (n - 1 + 1)).Carrier) = _
    rw [eq_rec_cone (f := f0) (Int.sub_add_cancel n 1)]
    apply Prod.ext
    · exact cast_zero X.grp (Int.sub_add_cancel n 1)
    · exact cast_compose (Int.add_sub_cancel (n - 1) 1).symm (congrArg (· - 1) (Int.sub_add_cancel n 1)) ((A.d n).toFun a)
  refine lhs_eq.trans (Eq.trans ?_ (congrArg₂ ((mappingCone f0).grp n).add h1.symm h2.symm))
  apply Prod.ext
  · exact (add_zero (X.grp n) _).symm
  · exact ((A.grp (n - 1)).add_left_neg ((A.d n).toFun a)).symm

lemma mappingCone_weak_cokernel {A X T : ChainComplex} (f0 : ChainMap A X) (u0 : ChainMap X T)
    (hu : ChainHomotopy (ChainMap.comp u0 f0) (ChainMap.zero A T)) :
    ∃ v0 : ChainMap (mappingCone f0) T, ChainMap.comp v0 (mappingConeIncl f0) = u0 := by
  obtain ⟨s, hs⟩ := hu
  have hs' : ∀ (n : Int) (a : (A.grp n).Carrier),
      (u0.fn n).toFun ((f0.fn n).toFun a) =
        (T.grp n).add
          ((Int.add_sub_cancel n 1) ▸ (T.d (n + 1)).toFun ((s n).toFun a))
          ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun ((A.d n).toFun a)) := by
    intro n a
    have h := hs n a
    change (T.grp n).add ((u0.fn n).toFun ((f0.fn n).toFun a)) ((T.grp n).neg (T.grp n).zero) = _ at h
    rw [neg_zero, add_zero] at h
    exact h
  refine ⟨
    { fn := fun n =>
        { toFun := fun p =>
            (T.grp n).add ((u0.fn n).toFun p.1) ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun p.2)
          map_add := fun p q => by
            let p1 : (X.grp n).Carrier := p.1
            let p2 : (A.grp (n - 1)).Carrier := p.2
            let q1 : (X.grp n).Carrier := q.1
            let q2 : (A.grp (n - 1)).Carrier := q.2
            change (T.grp n).add ((u0.fn n).toFun ((X.grp n).add p1 q1))
                ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun ((A.grp (n - 1)).add p2 q2)) =
              (T.grp n).add
                ((T.grp n).add ((u0.fn n).toFun p1) ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun p2))
                ((T.grp n).add ((u0.fn n).toFun q1) ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun q2))
            rw [(u0.fn n).map_add, (s (n - 1)).map_add, cast_add T.grp, add_comm_4] }
      comm := fun n p => by
        let p1 : (X.grp n).Carrier := p.1
        let p2 : (A.grp (n - 1)).Carrier := p.2
        change (T.d n).toFun ((T.grp n).add ((u0.fn n).toFun p1) ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun p2)) =
          (T.grp (n - 1)).add
            ((u0.fn (n - 1)).toFun ((X.grp (n - 1)).add ((X.d n).toFun p1) ((f0.fn (n - 1)).toFun p2)))
            ((Int.sub_add_cancel (n - 1) 1) ▸ (s (n - 1 - 1)).toFun ((A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun p2)))
        rw [(T.d n).map_add, u0.comm n p1,
            d_cast_in T (Int.sub_add_cancel n 1) ((s (n - 1)).toFun p2),
            (u0.fn (n - 1)).map_add, hs' (n - 1) p2,
            map_neg (s (n - 1 - 1)), cast_neg T.grp]
        have hdt : (congrArg (· - 1) (Int.sub_add_cancel n 1)) ▸ (T.d (n - 1 + 1)).toFun ((s (n - 1)).toFun p2) =
            (Int.add_sub_cancel (n - 1) 1) ▸ (T.d (n - 1 + 1)).toFun ((s (n - 1)).toFun p2) :=
          cast_proof_irrel T.grp _ _ _
        rw [hdt]
        let G := T.grp (n - 1)
        let udx := (u0.fn (n - 1)).toFun ((X.d n).toFun p1)
        let dts := (Int.add_sub_cancel (n - 1) 1) ▸ (T.d (n - 1 + 1)).toFun ((s (n - 1)).toFun p2)
        let sad := (Int.sub_add_cancel (n - 1) 1) ▸ (s (n - 1 - 1)).toFun ((A.d (n - 1)).toFun p2)
        show G.add udx dts = G.add (G.add udx (G.add dts sad)) (G.neg sad)
        rw [G.add_assoc udx (G.add dts sad) (G.neg sad),
            G.add_assoc dts sad (G.neg sad), add_right_neg, add_zero] },
    chainMap_ext fun n x => ?_⟩
  show (T.grp n).add ((u0.fn n).toFun x) ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun (A.grp (n - 1)).zero) =
    (u0.fn n).toFun x
  rw [map_zero (s (n - 1)), cast_zero T.grp, add_zero]

noncomputable def stdChainHoCat : CofiberCategory ChainComplex ChainHoHom where
  id A := Quot.mk _ (ChainMap.id A)
  comp := stdComp
  id_comp f := Quot.inductionOn f fun f0 =>
    (stdComp_mk (ChainMap.id _) f0).trans (congrArg (Quot.mk ChainHomotopy) (chainMap_id_comp f0))
  comp_id f := Quot.inductionOn f fun f0 =>
    (stdComp_mk f0 (ChainMap.id _)).trans (congrArg (Quot.mk ChainHomotopy) (chainMap_comp_id f0))
  comp_assoc h g f :=
    Quot.inductionOn h fun h0 => Quot.inductionOn g fun g0 => Quot.inductionOn f fun f0 =>
      (congrArg (stdComp · (Quot.mk ChainHomotopy f0)) (stdComp_mk h0 g0)).trans <|
        (stdComp_mk (ChainMap.comp h0 g0) f0).trans <|
        (congrArg (Quot.mk ChainHomotopy) (chainMap_comp_assoc h0 g0 f0)).trans <|
        (stdComp_mk h0 (ChainMap.comp g0 f0)).symm.trans <|
        congrArg (stdComp (Quot.mk ChainHomotopy h0)) (stdComp_mk g0 f0).symm
  zeroMor A B := Quot.mk _ (ChainMap.zero A B)
  comp_zero f := Quot.inductionOn f fun f0 =>
    (stdComp_mk (ChainMap.zero _ _) f0).trans (congrArg (Quot.mk ChainHomotopy) (chainMap_comp_zero f0))
  zero_comp g := Quot.inductionOn g fun g0 =>
    (stdComp_mk g0 (ChainMap.zero _ _)).trans (congrArg (Quot.mk ChainHomotopy) (chainMap_zero_comp g0))
  CofiberSeq {A X B} f g :=
    ∃ (f0 : ChainMap A X) (hB : B = mappingCone f0),
      f = Quot.mk _ f0 ∧ hB ▸ g = Quot.mk _ (mappingConeIncl f0)
  cofiber_is_weak_cokernel := by
    rintro A X B f g ⟨f0, hB, hf, hg⟩
    subst hB
    subst hf
    change g = Quot.mk _ (mappingConeIncl f0) at hg
    subst hg
    refine ⟨?_, ?_⟩
    · exact (stdComp_mk (mappingConeIncl f0) f0).trans (Quot.sound (mappingCone_comp_zero f0))
    · intro T u hu
      refine Quot.inductionOn u (fun u0 hu0 => ?_) hu
      have hu0' : Quot.mk (@ChainHomotopy A T) (ChainMap.comp u0 f0) = Quot.mk _ (ChainMap.zero A T) :=
        (stdComp_mk u0 f0).symm.trans hu0
      have hch : ChainHomotopy (ChainMap.comp u0 f0) (ChainMap.zero A T) :=
        (quot_eq_iff_chainHomotopy _ _).mp hu0'
      obtain ⟨v0, hv0⟩ := mappingCone_weak_cokernel f0 u0 hch
      refine ⟨Quot.mk _ v0, ?_⟩
      exact (stdComp_mk v0 (mappingConeIncl f0)).trans (congrArg (Quot.mk ChainHomotopy) hv0)
  HasCoprod ι F S inj :=
    ∀ (T : ChainComplex) (u : ∀ i, ChainHoHom (F i) T),
      ∃ h : ChainHoHom S T,
        (∀ i, stdComp h (inj i) = u i) ∧
        (∀ h' : ChainHoHom S T, (∀ i, stdComp h' (inj i) = u i) → h' = h)

lemma stdChainHoCat_isStandard : IsStandardChainHoCat stdChainHoCat :=
  ⟨fun _ => rfl, fun g0 f0 => stdComp_mk g0 f0, fun _ _ => rfl,
   fun _ _ => ⟨fun ⟨f0, hB, hf, hg⟩ => by cases hB; exact ⟨f0, rfl, hf, hg⟩,
               fun ⟨f0, hB, hf, hg⟩ => by cases hB; exact ⟨f0, rfl, hf, hg⟩⟩,
   fun _ _ _ _ => Iff.rfl⟩

/-! ### Standard Coproduct in AbGrp and ChainComplex -/

def abCoprod (ι : Type) (F : ι → AbGrp) : AbGrp where
  Carrier := { f : ∀ i : ι, (F i).Carrier // ∃ s : Finset ι, ∀ i, i ∉ s → f i = (F i).zero }
  zero := ⟨fun i => (F i).zero, ⟨∅, fun _ _ => rfl⟩⟩
  add a b := ⟨fun i => (F i).add (a.1 i) (b.1 i), by
    classical
    obtain ⟨sa, hsa⟩ := a.2
    obtain ⟨sb, hsb⟩ := b.2
    refine ⟨sa ∪ sb, fun i hi => ?_⟩
    rw [Finset.mem_union, not_or] at hi
    have ha_i : a.1 i = (F i).zero := hsa i hi.1
    have hb_i : b.1 i = (F i).zero := hsb i hi.2
    change (F i).add (a.1 i) (b.1 i) = (F i).zero
    rw [ha_i, hb_i, (F i).zero_add]⟩
  neg a := ⟨fun i => (F i).neg (a.1 i), by
    obtain ⟨sa, hsa⟩ := a.2
    refine ⟨sa, fun i hi => ?_⟩
    have ha_i : a.1 i = (F i).zero := hsa i hi
    change (F i).neg (a.1 i) = (F i).zero
    rw [ha_i, neg_zero]⟩
  add_assoc a b c := Subtype.ext (funext fun i => (F i).add_assoc (a.1 i) (b.1 i) (c.1 i))
  zero_add a := Subtype.ext (funext fun i => (F i).zero_add (a.1 i))
  add_comm a b := Subtype.ext (funext fun i => (F i).add_comm (a.1 i) (b.1 i))
  add_left_neg a := Subtype.ext (funext fun i => (F i).add_left_neg (a.1 i))

noncomputable def abCoprodInj (ι : Type) (F : ι → AbGrp) (i : ι) : AbHom (F i) (abCoprod ι F) where
  toFun x := ⟨fun j => by classical exact if h : j = i then h ▸ x else (F j).zero,
    ⟨{i}, fun j hj => by
      classical
      have hne : j ≠ i := fun h => hj (by simp [h])
      simp [hne]⟩⟩
  map_add x y := by
    classical
    apply Subtype.ext; funext j
    by_cases hj : j = i
    · subst hj; dsimp only [abCoprod]; simp
    · dsimp only [abCoprod]; simp [hj, (F j).zero_add]

lemma abCoprodInj_apply_same (ι : Type) (F : ι → AbGrp) (i : ι) (x : (F i).Carrier) :
    ((abCoprodInj ι F i).toFun x).1 i = x := by
  classical
  change (if h : i = i then h ▸ x else (F i).zero) = x
  simp

lemma abCoprodInj_apply_ne (ι : Type) (F : ι → AbGrp) {i j : ι} (hij : j ≠ i) (x : (F i).Carrier) :
    ((abCoprodInj ι F i).toFun x).1 j = (F j).zero := by
  classical
  change (if h : j = i then h ▸ x else (F j).zero) = (F j).zero
  simp [hij]

lemma abCoprod_elem_eq_fold {ι : Type} {F : ι → AbGrp} (a : (abCoprod ι F).Carrier)
    (s : Finset ι) (hs : ∀ i, i ∉ s → a.1 i = (F i).zero)
    [Std.Commutative (abCoprod ι F).add] [Std.Associative (abCoprod ι F).add] :
    a = s.fold (abCoprod ι F).add (abCoprod ι F).zero (fun i => (abCoprodInj ι F i).toFun (a.1 i)) := by
  classical
  apply Subtype.ext; funext j
  let proj : AbHom (abCoprod ι F) (F j) :=
    { toFun := fun b => b.1 j
      map_add := fun _ _ => rfl }
  change a.1 j = proj.toFun (s.fold (abCoprod ι F).add (abCoprod ι F).zero
    (fun i => (abCoprodInj ι F i).toFun (a.1 i)))
  have : Std.Commutative (F j).add := ⟨(F j).add_comm⟩
  have : Std.Associative (F j).add := ⟨(F j).add_assoc⟩
  rw [fold_map_hom proj]
  by_cases hj : j ∈ s
  · rw [fold_single (F j) _ s j
      (fun k hks => by
        show ((abCoprodInj ι F k).toFun (a.1 k)).1 j = (F j).zero
        by_cases hjk : j = k
        · subst hjk; exact absurd hj hks
        · exact abCoprodInj_apply_ne ι F hjk _)
      (fun k hkj => abCoprodInj_apply_ne ι F (Ne.symm hkj) _)]
    exact (abCoprodInj_apply_same ι F j (a.1 j)).symm
  · rw [hs j hj]
    have h0 : s.fold (F j).add (F j).zero (fun i => ((abCoprodInj ι F i).toFun (a.1 i)).1 j) =
        s.fold (F j).add (F j).zero (fun _ => (F j).zero) := by
      apply Finset.fold_congr
      intro i his
      have hne : j ≠ i := fun h => hj (h ▸ his)
      exact abCoprodInj_apply_ne ι F hne _
    have hfold_zero : ∀ t : Finset ι, t.fold (F j).add (F j).zero (fun _ => (F j).zero) = (F j).zero := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih => rw [Finset.fold_insert hx, (F j).zero_add, ih]
    rw [h0, hfold_zero s]

noncomputable def abCoprodLift {ι : Type} {F : ι → AbGrp} (T : AbGrp) (u : ∀ i, AbHom (F i) T) :
    AbHom (abCoprod ι F) T where
  toFun a :=
    letI : Std.Commutative T.add := ⟨T.add_comm⟩
    letI : Std.Associative T.add := ⟨T.add_assoc⟩
    (Classical.choose a.2).fold T.add T.zero (fun i => (u i).toFun (a.1 i))
  map_add a b := by
    classical
    have : Std.Commutative T.add := ⟨T.add_comm⟩
    have : Std.Associative T.add := ⟨T.add_assoc⟩
    let sa := Classical.choose a.2
    let sb := Classical.choose b.2
    let sab := Classical.choose ((abCoprod ι F).add a b).2
    let S := sa ∪ sb ∪ sab
    have hsa := Classical.choose_spec a.2
    have hsb := Classical.choose_spec b.2
    have hsab := Classical.choose_spec ((abCoprod ι F).add a b).2
    have ha_eq := fold_eq_of_subset T (fun i => (u i).toFun (a.1 i)) sa S
      (fun i hi => by rw [hsa i hi, map_zero])
      (fun i hi => by rw [hsa i (fun h => hi (Finset.mem_union_left _ (Finset.mem_union_left _ h))), map_zero])
    have hb_eq := fold_eq_of_subset T (fun i => (u i).toFun (b.1 i)) sb S
      (fun i hi => by rw [hsb i hi, map_zero])
      (fun i hi => by rw [hsb i (fun h => hi (Finset.mem_union_left _ (Finset.mem_union_right _ h))), map_zero])
    have hab_eq := fold_eq_of_subset T (fun i => (u i).toFun (((abCoprod ι F).add a b).1 i)) sab S
      (fun i hi => by rw [hsab i hi, map_zero])
      (fun i hi => by rw [hsab i (fun h => hi (Finset.mem_union_right _ h)), map_zero])
    rw [hab_eq, ha_eq, hb_eq, ← fold_add_dist]
    apply Finset.fold_congr
    intro i _
    exact (u i).map_add (a.1 i) (b.1 i)

lemma abCoprodLift_comp_inj {ι : Type} {F : ι → AbGrp} (T : AbGrp) (u : ∀ i, AbHom (F i) T) (i : ι) :
    AbHom.comp (abCoprodLift T u) (abCoprodInj ι F i) = u i := abHom_ext fun x => by
  have : Std.Commutative T.add := ⟨T.add_comm⟩
  have : Std.Associative T.add := ⟨T.add_assoc⟩
  let b := (abCoprodInj ι F i).toFun x
  show (Classical.choose b.2).fold T.add T.zero (fun j => (u j).toFun (b.1 j)) = (u i).toFun x
  rw [fold_single T _ (Classical.choose b.2) i
    (fun j hj => by rw [Classical.choose_spec b.2 j hj, map_zero])
    (fun j hj => by rw [abCoprodInj_apply_ne ι F hj x, map_zero])]
  rw [abCoprodInj_apply_same]

lemma abCoprod_isCoprod (ι : Type) (F : ι → AbGrp) :
    IsAbCoproduct ι F (abCoprod ι F) (abCoprodInj ι F) := by
  intro T u
  refine ⟨abCoprodLift T u, fun i => abCoprodLift_comp_inj T u i, fun h' hh' => abHom_ext fun a => ?_⟩
  have : Std.Commutative T.add := ⟨T.add_comm⟩
  have : Std.Associative T.add := ⟨T.add_assoc⟩
  have : Std.Commutative (abCoprod ι F).add := ⟨(abCoprod ι F).add_comm⟩
  have : Std.Associative (abCoprod ι F).add := ⟨(abCoprod ι F).add_assoc⟩
  let sa := Classical.choose a.2
  have ha_fold := abCoprod_elem_eq_fold a sa (Classical.choose_spec a.2)
  conv_lhs => rw [ha_fold]
  rw [fold_map_hom h']
  show sa.fold T.add T.zero (fun i => (AbHom.comp h' (abCoprodInj ι F i)).toFun (a.1 i)) =
    sa.fold T.add T.zero (fun i => (u i).toFun (a.1 i))
  apply Finset.fold_congr
  intro i _
  rw [hh' i]

def ccCoprod (ι : Type) (F : ι → ChainComplex) : ChainComplex where
  grp n := abCoprod ι (fun i => (F i).grp n)
  d n :=
    { toFun := fun a => ⟨fun i => ((F i).d n).toFun (a.1 i), by
        obtain ⟨sa, hsa⟩ := a.2
        refine ⟨sa, fun i hi => ?_⟩
        have ha_i : a.1 i = ((F i).grp n).zero := hsa i hi
        change ((F i).d n).toFun (a.1 i) = ((F i).grp (n - 1)).zero
        rw [ha_i, map_zero]⟩
      map_add := fun a b => Subtype.ext (funext fun i => ((F i).d n).map_add (a.1 i) (b.1 i)) }
  d_sq n a := Subtype.ext (funext fun i => (F i).d_sq n (a.1 i))

noncomputable def ccCoprodInj (ι : Type) (F : ι → ChainComplex) (i : ι) :
    ChainMap (F i) (ccCoprod ι F) where
  fn n := abCoprodInj ι (fun j => (F j).grp n) i
  comm n x := by
    classical
    apply Subtype.ext; funext j
    by_cases hj : j = i
    · subst hj
      show ((F j).d n).toFun (((abCoprodInj ι (fun k => (F k).grp n) j).toFun x).1 j) =
        ((abCoprodInj ι (fun k => (F k).grp (n - 1)) j).toFun (((F j).d n).toFun x)).1 j
      rw [abCoprodInj_apply_same, abCoprodInj_apply_same]
    · show ((F j).d n).toFun (((abCoprodInj ι (fun k => (F k).grp n) i).toFun x).1 j) =
        ((abCoprodInj ι (fun k => (F k).grp (n - 1)) i).toFun (((F i).d n).toFun x)).1 j
      rw [abCoprodInj_apply_ne ι (fun k => (F k).grp n) hj,
          abCoprodInj_apply_ne ι (fun k => (F k).grp (n - 1)) hj,
          map_zero]

lemma ccCoprod_hasCoprod (ι : Type) (F : ι → ChainComplex) :
    stdChainHoCat.HasCoprod ι F (ccCoprod ι F) (fun i => Quot.mk _ (ccCoprodInj ι F i)) := by
  intro T u
  have hrep : ∀ i, ∃ u0 : ChainMap (F i) T, Quot.mk _ u0 = u i := fun i => Quot.exists_rep (u i)
  let u0 : ∀ i, ChainMap (F i) T := fun i => Classical.choose (hrep i)
  have hu0 : ∀ i, Quot.mk _ (u0 i) = u i := fun i => Classical.choose_spec (hrep i)
  let h0 : ChainMap (ccCoprod ι F) T :=
    { fn := fun n => abCoprodLift (T.grp n) (fun i => (u0 i).fn n)
      comm := fun n a => by
        have : Std.Commutative (T.grp (n - 1)).add := ⟨(T.grp (n - 1)).add_comm⟩
        have : Std.Associative (T.grp (n - 1)).add := ⟨(T.grp (n - 1)).add_assoc⟩
        have : Std.Commutative (T.grp n).add := ⟨(T.grp n).add_comm⟩
        have : Std.Associative (T.grp n).add := ⟨(T.grp n).add_assoc⟩
        let sa := Classical.choose a.2
        let sda := Classical.choose (((ccCoprod ι F).d n).toFun a).2
        have hsa := Classical.choose_spec a.2
        have hsda := Classical.choose_spec (((ccCoprod ι F).d n).toFun a).2
        show (T.d n).toFun (sa.fold (T.grp n).add (T.grp n).zero (fun i => ((u0 i).fn n).toFun (a.1 i))) =
          sda.fold (T.grp (n - 1)).add (T.grp (n - 1)).zero (fun i => ((u0 i).fn (n - 1)).toFun (((F i).d n).toFun (a.1 i)))
        rw [fold_map_hom (T.d n)]
        rw [fold_eq_of_subset (T.grp (n - 1)) _ sda sa
          (fun i hi => by
            have hda_i : ((F i).d n).toFun (a.1 i) = ((F i).grp (n - 1)).zero := hsda i hi
            rw [hda_i, map_zero])
          (fun i hi => by
            have ha_i : a.1 i = ((F i).grp n).zero := hsa i hi
            rw [ha_i, map_zero, map_zero])]
        apply Finset.fold_congr
        intro i _
        exact (u0 i).comm n (a.1 i) }
  refine ⟨Quot.mk _ h0, fun i => ?_, fun h' hh' => ?_⟩
  · have hcomp_eq : ChainMap.comp h0 (ccCoprodInj ι F i) = u0 i := by
      apply chainMap_ext
      intro n x
      exact congrArg (fun φ : AbHom ((F i).grp n) (T.grp n) => φ.toFun x)
        (abCoprodLift_comp_inj (T.grp n) (fun j => (u0 j).fn n) i)
    dsimp only
    rw [stdComp_mk]
    exact (congrArg (Quot.mk ChainHomotopy) hcomp_eq).trans (hu0 i)
  · refine Quot.inductionOn h' (fun h'0 hh'0 => Quot.sound ?_) hh'
    have hch : ∀ i, ChainHomotopy (ChainMap.comp h'0 (ccCoprodInj ι F i)) (u0 i) := fun i => by
      have hi := hh'0 i
      dsimp only at hi
      rw [stdComp_mk] at hi
      exact (quot_eq_iff_chainHomotopy _ _).mp (hi.trans (hu0 i).symm)
    let s_i : ∀ i, ∀ n, AbHom ((F i).grp n) (T.grp (n + 1)) := fun i => Classical.choose (hch i)
    have hs_i : ∀ i n x, _ := fun i => Classical.choose_spec (hch i)
    refine ⟨fun n => abCoprodLift (T.grp (n + 1)) (fun i => s_i i n), fun n a => ?_⟩
    have : Std.Commutative (T.grp n).add := ⟨(T.grp n).add_comm⟩
    have : Std.Associative (T.grp n).add := ⟨(T.grp n).add_assoc⟩
    have : Std.Commutative (T.grp (n + 1)).add := ⟨(T.grp (n + 1)).add_comm⟩
    have : Std.Associative (T.grp (n + 1)).add := ⟨(T.grp (n + 1)).add_assoc⟩
    have : Std.Commutative (T.grp (n - 1 + 1)).add := ⟨(T.grp (n - 1 + 1)).add_comm⟩
    have : Std.Associative (T.grp (n - 1 + 1)).add := ⟨(T.grp (n - 1 + 1)).add_assoc⟩
    have : Std.Commutative (abCoprod ι (fun i => (F i).grp n)).add :=
      ⟨(abCoprod ι (fun i => (F i).grp n)).add_comm⟩
    have : Std.Associative (abCoprod ι (fun i => (F i).grp n)).add :=
      ⟨(abCoprod ι (fun i => (F i).grp n)).add_assoc⟩
    have : Std.Commutative ((ccCoprod ι F).grp n).add :=
      ⟨((ccCoprod ι F).grp n).add_comm⟩
    have : Std.Associative ((ccCoprod ι F).grp n).add :=
      ⟨((ccCoprod ι F).grp n).add_assoc⟩
    let sa := Classical.choose a.2
    have hsa := Classical.choose_spec a.2
    let sda := Classical.choose (((ccCoprod ι F).d n).toFun a).2
    have hsda := Classical.choose_spec (((ccCoprod ι F).d n).toFun a).2
    let ai : ∀ i, ((F i).grp n).Carrier := a.1
    have lhs1 : (h'0.fn n).toFun a =
        sa.fold (T.grp n).add (T.grp n).zero (fun i => (h'0.fn n).toFun ((abCoprodInj ι _ i).toFun (ai i))) :=
      (congrArg (h'0.fn n).toFun (abCoprod_elem_eq_fold a sa hsa)).trans
        (fold_map_hom (h'0.fn n) (fun i => (abCoprodInj ι (fun j => (F j).grp n) i).toFun (ai i)) sa)
    have lhs2 : (h0.fn n).toFun a =
        sa.fold (T.grp n).add (T.grp n).zero (fun i => ((u0 i).fn n).toFun (ai i)) := rfl
    have rhs1 : (Int.add_sub_cancel n 1) ▸ (T.d (n + 1)).toFun ((abCoprodLift (T.grp (n + 1)) (fun i => s_i i n)).toFun a) =
        sa.fold (T.grp n).add (T.grp n).zero (fun i => (Int.add_sub_cancel n 1) ▸ (T.d (n + 1)).toFun ((s_i i n).toFun (ai i))) := by
      have : Std.Commutative (T.grp (n + 1 - 1)).add := ⟨(T.grp (n + 1 - 1)).add_comm⟩
      have : Std.Associative (T.grp (n + 1 - 1)).add := ⟨(T.grp (n + 1 - 1)).add_assoc⟩
      have hcast : (Int.add_sub_cancel n 1) ▸ (T.d (n + 1)).toFun ((abCoprodLift (T.grp (n + 1)) (fun i => s_i i n)).toFun a) =
          (grpCast T.grp (Int.add_sub_cancel n 1)).toFun ((T.d (n + 1)).toFun
            (sa.fold (T.grp (n + 1)).add (T.grp (n + 1)).zero (fun i => (s_i i n).toFun (ai i)))) := rfl
      rw [hcast, fold_map_hom (T.d (n + 1)), fold_map_hom (grpCast T.grp (Int.add_sub_cancel n 1))]
      rfl
    have rhs2 : (Int.sub_add_cancel n 1) ▸
        (abCoprodLift (T.grp (n - 1 + 1)) (fun i => s_i i (n - 1))).toFun (((ccCoprod ι F).d n).toFun a) =
        sa.fold (T.grp n).add (T.grp n).zero
          (fun i => (Int.sub_add_cancel n 1) ▸ (s_i i (n - 1)).toFun (((F i).d n).toFun (ai i))) := by
      have hsub := fold_eq_of_subset (T.grp (n - 1 + 1))
        (fun i => (s_i i (n - 1)).toFun (((F i).d n).toFun (ai i))) sda sa
        (fun i hi => by
          have hda_i : ((F i).d n).toFun (ai i) = ((F i).grp (n - 1)).zero := hsda i hi
          rw [hda_i, map_zero])
        (fun i hi => by
          have ha_i : ai i = ((F i).grp n).zero := hsa i hi
          rw [ha_i, map_zero, map_zero])
      have hcast : (Int.sub_add_cancel n 1) ▸
          (abCoprodLift (T.grp (n - 1 + 1)) (fun i => s_i i (n - 1))).toFun (((ccCoprod ι F).d n).toFun a) =
          (grpCast T.grp (Int.sub_add_cancel n 1)).toFun
            (sda.fold (T.grp (n - 1 + 1)).add (T.grp (n - 1 + 1)).zero
              (fun i => (s_i i (n - 1)).toFun (((F i).d n).toFun (ai i)))) := rfl
      rw [hcast, hsub, fold_map_hom (grpCast T.grp (Int.sub_add_cancel n 1))]
      rfl
    rw [lhs1, lhs2, rhs1, rhs2]
    have hneg_fold : (T.grp n).neg (sa.fold (T.grp n).add (T.grp n).zero (fun i => ((u0 i).fn n).toFun (ai i))) =
        sa.fold (T.grp n).add (T.grp n).zero (fun i => (T.grp n).neg (((u0 i).fn n).toFun (ai i))) := by
      let negHom : AbHom (T.grp n) (T.grp n) :=
        { toFun := (T.grp n).neg
          map_add := neg_add (T.grp n) }
      exact fold_map_hom negHom _ sa
    rw [hneg_fold, ← fold_add_dist, ← fold_add_dist]
    apply Finset.fold_congr
    intro i _
    exact hs_i i n (ai i)

lemma isAbCoprod_iso {ι : Type} {F : ι → AbGrp} {S0 S : AbGrp}
    {inj0 : ∀ i, AbHom (F i) S0} {inj : ∀ i, AbHom (F i) S}
    (hcop : IsAbCoproduct ι F S0 inj0)
    (φ : AbHom S0 S) (ψ : AbHom S S0)
    (hψφ : AbHom.comp ψ φ = AbHom.id S0)
    (hφψ : AbHom.comp φ ψ = AbHom.id S)
    (hinj : ∀ i, AbHom.comp φ (inj0 i) = inj i) :
    IsAbCoproduct ι F S inj := by
  intro T u
  obtain ⟨h0, hh0, hh0_uniq⟩ := hcop T u
  refine ⟨AbHom.comp h0 ψ, fun i => ?_, fun h' hh' => ?_⟩
  · rw [abHom_comp_assoc, ← hinj i, ← abHom_comp_assoc ψ φ (inj0 i), hψφ, abHom_id_comp, hh0 i]
  · have hh'φ : ∀ i, AbHom.comp (AbHom.comp h' φ) (inj0 i) = u i := fun i => by
      rw [abHom_comp_assoc, hinj i, hh' i]
    have heq : AbHom.comp h' φ = h0 := hh0_uniq (AbHom.comp h' φ) hh'φ
    calc h' = AbHom.comp h' (AbHom.id S) := (abHom_comp_id h').symm
      _ = AbHom.comp h' (AbHom.comp φ ψ) := by rw [hφψ]
      _ = AbHom.comp (AbHom.comp h' φ) ψ := (abHom_comp_assoc h' φ ψ).symm
      _ = AbHom.comp h0 ψ := by rw [heq]

lemma preserves_all_coprod
    (h_obj : ChainComplex → AbGrp)
    (h_map : ∀ {X Y : ChainComplex}, ChainHoHom X Y → AbHom (h_obj X) (h_obj Y))
    (h_id : ∀ X, h_map (stdChainHoCat.id X) = AbHom.id (h_obj X))
    (h_comp : ∀ {X Y Z} (g : ChainHoHom Y Z) (f : ChainHoHom X Y),
      h_map (stdChainHoCat.comp g f) = AbHom.comp (h_map g) (h_map f))
    (h_cc : ∀ (ι : Type) (F : ι → ChainComplex),
      IsAbCoproduct ι (fun i => h_obj (F i)) (h_obj (ccCoprod ι F))
        (fun i => h_map (Quot.mk _ (ccCoprodInj ι F i))))
    {ι : Type} {F : ι → ChainComplex} {S : ChainComplex} {inj : ∀ i, ChainHoHom (F i) S}
    (hcop : stdChainHoCat.HasCoprod ι F S inj) :
    IsAbCoproduct ι (fun i => h_obj (F i)) (h_obj S) (fun i => h_map (inj i)) := by
  let S0 := ccCoprod ι F
  let inj0 : ∀ i, ChainHoHom (F i) S0 := fun i => Quot.mk _ (ccCoprodInj ι F i)
  have hcop0 := ccCoprod_hasCoprod ι F
  obtain ⟨φ, hφ_inj, _⟩ := hcop0 S inj
  obtain ⟨ψ, hψ_inj, _⟩ := hcop S0 inj0
  have hφ_inj' : ∀ i, stdChainHoCat.comp φ (inj0 i) = inj i := hφ_inj
  have hψ_inj' : ∀ i, stdChainHoCat.comp ψ (inj i) = inj0 i := hψ_inj
  have hψφ_cond : ∀ i, stdChainHoCat.comp (stdChainHoCat.comp ψ φ) (inj0 i) = inj0 i := fun i => by
    rw [stdChainHoCat.comp_assoc, hφ_inj' i, hψ_inj' i]
  have hid0 : ∀ i, stdChainHoCat.comp (stdChainHoCat.id S0) (inj0 i) = inj0 i := fun i =>
    stdChainHoCat.id_comp (inj0 i)
  have hψφ : stdChainHoCat.comp ψ φ = stdChainHoCat.id S0 := by
    obtain ⟨_, _, huniq⟩ := hcop0 S0 inj0
    exact (huniq (stdChainHoCat.comp ψ φ) hψφ_cond).trans (huniq (stdChainHoCat.id S0) hid0).symm
  have hφψ_cond : ∀ i, stdChainHoCat.comp (stdChainHoCat.comp φ ψ) (inj i) = inj i := fun i => by
    rw [stdChainHoCat.comp_assoc, hψ_inj' i, hφ_inj' i]
  have hid : ∀ i, stdChainHoCat.comp (stdChainHoCat.id S) (inj i) = inj i := fun i =>
    stdChainHoCat.id_comp (inj i)
  have hφψ : stdChainHoCat.comp φ ψ = stdChainHoCat.id S := by
    obtain ⟨_, _, huniq⟩ := hcop S inj
    exact (huniq (stdChainHoCat.comp φ ψ) hφψ_cond).trans (huniq (stdChainHoCat.id S) hid).symm
  refine isAbCoprod_iso (h_cc ι F) (h_map φ) (h_map ψ) ?_ ?_ ?_
  · exact (h_comp ψ φ).symm.trans ((congrArg h_map hψφ).trans (h_id S0))
  · exact (h_comp φ ψ).symm.trans ((congrArg h_map hφψ).trans (h_id S))
  · intro i; exact (h_comp φ (inj0 i)).symm.trans (congrArg h_map (hφ_inj' i))

/-! ### Integral Homology H_0 -/

def Z0 (X : ChainComplex) : AbGrp where
  Carrier := { x : (X.grp 0).Carrier // (X.d 0).toFun x = (X.grp (0 - 1)).zero }
  zero := ⟨(X.grp 0).zero, map_zero (X.d 0)⟩
  add a b := ⟨(X.grp 0).add a.1 b.1, by rw [(X.d 0).map_add, a.2, b.2, (X.grp (0 - 1)).zero_add]⟩
  neg a := ⟨(X.grp 0).neg a.1, by rw [map_neg (X.d 0), a.2, neg_zero]⟩
  add_assoc a b c := Subtype.ext ((X.grp 0).add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext ((X.grp 0).zero_add a.1)
  add_comm a b := Subtype.ext ((X.grp 0).add_comm a.1 b.1)
  add_left_neg a := Subtype.ext ((X.grp 0).add_left_neg a.1)

def B0Rel (X : ChainComplex) (a b : (Z0 X).Carrier) : Prop :=
  ∃ w : (X.grp 1).Carrier,
    (X.grp 0).add a.1 ((X.grp 0).neg b.1) = (Int.sub_self 1) ▸ (X.d 1).toFun w

lemma b0Rel_refl_helper (X : ChainComplex) {m n : Int} (h : m = n) (dw : (X.grp m).Carrier)
    (a : (X.grp n).Carrier) (hdw : dw = (X.grp m).zero) :
    (X.grp n).add a ((X.grp n).neg a) = h ▸ dw := by
  cases h; rw [hdw, add_right_neg]

lemma b0Rel_refl (X : ChainComplex) (a : (Z0 X).Carrier) : B0Rel X a a :=
  ⟨(X.grp 1).zero, b0Rel_refl_helper X (Int.sub_self 1) ((X.d 1).toFun (X.grp 1).zero) a.1 (map_zero (X.d 1))⟩

lemma b0Rel_symm_helper (X : ChainComplex) {m n : Int} (h : m = n)
    (a b : (X.grp n).Carrier) (dx dw : (X.grp m).Carrier)
    (hw : (X.grp n).add a ((X.grp n).neg b) = h ▸ dx)
    (hdw : dw = (X.grp m).neg dx) :
    (X.grp n).add b ((X.grp n).neg a) = h ▸ dw := by
  cases h; dsimp only at hw ⊢
  have hneg := congrArg (X.grp m).neg hw
  rw [neg_add, neg_neg, (X.grp m).add_comm] at hneg
  rw [hdw, hneg]

lemma b0Rel_symm (X : ChainComplex) {a b : (Z0 X).Carrier} (h : B0Rel X a b) : B0Rel X b a := by
  obtain ⟨w, hw⟩ := h
  exact ⟨(X.grp 1).neg w, b0Rel_symm_helper X (Int.sub_self 1) a.1 b.1
    ((X.d 1).toFun w) ((X.d 1).toFun ((X.grp 1).neg w)) hw (map_neg (X.d 1) w)⟩

lemma b0Rel_trans_helper (X : ChainComplex) {m n : Int} (h : m = n)
    (a b c : (X.grp n).Carrier) (dx1 dx2 dw : (X.grp m).Carrier)
    (hw1 : (X.grp n).add a ((X.grp n).neg b) = h ▸ dx1)
    (hw2 : (X.grp n).add b ((X.grp n).neg c) = h ▸ dx2)
    (hdw : dw = (X.grp m).add dx1 dx2) :
    (X.grp n).add a ((X.grp n).neg c) = h ▸ dw := by
  cases h; dsimp only at hw1 hw2 ⊢
  have hsum : (X.grp m).add a ((X.grp m).neg c) =
      (X.grp m).add ((X.grp m).add a ((X.grp m).neg b)) ((X.grp m).add b ((X.grp m).neg c)) := by
    rw [(X.grp m).add_assoc, ← (X.grp m).add_assoc ((X.grp m).neg b),
        (X.grp m).add_left_neg, (X.grp m).zero_add]
  rw [hdw, hsum, hw1, hw2]

lemma b0Rel_trans (X : ChainComplex) {a b c : (Z0 X).Carrier}
    (h1 : B0Rel X a b) (h2 : B0Rel X b c) : B0Rel X a c := by
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  exact ⟨(X.grp 1).add w1 w2, b0Rel_trans_helper X (Int.sub_self 1) a.1 b.1 c.1
    ((X.d 1).toFun w1) ((X.d 1).toFun w2) ((X.d 1).toFun ((X.grp 1).add w1 w2))
    hw1 hw2 ((X.d 1).map_add w1 w2)⟩

lemma b0Rel_add_helper (X : ChainComplex) {m n : Int} (h : m = n)
    (a1 a2 b1 b2 : (X.grp n).Carrier) (dx1 dx2 dw : (X.grp m).Carrier)
    (hw1 : (X.grp n).add a1 ((X.grp n).neg a2) = h ▸ dx1)
    (hw2 : (X.grp n).add b1 ((X.grp n).neg b2) = h ▸ dx2)
    (hdw : dw = (X.grp m).add dx1 dx2) :
    (X.grp n).add ((X.grp n).add a1 b1) ((X.grp n).neg ((X.grp n).add a2 b2)) = h ▸ dw := by
  cases h; dsimp only at hw1 hw2 ⊢
  rw [hdw, neg_add, add_comm_4, hw1, hw2]

lemma b0Rel_add {X : ChainComplex} {a1 a2 b1 b2 : (Z0 X).Carrier}
    (h1 : B0Rel X a1 a2) (h2 : B0Rel X b1 b2) :
    B0Rel X ((Z0 X).add a1 b1) ((Z0 X).add a2 b2) := by
  obtain ⟨w1, hw1⟩ := h1
  obtain ⟨w2, hw2⟩ := h2
  refine ⟨(X.grp 1).add w1 w2, ?_⟩
  exact b0Rel_add_helper X (Int.sub_self 1) a1.1 a2.1 b1.1 b2.1
    ((X.d 1).toFun w1) ((X.d 1).toFun w2) ((X.d 1).toFun ((X.grp 1).add w1 w2))
    hw1 hw2 ((X.d 1).map_add w1 w2)

lemma b0Rel_neg_helper (X : ChainComplex) {m n : Int} (h : m = n)
    (a b : (X.grp n).Carrier) (dx dw : (X.grp m).Carrier)
    (hw : (X.grp n).add a ((X.grp n).neg b) = h ▸ dx)
    (hdw : dw = (X.grp m).neg dx) :
    (X.grp n).add ((X.grp n).neg a) ((X.grp n).neg ((X.grp n).neg b)) = h ▸ dw := by
  cases h; dsimp only at hw ⊢
  rw [hdw, ← hw, neg_add]

lemma b0Rel_neg {X : ChainComplex} {a b : (Z0 X).Carrier}
    (h : B0Rel X a b) : B0Rel X ((Z0 X).neg a) ((Z0 X).neg b) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨(X.grp 1).neg w, ?_⟩
  exact b0Rel_neg_helper X (Int.sub_self 1) a.1 b.1
    ((X.d 1).toFun w) ((X.d 1).toFun ((X.grp 1).neg w)) hw (map_neg (X.d 1) w)

lemma quot_b0Rel_iff (X : ChainComplex) (a b : (Z0 X).Carrier) :
    (Quot.mk (B0Rel X) a = Quot.mk (B0Rel X) b) ↔ B0Rel X a b :=
  ⟨quot_mk_eq_of_equiv (b0Rel_refl X) (b0Rel_symm X) (b0Rel_trans X), Quot.sound⟩

noncomputable def H0Obj (X : ChainComplex) : AbGrp where
  Carrier := Quot (B0Rel X)
  zero := Quot.mk (B0Rel X) (Z0 X).zero
  add := Quot.lift₂
    (fun a b => Quot.mk (B0Rel X) ((Z0 X).add a b))
    (fun a _ _ hb => Quot.sound (b0Rel_add (b0Rel_refl X a) hb))
    (fun _ _ b ha => Quot.sound (b0Rel_add ha (b0Rel_refl X b)))
  neg := Quot.lift
    (fun a => Quot.mk (B0Rel X) ((Z0 X).neg a))
    (fun _ _ h => Quot.sound (b0Rel_neg h))
  add_assoc a b c :=
    Quot.inductionOn a fun a0 => Quot.inductionOn b fun b0 => Quot.inductionOn c fun c0 =>
      congrArg (Quot.mk (B0Rel X)) ((Z0 X).add_assoc a0 b0 c0)
  zero_add a := Quot.inductionOn a fun a0 =>
    congrArg (Quot.mk (B0Rel X)) ((Z0 X).zero_add a0)
  add_comm a b := Quot.inductionOn a fun a0 => Quot.inductionOn b fun b0 =>
    congrArg (Quot.mk (B0Rel X)) ((Z0 X).add_comm a0 b0)
  add_left_neg a := Quot.inductionOn a fun a0 =>
    congrArg (Quot.mk (B0Rel X)) ((Z0 X).add_left_neg a0)

def H0ZMap {A B : ChainComplex} (f : ChainMap A B) : AbHom (Z0 A) (Z0 B) where
  toFun a := ⟨(f.fn 0).toFun a.1, by rw [f.comm 0 a.1, a.2, map_zero]⟩
  map_add a b := Subtype.ext ((f.fn 0).map_add a.1 b.1)

noncomputable def H0Map {A B : ChainComplex} (f : ChainMap A B) : AbHom (H0Obj A) (H0Obj B) where
  toFun := Quot.lift
    (fun a => Quot.mk (B0Rel B) ((H0ZMap f).toFun a))
    (fun a b ⟨w, hw⟩ => Quot.sound ⟨(f.fn 1).toFun w, by
      show (B.grp 0).add ((f.fn 0).toFun a.1) ((B.grp 0).neg ((f.fn 0).toFun b.1)) =
        (Int.sub_self 1) ▸ (B.d 1).toFun ((f.fn 1).toFun w)
      rw [← map_neg (f.fn 0), ← (f.fn 0).map_add, hw, cast_fn_cast f (Int.sub_self 1), f.comm 1 w]⟩)
  map_add q1 q2 := Quot.inductionOn q1 fun a1 => Quot.inductionOn q2 fun a2 =>
    congrArg (Quot.mk (B0Rel B)) ((H0ZMap f).map_add a1 a2)

lemma H0Map_homotopy {A B : ChainComplex} {f g : ChainMap A B} (h : ChainHomotopy f g) :
    H0Map f = H0Map g := by
  obtain ⟨s, hs⟩ := h
  apply abHom_ext
  intro q
  refine Quot.inductionOn q fun a => ?_
  apply Quot.sound
  let a0 : (A.grp 0).Carrier := a.1
  have ha0 : (A.d 0).toFun a0 = (A.grp (0 - 1)).zero := a.2
  refine ⟨(s 0).toFun a0, ?_⟩
  have h0 : (B.grp 0).add ((f.fn 0).toFun a0) ((B.grp 0).neg ((g.fn 0).toFun a0)) =
      (B.grp 0).add ((Int.add_sub_cancel 0 1) ▸ (B.d (0 + 1)).toFun ((s 0).toFun a0))
        ((Int.sub_add_cancel 0 1) ▸ (s (0 - 1)).toFun ((A.d 0).toFun a0)) := hs 0 a0
  rw [ha0, map_zero (s (0 - 1))] at h0
  have h0b := h0.trans (congrArg
    (fun t => (B.grp 0).add ((Int.add_sub_cancel 0 1) ▸ (B.d (0 + 1)).toFun ((s 0).toFun a0)) t)
    (cast_zero B.grp (Int.sub_add_cancel 0 1)))
  rw [add_zero] at h0b
  exact h0b.trans (cast_proof_irrel B.grp (Int.add_sub_cancel 0 1) (Int.sub_self 1) ((B.d 1).toFun ((s 0).toFun a0)))

noncomputable def H0HoMap {A B : ChainComplex} : ChainHoHom A B → AbHom (H0Obj A) (H0Obj B) :=
  Quot.lift H0Map (fun _ _ h => H0Map_homotopy h)

lemma mp_ha0_helper (A : ChainComplex) {m n : Int} (h : m = n) (a0 : (A.grp m).Carrier)
    (hw2 : (A.grp (n - 1)).zero = (congrArg (· - 1) h) ▸ ((A.grp (m - 1)).neg ((A.d m).toFun a0))) :
    (A.d n).toFun (h ▸ a0) = (A.grp (n - 1)).zero := by
  cases h
  have hneg := congrArg (A.grp (m - 1)).neg hw2
  rw [neg_zero, neg_neg] at hneg
  exact hneg.symm

lemma mp_b0_helper {A X : ChainComplex} (f0 : ChainMap A X) {m n : Int} (h : m = n)
    (a0 : (A.grp m).Carrier) (x0 : (X.grp n).Carrier) (dx1 : (X.grp m).Carrier)
    (hw1 : x0 = h ▸ ((X.grp m).add dx1 ((f0.fn m).toFun a0))) :
    (X.grp n).add ((f0.fn n).toFun (h ▸ a0)) ((X.grp n).neg x0) = h ▸ (X.grp m).neg dx1 := by
  cases h
  dsimp only at hw1 ⊢
  rw [hw1, neg_add, (X.grp m).add_comm ((X.grp m).neg dx1) ((X.grp m).neg ((f0.fn m).toFun a0)),
      ← (X.grp m).add_assoc, add_right_neg (X.grp m), (X.grp m).zero_add]

lemma H0_exact_mappingCone {A X : ChainComplex} (f0 : ChainMap A X) :
    IsExactAt (H0HoMap (Quot.mk _ f0)) (H0HoMap (Quot.mk _ (mappingConeIncl f0))) := by
  intro q
  refine Quot.inductionOn q fun x => ?_
  let x0 : (X.grp 0).Carrier := x.1
  constructor
  · intro h0
    change Quot.mk (B0Rel (mappingCone f0)) ((H0ZMap (mappingConeIncl f0)).toFun x) =
      Quot.mk (B0Rel (mappingCone f0)) (Z0 (mappingCone f0)).zero at h0
    obtain ⟨w, hw⟩ := (quot_b0Rel_iff (mappingCone f0) _ _).mp h0
    rcases w with ⟨x1, a0⟩
    have hcone : (Int.sub_self 1) ▸ ((mappingCone f0).d 1).toFun (x1, a0) =
        ((Int.sub_self 1) ▸ ((X.grp (1 - 1)).add ((X.d 1).toFun x1) ((f0.fn (1 - 1)).toFun a0)),
         (congrArg (· - 1) (Int.sub_self 1)) ▸ ((A.grp (1 - 1 - 1)).neg ((A.d (1 - 1)).toFun a0))) :=
      eq_rec_cone (f := f0) (Int.sub_self 1) _ _
    have hw_cone := hw.trans hcone
    have hw1 : (X.grp 0).add x0 ((X.grp 0).neg (X.grp 0).zero) =
        (Int.sub_self 1) ▸ ((X.grp (1 - 1)).add ((X.d 1).toFun x1) ((f0.fn (1 - 1)).toFun a0)) :=
      congrArg Prod.fst hw_cone
    have hw2 : (A.grp (0 - 1)).add (A.grp (0 - 1)).zero ((A.grp (0 - 1)).neg (A.grp (0 - 1)).zero) =
        (congrArg (· - 1) (Int.sub_self 1)) ▸ ((A.grp (1 - 1 - 1)).neg ((A.d (1 - 1)).toFun a0)) :=
      congrArg Prod.snd hw_cone
    rw [neg_zero, add_zero] at hw1 hw2
    have ha0_z : (A.d 0).toFun ((Int.sub_self 1) ▸ a0) = (A.grp (0 - 1)).zero :=
      mp_ha0_helper A (Int.sub_self 1) a0 hw2
    let a0' : (Z0 A).Carrier := ⟨(Int.sub_self 1) ▸ a0, ha0_z⟩
    refine ⟨Quot.mk (B0Rel A) a0', Quot.sound ?_⟩
    refine ⟨(X.grp 1).neg x1, ?_⟩
    exact (mp_b0_helper f0 (Int.sub_self 1) a0 x0 ((X.d 1).toFun x1) hw1).trans
      (congrArg (fun z : (X.grp (1 - 1)).Carrier => (Int.sub_self 1) ▸ z) (map_neg (X.d 1) x1).symm)
  · rintro ⟨qa, hqa⟩
    refine Quot.inductionOn qa (fun a hqa' => ?_) hqa
    obtain ⟨x1, hx1⟩ := (quot_b0Rel_iff X _ _).mp hqa'
    apply Quot.sound
    let a0 : (A.grp 0).Carrier := a.1
    have ha0 : (A.d 0).toFun a0 = (A.grp (0 - 1)).zero := a.2
    let w : ((mappingCone f0).grp 1).Carrier := ((X.grp 1).neg x1, (Int.sub_self 1).symm ▸ a0)
    have hcone : (Int.sub_self 1) ▸ ((mappingCone f0).d 1).toFun w =
        ((Int.sub_self 1) ▸ ((X.grp (1 - 1)).add ((X.d 1).toFun ((X.grp 1).neg x1)) ((f0.fn (1 - 1)).toFun ((Int.sub_self 1).symm ▸ a0))),
         (congrArg (· - 1) (Int.sub_self 1)) ▸ ((A.grp (1 - 1 - 1)).neg ((A.d (1 - 1)).toFun ((Int.sub_self 1).symm ▸ a0)))) :=
      eq_rec_cone (f := f0) (Int.sub_self 1) _ _
    refine ⟨w, ?_⟩
    change ((mappingCone f0).grp 0).add (x0, (A.grp (0 - 1)).zero) (((mappingCone f0).grp 0).neg ((X.grp 0).zero, (A.grp (0 - 1)).zero)) =
      (Int.sub_self 1) ▸ ((mappingCone f0).d 1).toFun w
    rw [hcone]
    apply Prod.ext
    · change (X.grp 0).add x0 ((X.grp 0).neg (X.grp 0).zero) = _
      dsimp only
      rw [neg_zero, add_zero, map_neg (X.d 1)]
      have hx_eq : (X.grp 0).add ((f0.fn 0).toFun a0) ((X.grp 0).neg x0) =
          (X.d 1).toFun x1 := hx1
      have h1 := congrArg (fun t => (X.grp 0).add ((X.grp 0).neg t) ((f0.fn 0).toFun a0)) hx_eq
      rw [neg_add, neg_neg, (X.grp 0).add_comm ((X.grp 0).neg ((f0.fn 0).toFun a0)) x0,
          (X.grp 0).add_assoc, (X.grp 0).add_left_neg, add_zero] at h1
      exact h1
    · change (A.grp (0 - 1)).add (A.grp (0 - 1)).zero ((A.grp (0 - 1)).neg (A.grp (0 - 1)).zero) = _
      dsimp only
      rw [neg_zero, add_zero]
      change _ = (A.grp (0 - 1)).neg ((A.d 0).toFun a0)
      rw [ha0, neg_zero]

lemma ccCoprod_proj_cast {ι : Type} {F : ι → ChainComplex} {m n : Int} (h : m = n)
    (a : ((ccCoprod ι F).grp m).Carrier) (i : ι) :
    (h ▸ a).1 i = h ▸ (a.1 i) := by
  cases h; rfl

lemma H0_preserves_ccCoprod (ι : Type) (F : ι → ChainComplex) :
    IsAbCoproduct ι (fun i => H0Obj (F i)) (H0Obj (ccCoprod ι F))
      (fun i => H0HoMap (Quot.mk _ (ccCoprodInj ι F i))) := by
  intro T u
  let S := ccCoprod ι F
  have hcomp_z0 : ∀ (a : (Z0 S).Carrier) (i : ι),
      ((F i).d 0).toFun (a.1.1 i) = ((F i).grp (0 - 1)).zero := fun a i =>
    congrArg (fun t : (S.grp (0 - 1)).Carrier => t.1 i) a.2
  have : Std.Commutative T.add := ⟨T.add_comm⟩
  have : Std.Associative T.add := ⟨T.add_assoc⟩
  let hPre : (Z0 S).Carrier → T.Carrier := fun a =>
    (Classical.choose a.1.2).fold T.add T.zero
      (fun i => (u i).toFun (Quot.mk (B0Rel (F i)) ⟨a.1.1 i, hcomp_z0 a i⟩))
  have hPre_eq_fold : ∀ (x : (Z0 S).Carrier) (U : Finset ι),
      (Classical.choose x.1.2 ⊆ U) →
      hPre x = U.fold T.add T.zero (fun i => (u i).toFun (Quot.mk (B0Rel (F i)) ⟨x.1.1 i, hcomp_z0 x i⟩)) := by
    intro x U hU
    exact fold_eq_of_subset T
      (fun i => (u i).toFun (Quot.mk (B0Rel (F i)) ⟨x.1.1 i, hcomp_z0 x i⟩))
      (Classical.choose x.1.2) U
      (fun i hi => by
        have hz : (⟨x.1.1 i, hcomp_z0 x i⟩ : (Z0 (F i)).Carrier) = (Z0 (F i)).zero :=
          Subtype.ext (Classical.choose_spec x.1.2 i hi)
        rw [hz]; exact map_zero (u i))
      (fun i hi => by
        have hz : (⟨x.1.1 i, hcomp_z0 x i⟩ : (Z0 (F i)).Carrier) = (Z0 (F i)).zero :=
          Subtype.ext (Classical.choose_spec x.1.2 i (fun h => hi (hU h)))
        rw [hz]; exact map_zero (u i))
  have hPre_wd : ∀ a b : (Z0 S).Carrier, B0Rel S a b → hPre a = hPre b := by
    classical
    intro a b ⟨w, hw⟩
    let sa := Classical.choose a.1.2
    let sb := Classical.choose b.1.2
    let sab := sa ∪ sb
    rw [hPre_eq_fold a sab Finset.subset_union_left,
        hPre_eq_fold b sab Finset.subset_union_right]
    apply Finset.fold_congr
    intro i _
    congr 1
    apply Quot.sound
    refine ⟨w.1 i, ?_⟩
    have hwi := congrArg (fun t : (S.grp 0).Carrier => t.1 i) hw
    rw [ccCoprod_proj_cast (Int.sub_self 1) ((S.d 1).toFun w) i] at hwi
    exact hwi
  have hPre_add : ∀ a b : (Z0 S).Carrier, hPre ((Z0 S).add a b) = T.add (hPre a) (hPre b) := by
    classical
    intro a b
    let sa := Classical.choose a.1.2
    let sb := Classical.choose b.1.2
    let sab := Classical.choose ((Z0 S).add a b).1.2
    let U := sa ∪ sb ∪ sab
    rw [hPre_eq_fold ((Z0 S).add a b) U Finset.subset_union_right,
        hPre_eq_fold a U (Finset.subset_union_left.trans Finset.subset_union_left),
        hPre_eq_fold b U (Finset.subset_union_right.trans Finset.subset_union_left),
        ← fold_add_dist]
    apply Finset.fold_congr
    intro i _
    refine Eq.trans ?_ ((u i).map_add _ _)
    congr 1
  let h : AbHom (H0Obj S) T :=
    { toFun := Quot.lift hPre hPre_wd
      map_add := fun q1 q2 => Quot.inductionOn q1 fun a1 => Quot.inductionOn q2 fun a2 => hPre_add a1 a2 }
  refine ⟨h, fun i => abHom_ext fun q => Quot.inductionOn q fun a => ?_, fun h' hh' => abHom_ext fun q => Quot.inductionOn q fun a => ?_⟩
  · let z : (Z0 S).Carrier := (H0ZMap (ccCoprodInj ι F i)).toFun a
    show hPre z = (u i).toFun (Quot.mk (B0Rel (F i)) a)
    dsimp only [hPre]
    rw [fold_single T _ (Classical.choose z.1.2) i
      (fun j hj => by
        have hz : (⟨z.1.1 j, hcomp_z0 z j⟩ : (Z0 (F j)).Carrier) = (Z0 (F j)).zero :=
          Subtype.ext (Classical.choose_spec z.1.2 j hj)
        rw [hz]; exact map_zero (u j))
      (fun j hj => by
        have hz : (⟨z.1.1 j, hcomp_z0 z j⟩ : (Z0 (F j)).Carrier) = (Z0 (F j)).zero :=
          Subtype.ext (abCoprodInj_apply_ne ι (fun k => (F k).grp 0) hj a.1)
        rw [hz]; exact map_zero (u j))]
    congr 1; apply congrArg (Quot.mk (B0Rel (F i))); apply Subtype.ext
    exact abCoprodInj_apply_same ι (fun k => (F k).grp 0) i a.1
  · have : Std.Commutative (Z0 S).add := ⟨(Z0 S).add_comm⟩
    have : Std.Associative (Z0 S).add := ⟨(Z0 S).add_assoc⟩
    have : Std.Commutative (H0Obj S).add := ⟨(H0Obj S).add_comm⟩
    have : Std.Associative (H0Obj S).add := ⟨(H0Obj S).add_assoc⟩
    have : Std.Commutative (abCoprod ι (fun i => (F i).grp 0)).add :=
      ⟨(abCoprod ι (fun i => (F i).grp 0)).add_comm⟩
    have : Std.Associative (abCoprod ι (fun i => (F i).grp 0)).add :=
      ⟨(abCoprod ι (fun i => (F i).grp 0)).add_assoc⟩
    let sa := Classical.choose a.1.2
    have ha_fold_grp := abCoprod_elem_eq_fold a.1 sa (Classical.choose_spec a.1.2)
    have : Std.Commutative (S.grp 0).add := ⟨(S.grp 0).add_comm⟩
    have : Std.Associative (S.grp 0).add := ⟨(S.grp 0).add_assoc⟩
    let toS0 : AbHom (Z0 S) (S.grp 0) := { toFun := fun z => z.1, map_add := fun _ _ => rfl }
    have ha_fold_z0 : a = sa.fold (Z0 S).add (Z0 S).zero
        (fun i => (H0ZMap (ccCoprodInj ι F i)).toFun ⟨a.1.1 i, hcomp_z0 a i⟩) := by
      apply Subtype.ext
      change a.1 = toS0.toFun (sa.fold (Z0 S).add (Z0 S).zero
        (fun i => (H0ZMap (ccCoprodInj ι F i)).toFun ⟨a.1.1 i, hcomp_z0 a i⟩))
      rw [fold_map_hom toS0]
      exact ha_fold_grp
    let toH0 : AbHom (Z0 S) (H0Obj S) := { toFun := Quot.mk (B0Rel S), map_add := fun _ _ => rfl }
    have hq_fold : Quot.mk (B0Rel S) a = sa.fold (H0Obj S).add (H0Obj S).zero
        (fun i => (H0HoMap (Quot.mk _ (ccCoprodInj ι F i))).toFun (Quot.mk (B0Rel (F i)) ⟨a.1.1 i, hcomp_z0 a i⟩)) := by
      change toH0.toFun a = _
      conv_lhs => rw [ha_fold_z0, fold_map_hom toH0]
      rfl
    show h'.toFun (Quot.mk (B0Rel S) a) = hPre a
    conv_lhs => rw [hq_fold, fold_map_hom h']
    dsimp only [hPre]
    apply Finset.fold_congr
    intro i _
    exact congrArg (fun φ : AbHom (H0Obj (F i)) T => φ.toFun (Quot.mk (B0Rel (F i)) ⟨a.1.1 i, hcomp_z0 a i⟩)) (hh' i)

lemma H0_map_id (X : ChainComplex) :
    H0HoMap (stdChainHoCat.id X) = AbHom.id (H0Obj X) := by
  rw [stdChainHoCat_isStandard.1 X]
  exact abHom_ext fun q => Quot.inductionOn q fun a => by
    apply congrArg (Quot.mk (B0Rel X)); apply Subtype.ext; rfl

lemma H0_map_comp {A B C : ChainComplex} (g : ChainHoHom B C) (f : ChainHoHom A B) :
    H0HoMap (stdChainHoCat.comp g f) = AbHom.comp (H0HoMap g) (H0HoMap f) :=
  Quot.inductionOn g fun g0 => Quot.inductionOn f fun f0 => by
    rw [stdChainHoCat_isStandard.2.1 g0 f0]
    exact abHom_ext fun q => Quot.inductionOn q fun a => by
      apply congrArg (Quot.mk (B0Rel C)); apply Subtype.ext; rfl

noncomputable def H0Functor : KainenHomologyFunctor stdChainHoCat where
  obj := H0Obj
  map := H0HoMap
  map_id := H0_map_id
  map_comp := H0_map_comp
  map_zero X Y := by
    rw [stdChainHoCat_isStandard.2.2.1 X Y]
    exact abHom_ext fun q => Quot.inductionOn q fun a => by
      apply congrArg (Quot.mk (B0Rel Y)); apply Subtype.ext; rfl
  exact_on_cofiber := by
    rintro A X B f g ⟨f0, hB, hf, hg⟩
    subst hB
    subst hf
    change g = Quot.mk _ (mappingConeIncl f0) at hg
    subst hg
    exact H0_exact_mappingCone f0
  preserves_coprod := by
    intro ι F S inj hcop
    exact preserves_all_coprod H0Obj H0HoMap H0_map_id H0_map_comp
      H0_preserves_ccCoprod hcop

/-! ### Mod-2 Reduction and H_0(-; F_2) -/

def TwoRel (G : AbGrp) (x y : G.Carrier) : Prop :=
  ∃ z : G.Carrier, G.add x (G.neg y) = G.add z z

lemma twoRel_refl (G : AbGrp) (x : G.Carrier) : TwoRel G x x :=
  ⟨G.zero, by rw [add_right_neg, G.zero_add]⟩

lemma twoRel_symm (G : AbGrp) {x y : G.Carrier} (h : TwoRel G x y) : TwoRel G y x := by
  obtain ⟨z, hz⟩ := h
  refine ⟨G.neg z, ?_⟩
  have hneg := congrArg G.neg hz
  rw [neg_add, neg_neg, G.add_comm] at hneg
  rw [hneg, neg_add]

lemma twoRel_trans (G : AbGrp) {x y w : G.Carrier} (h1 : TwoRel G x y) (h2 : TwoRel G y w) :
    TwoRel G x w := by
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  refine ⟨G.add z1 z2, ?_⟩
  have hsum : G.add x (G.neg w) = G.add (G.add x (G.neg y)) (G.add y (G.neg w)) := by
    rw [G.add_assoc, ← G.add_assoc (G.neg y), G.add_left_neg, G.zero_add]
  rw [hsum, hz1, hz2, add_comm_4]

lemma twoRel_add (G : AbGrp) {x1 x2 y1 y2 : G.Carrier}
    (h1 : TwoRel G x1 x2) (h2 : TwoRel G y1 y2) :
    TwoRel G (G.add x1 y1) (G.add x2 y2) := by
  obtain ⟨z1, hz1⟩ := h1
  obtain ⟨z2, hz2⟩ := h2
  refine ⟨G.add z1 z2, ?_⟩
  rw [neg_add, add_comm_4, hz1, hz2, add_comm_4]

lemma twoRel_neg (G : AbGrp) {x y : G.Carrier} (h : TwoRel G x y) :
    TwoRel G (G.neg x) (G.neg y) := by
  obtain ⟨z, hz⟩ := h
  refine ⟨G.neg z, ?_⟩
  have h1 := congrArg G.neg hz
  rw [neg_add] at h1
  rw [h1, neg_add]

lemma quot_twoRel_iff (G : AbGrp) (x y : G.Carrier) :
    (Quot.mk (TwoRel G) x = Quot.mk (TwoRel G) y) ↔ TwoRel G x y :=
  ⟨quot_mk_eq_of_equiv (twoRel_refl G) (twoRel_symm G) (twoRel_trans G), Quot.sound⟩

def mod2Grp (G : AbGrp) : AbGrp where
  Carrier := Quot (TwoRel G)
  zero := Quot.mk (TwoRel G) G.zero
  add := Quot.lift₂
    (fun x y => Quot.mk (TwoRel G) (G.add x y))
    (fun x _ _ h => Quot.sound (twoRel_add G (twoRel_refl G x) h))
    (fun _ _ y h => Quot.sound (twoRel_add G h (twoRel_refl G y)))
  neg := Quot.lift
    (fun x => Quot.mk (TwoRel G) (G.neg x))
    (fun _ _ h => Quot.sound (twoRel_neg G h))
  add_assoc a b c :=
    Quot.inductionOn a fun a0 => Quot.inductionOn b fun b0 => Quot.inductionOn c fun c0 =>
      congrArg (Quot.mk (TwoRel G)) (G.add_assoc a0 b0 c0)
  zero_add a := Quot.inductionOn a fun a0 => congrArg (Quot.mk (TwoRel G)) (G.zero_add a0)
  add_comm a b := Quot.inductionOn a fun a0 => Quot.inductionOn b fun b0 =>
    congrArg (Quot.mk (TwoRel G)) (G.add_comm a0 b0)
  add_left_neg a := Quot.inductionOn a fun a0 => congrArg (Quot.mk (TwoRel G)) (G.add_left_neg a0)

lemma mod2Grp_two_torsion (G : AbGrp) (q : (mod2Grp G).Carrier) :
    (mod2Grp G).add q q = (mod2Grp G).zero := by
  refine Quot.inductionOn q fun x => Quot.sound ⟨x, ?_⟩
  rw [neg_zero, add_zero]

def mod2Hom {G H : AbGrp} (f : AbHom G H) : AbHom (mod2Grp G) (mod2Grp H) where
  toFun := Quot.lift
    (fun x => Quot.mk (TwoRel H) (f.toFun x))
    (fun _ _ ⟨z, hz⟩ => Quot.sound ⟨f.toFun z, by
      rw [← map_neg f, ← f.map_add, hz, f.map_add]⟩)
  map_add q1 q2 := Quot.inductionOn q1 fun x1 => Quot.inductionOn q2 fun x2 =>
    congrArg (Quot.mk (TwoRel H)) (f.map_add x1 x2)

def mod2CC (X : ChainComplex) : ChainComplex where
  grp n := mod2Grp (X.grp n)
  d n := mod2Hom (X.d n)
  d_sq n q := Quot.inductionOn q fun x => congrArg (Quot.mk (TwoRel _)) (X.d_sq n x)

def mod2Map {A B : ChainComplex} (f : ChainMap A B) : ChainMap (mod2CC A) (mod2CC B) where
  fn n := mod2Hom (f.fn n)
  comm n q := Quot.inductionOn q fun x => congrArg (Quot.mk (TwoRel _)) (f.comm n x)

lemma mod2_cast_mk {G : Int → AbGrp} {m n : Int} (hm : m = n) (y : (G m).Carrier) :
    @Eq.rec Int m (fun k _ => (mod2Grp (G k)).Carrier) (Quot.mk (TwoRel (G m)) y) n hm =
      Quot.mk (TwoRel (G n)) (hm ▸ y) := by
  cases hm; rfl

lemma mod2Map_homotopy {A B : ChainComplex} {f g : ChainMap A B} (h : ChainHomotopy f g) :
    ChainHomotopy (mod2Map f) (mod2Map g) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun n => mod2Hom (s n), fun n q => Quot.inductionOn q fun x => ?_⟩
  dsimp only [mod2CC, mod2Map]
  have hm1 : @Eq.rec Int (n + 1 - 1) (fun k _ => (mod2Grp (B.grp k)).Carrier)
      ((mod2Hom (B.d (n + 1))).toFun ((mod2Hom (s n)).toFun (Quot.mk (TwoRel (A.grp n)) x))) n (Int.add_sub_cancel n 1) =
      (Quot.mk (TwoRel (B.grp n)) ((Int.add_sub_cancel n 1) ▸ ((B.d (n + 1)).toFun ((s n).toFun x))) : (mod2Grp (B.grp n)).Carrier) :=
    mod2_cast_mk (G := B.grp) (Int.add_sub_cancel n 1) ((B.d (n + 1)).toFun ((s n).toFun x))
  have hm2 : @Eq.rec Int (n - 1 + 1) (fun k _ => (mod2Grp (B.grp k)).Carrier)
      ((mod2Hom (s (n - 1))).toFun ((mod2Hom (A.d n)).toFun (Quot.mk (TwoRel (A.grp n)) x))) n (Int.sub_add_cancel n 1) =
      (Quot.mk (TwoRel (B.grp n)) ((Int.sub_add_cancel n 1) ▸ ((s (n - 1)).toFun ((A.d n).toFun x))) : (mod2Grp (B.grp n)).Carrier) :=
    mod2_cast_mk (G := B.grp) (Int.sub_add_cancel n 1) ((s (n - 1)).toFun ((A.d n).toFun x))
  rw [hm1, hm2]
  exact congrArg (Quot.mk (TwoRel (B.grp n))) (hs n x)

def mod2HoMap {A B : ChainComplex} : ChainHoHom A B → ChainHoHom (mod2CC A) (mod2CC B) :=
  Quot.lift (fun f => Quot.mk _ (mod2Map f)) (fun _ _ h => Quot.sound (mod2Map_homotopy h))

lemma cast_neg_neg (G : Int → AbGrp) {m n : Int} (h : m = n) (y : (G m).Carrier) :
    (G n).neg (h ▸ (G m).neg y) = h ▸ y := by
  cases h; exact neg_neg (G m) y

lemma cone_d_pair {A X : ChainComplex} (f0 : ChainMap A X) {m n : Int} (h : m = n)
    (y1 : (X.grp m).Carrier) (a0 : (A.grp m).Carrier) :
    (h ▸ (((X.grp m).add y1 ((f0.fn m).toFun a0),
      (A.grp (m - 1)).neg ((A.d m).toFun a0)) : ((mappingCone f0).grp m).Carrier) :
      ((mappingCone f0).grp n).Carrier) =
    ((X.grp n).add (h ▸ y1) ((f0.fn n).toFun (h ▸ a0)),
     (A.grp (n - 1)).neg ((A.d n).toFun (h ▸ a0))) := by
  cases h; rfl

lemma H0Mod2_exact_mappingCone {A X : ChainComplex} (f0 : ChainMap A X) :
    IsExactAt (H0HoMap (mod2HoMap (Quot.mk _ f0)))
      (H0HoMap (mod2HoMap (Quot.mk _ (mappingConeIncl f0)))) := by
  intro q
  refine Quot.inductionOn q fun c => ?_
  obtain ⟨x, hx⟩ := Quot.exists_rep c.1
  constructor
  · intro h0
    change Quot.mk (B0Rel (mod2CC (mappingCone f0))) ((H0ZMap (mod2Map (mappingConeIncl f0))).toFun c) =
      Quot.mk (B0Rel (mod2CC (mappingCone f0))) (Z0 (mod2CC (mappingCone f0))).zero at h0
    obtain ⟨w, hw⟩ := (quot_b0Rel_iff (mod2CC (mappingCone f0)) _ _).mp h0
    obtain ⟨⟨x1, a0⟩, hwrep⟩ := Quot.exists_rep w
    rw [← hwrep] at hw
    have hw' : Quot.mk (TwoRel ((mappingCone f0).grp 0))
        ((X.grp 0).add x ((X.grp 0).neg (X.grp 0).zero),
         (A.grp (0 - 1)).add (A.grp (0 - 1)).zero ((A.grp (0 - 1)).neg (A.grp (0 - 1)).zero)) =
      Quot.mk (TwoRel ((mappingCone f0).grp 0)) ((Int.sub_self 1) ▸ (((mappingCone f0).d 1).toFun (x1, a0))) := by
      have hLHS : Quot.mk (TwoRel ((mappingCone f0).grp 0))
          (((mappingCone f0).grp 0).add (((mappingConeIncl f0).fn 0).toFun x)
            (((mappingCone f0).grp 0).neg ((mappingCone f0).grp 0).zero)) =
          ((mod2Grp ((mappingCone f0).grp 0)).add
            ((mod2Hom ((mappingConeIncl f0).fn 0)).toFun c.1)
            ((mod2Grp ((mappingCone f0).grp 0)).neg (mod2Grp ((mappingCone f0).grp 0)).zero)) := by
        rw [← hx]; rfl
      refine (hLHS.trans hw).trans ?_
      exact mod2_cast_mk (G := (mappingCone f0).grp) (Int.sub_self 1) (((mappingCone f0).d 1).toFun (x1, a0))
    obtain ⟨⟨z1, z2⟩, hz⟩ := (quot_twoRel_iff ((mappingCone f0).grp 0) _ _).mp hw'
    have hcd : (Int.sub_self 1) ▸ (((mappingCone f0).d 1).toFun (x1, a0)) =
        ((X.grp 0).add ((Int.sub_self 1) ▸ (X.d 1).toFun x1) ((f0.fn 0).toFun ((Int.sub_self 1) ▸ a0)),
         (A.grp (0 - 1)).neg ((A.d 0).toFun ((Int.sub_self 1) ▸ a0))) :=
      cone_d_pair f0 (Int.sub_self 1) ((X.d 1).toFun x1) a0
    rw [hcd] at hz
    have hz1 : (X.grp 0).add x ((X.grp 0).neg ((X.grp 0).add ((Int.sub_self 1) ▸ (X.d 1).toFun x1) ((f0.fn 0).toFun ((Int.sub_self 1) ▸ a0)))) =
        (X.grp 0).add z1 z1 := by
      have h := congrArg Prod.fst hz
      dsimp only [mappingCone] at h
      rw [neg_zero, add_zero] at h
      exact h
    have hz2 : (A.d 0).toFun ((Int.sub_self 1) ▸ a0) = (A.grp (0 - 1)).add z2 z2 := by
      have h := congrArg Prod.snd hz
      dsimp only [mappingCone] at h
      rw [neg_zero, add_zero, (A.grp (0 - 1)).zero_add, neg_neg] at h
      exact h
    have ha0_z : ((mod2CC A).d 0).toFun (Quot.mk (TwoRel (A.grp 0)) ((Int.sub_self 1) ▸ a0)) =
        ((mod2CC A).grp (0 - 1)).zero := by
      apply Quot.sound
      refine ⟨z2, ?_⟩
      rw [neg_zero, add_zero]
      exact hz2
    let a0' : (Z0 (mod2CC A)).Carrier := ⟨Quot.mk (TwoRel (A.grp 0)) ((Int.sub_self 1) ▸ a0), ha0_z⟩
    refine ⟨Quot.mk (B0Rel (mod2CC A)) a0', Quot.sound ?_⟩
    refine ⟨Quot.mk (TwoRel (X.grp 1)) ((X.grp 1).neg x1), ?_⟩
    change (mod2Grp (X.grp 0)).add ((mod2Hom (f0.fn 0)).toFun (Quot.mk (TwoRel (A.grp 0)) ((Int.sub_self 1) ▸ a0)))
        ((mod2Grp (X.grp 0)).neg c.1) =
      (Int.sub_self 1) ▸ (mod2Hom (X.d 1)).toFun (Quot.mk (TwoRel (X.grp 1)) ((X.grp 1).neg x1))
    refine Eq.trans ?_ (mod2_cast_mk (G := X.grp) (Int.sub_self 1) ((X.d 1).toFun ((X.grp 1).neg x1))).symm
    rw [← hx]
    apply Quot.sound
    refine ⟨(X.grp 0).neg z1, ?_⟩
    show (X.grp 0).add ((X.grp 0).add ((f0.fn 0).toFun ((Int.sub_self 1) ▸ a0)) ((X.grp 0).neg x))
        ((X.grp 0).neg ((Int.sub_self 1) ▸ (X.d 1).toFun ((X.grp 1).neg x1))) =
      (X.grp 0).add ((X.grp 0).neg z1) ((X.grp 0).neg z1)
    rw [map_neg (X.d 1) x1, cast_neg_neg X.grp (Int.sub_self 1) ((X.d 1).toFun x1)]
    have hneg := congrArg (X.grp 0).neg hz1
    rw [neg_add, neg_neg, neg_add] at hneg
    have hlhs_eq : (X.grp 0).add ((X.grp 0).add ((f0.fn 0).toFun ((Int.sub_self 1) ▸ a0)) ((X.grp 0).neg x))
        ((Int.sub_self 1) ▸ (X.d 1).toFun x1) =
      (X.grp 0).add ((X.grp 0).neg x)
        ((X.grp 0).add ((Int.sub_self 1) ▸ (X.d 1).toFun x1) ((f0.fn 0).toFun ((Int.sub_self 1) ▸ a0))) := by
      rw [(X.grp 0).add_comm ((f0.fn 0).toFun ((Int.sub_self 1) ▸ a0)) ((X.grp 0).neg x),
          (X.grp 0).add_assoc, (X.grp 0).add_comm ((f0.fn 0).toFun ((Int.sub_self 1) ▸ a0))]
    rw [hlhs_eq]
    exact hneg
  · rintro ⟨qa, hqa⟩
    refine Quot.inductionOn qa (fun a hqa' => ?_) hqa
    obtain ⟨w, hw⟩ := (quot_b0Rel_iff (mod2CC X) _ _).mp hqa'
    obtain ⟨x1, hx1⟩ := Quot.exists_rep w
    obtain ⟨a0, ha0⟩ := Quot.exists_rep a.1
    rw [← hx1] at hw
    have hw' : Quot.mk (TwoRel (X.grp 0))
        ((X.grp 0).add ((f0.fn 0).toFun a0) ((X.grp 0).neg x)) =
      Quot.mk (TwoRel (X.grp 0)) ((Int.sub_self 1) ▸ (X.d 1).toFun x1) := by
      have hL : Quot.mk (TwoRel (X.grp 0))
          ((X.grp 0).add ((f0.fn 0).toFun a0) ((X.grp 0).neg x)) =
          (mod2Grp (X.grp 0)).add ((mod2Hom (f0.fn 0)).toFun a.1) ((mod2Grp (X.grp 0)).neg c.1) := by
        rw [← ha0, ← hx]; rfl
      refine (hL.trans hw).trans ?_
      exact mod2_cast_mk (G := X.grp) (Int.sub_self 1) ((X.d 1).toFun x1)
    obtain ⟨z1, hz1⟩ := (quot_twoRel_iff (X.grp 0) _ _).mp hw'
    have ha0_cyc : Quot.mk (TwoRel (A.grp (0 - 1))) ((A.d 0).toFun a0) =
        Quot.mk (TwoRel (A.grp (0 - 1))) (A.grp (0 - 1)).zero := by
      have h := a.2
      rw [← ha0] at h
      exact h
    obtain ⟨z2, hz2⟩ := (quot_twoRel_iff (A.grp (0 - 1)) _ _).mp ha0_cyc
    rw [neg_zero, add_zero] at hz2
    apply Quot.sound
    refine ⟨Quot.mk (TwoRel ((mappingCone f0).grp 1)) ((X.grp 1).neg x1, (Int.sub_self 1).symm ▸ a0), ?_⟩
    change (mod2Grp ((mappingCone f0).grp 0)).add ((mod2Hom ((mappingConeIncl f0).fn 0)).toFun c.1)
        ((mod2Grp ((mappingCone f0).grp 0)).neg (mod2Grp ((mappingCone f0).grp 0)).zero) =
      (Int.sub_self 1) ▸ (mod2Hom ((mappingCone f0).d 1)).toFun
        (Quot.mk (TwoRel ((mappingCone f0).grp 1)) ((X.grp 1).neg x1, (Int.sub_self 1).symm ▸ a0))
    rw [← hx]
    refine Eq.trans ?_ (mod2_cast_mk (G := (mappingCone f0).grp) (Int.sub_self 1)
      (((mappingCone f0).d 1).toFun ((X.grp 1).neg x1, (Int.sub_self 1).symm ▸ a0))).symm
    apply Quot.sound
    refine ⟨((X.grp 0).neg z1, z2), ?_⟩
    show ((mappingCone f0).grp 0).add
        (((mappingCone f0).grp 0).add (((mappingConeIncl f0).fn 0).toFun x) (((mappingCone f0).grp 0).neg ((mappingCone f0).grp 0).zero))
        (((mappingCone f0).grp 0).neg ((Int.sub_self 1) ▸ (((mappingCone f0).d 1).toFun ((X.grp 1).neg x1, (Int.sub_self 1).symm ▸ a0)))) =
      ((mappingCone f0).grp 0).add ((X.grp 0).neg z1, z2) ((X.grp 0).neg z1, z2)
    have hcd : (Int.sub_self 1) ▸ (((mappingCone f0).d 1).toFun ((X.grp 1).neg x1, (Int.sub_self 1).symm ▸ a0)) =
        ((X.grp 0).add ((Int.sub_self 1) ▸ (X.d 1).toFun ((X.grp 1).neg x1)) ((f0.fn 0).toFun a0),
         (A.grp (0 - 1)).neg ((A.d 0).toFun a0)) := by
      refine (cone_d_pair f0 (Int.sub_self 1) ((X.d 1).toFun ((X.grp 1).neg x1)) ((Int.sub_self 1).symm ▸ a0)).trans ?_
      have hcc : (Int.sub_self 1) ▸ ((Int.sub_self 1).symm ▸ a0) = a0 :=
        cast_compose (G := A.grp) (Int.sub_self 1).symm (Int.sub_self 1) a0
      apply Prod.ext <;> simp only [hcc]
    rw [hcd]
    apply Prod.ext
    · show (X.grp 0).add ((X.grp 0).add x ((X.grp 0).neg (X.grp 0).zero))
          ((X.grp 0).neg ((X.grp 0).add ((Int.sub_self 1) ▸ (X.d 1).toFun ((X.grp 1).neg x1)) ((f0.fn 0).toFun a0))) =
        (X.grp 0).add ((X.grp 0).neg z1) ((X.grp 0).neg z1)
      rw [neg_zero, add_zero, neg_add, map_neg (X.d 1), cast_neg_neg X.grp (Int.sub_self 1) ((X.d 1).toFun x1)]
      have hneg := congrArg (X.grp 0).neg hz1
      rw [neg_add, neg_neg] at hneg
      have hlhs_eq : (X.grp 0).add x ((X.grp 0).add ((Int.sub_self 1) ▸ (X.d 1).toFun x1)
          ((X.grp 0).neg ((f0.fn 0).toFun a0))) =
        (X.grp 0).add ((X.grp 0).neg ((X.grp 0).add ((f0.fn 0).toFun a0) ((X.grp 0).neg x)))
          ((Int.sub_self 1) ▸ (X.d 1).toFun x1) := by
        rw [neg_add, neg_neg, (X.grp 0).add_comm ((X.grp 0).neg ((f0.fn 0).toFun a0)) x,
            (X.grp 0).add_assoc, (X.grp 0).add_comm ((X.grp 0).neg ((f0.fn 0).toFun a0))]
      rw [hlhs_eq]
      exact hneg.trans (neg_add (X.grp 0) z1 z1)
    · show (A.grp (0 - 1)).add ((A.grp (0 - 1)).add (A.grp (0 - 1)).zero ((A.grp (0 - 1)).neg (A.grp (0 - 1)).zero))
          ((A.grp (0 - 1)).neg ((A.grp (0 - 1)).neg ((A.d 0).toFun a0))) =
        (A.grp (0 - 1)).add z2 z2
      rw [neg_zero, add_zero, (A.grp (0 - 1)).zero_add, neg_neg]
      exact hz2

lemma H0Mod2_preserves_ccCoprod (ι : Type) (F : ι → ChainComplex) :
    IsAbCoproduct ι (fun i => H0Obj (mod2CC (F i))) (H0Obj (mod2CC (ccCoprod ι F)))
      (fun i => H0HoMap (mod2HoMap (Quot.mk _ (ccCoprodInj ι F i)))) := by
  intro T u
  let S := ccCoprod ι F
  have hcomp_z0 : ∀ (a : (Z0 (mod2CC S)).Carrier) (a0 : (S.grp 0).Carrier),
      Quot.mk (TwoRel (S.grp 0)) a0 = a.1 →
      ∀ i : ι, ((mod2CC (F i)).d 0).toFun (Quot.mk (TwoRel ((F i).grp 0)) (a0.1 i)) =
        ((mod2CC (F i)).grp (0 - 1)).zero := by
    intro a a0 ha0 i
    have ha := a.2
    rw [← ha0] at ha
    obtain ⟨z, hz⟩ := (quot_twoRel_iff (S.grp (0 - 1)) _ _).mp ha
    rw [neg_zero, add_zero] at hz
    apply Quot.sound
    refine ⟨z.1 i, ?_⟩
    rw [neg_zero, add_zero]
    exact congrArg (fun t : (S.grp (0 - 1)).Carrier => t.1 i) hz
  have : Std.Commutative T.add := ⟨T.add_comm⟩
  have : Std.Associative T.add := ⟨T.add_assoc⟩
  let hPre : (Z0 (mod2CC S)).Carrier → T.Carrier := fun a =>
    let a0 := Classical.choose (Quot.exists_rep a.1)
    let ha0 := Classical.choose_spec (Quot.exists_rep a.1)
    (Classical.choose a0.2).fold T.add T.zero
      (fun i => (u i).toFun (Quot.mk (B0Rel (mod2CC (F i)))
        ⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩))
  have hPre_wd_rep : ∀ (a b : (Z0 (mod2CC S)).Carrier)
      (a0 b0 : (S.grp 0).Carrier) (ha0 : Quot.mk _ a0 = a.1) (hb0 : Quot.mk _ b0 = b.1),
      B0Rel (mod2CC S) a b →
      (Classical.choose a0.2).fold T.add T.zero
        (fun i => (u i).toFun (Quot.mk (B0Rel (mod2CC (F i)))
          ⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩)) =
      (Classical.choose b0.2).fold T.add T.zero
        (fun i => (u i).toFun (Quot.mk (B0Rel (mod2CC (F i)))
          ⟨Quot.mk (TwoRel _) (b0.1 i), hcomp_z0 b b0 hb0 i⟩)) := by
    classical
    intro a b a0 b0 ha0 hb0 ⟨w, hw⟩
    obtain ⟨w0, hw0⟩ := Quot.exists_rep w
    rw [← hw0, ← ha0, ← hb0] at hw
    have hw' : Quot.mk (TwoRel (S.grp 0)) ((S.grp 0).add a0 ((S.grp 0).neg b0)) =
        Quot.mk (TwoRel (S.grp 0)) ((Int.sub_self 1) ▸ ((S.d 1).toFun w0)) :=
      hw.trans (mod2_cast_mk (G := S.grp) (Int.sub_self 1) ((S.d 1).toFun w0))
    obtain ⟨z, hz⟩ := (quot_twoRel_iff (S.grp 0) _ _).mp hw'
    let sa := Classical.choose a0.2
    let sb := Classical.choose b0.2
    let sab := sa ∪ sb
    have hsa := Classical.choose_spec a0.2
    have hsb := Classical.choose_spec b0.2
    have ha_eq := fold_eq_of_subset T
      (fun i => (u i).toFun (Quot.mk (B0Rel (mod2CC (F i))) ⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩))
      sa sab
      (fun i hi => by
        have hzi : (⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩ : (Z0 (mod2CC (F i))).Carrier) =
            (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsa i hi))
        rw [hzi]; exact map_zero (u i))
      (fun i hi => by
        have hzi : (⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩ : (Z0 (mod2CC (F i))).Carrier) =
            (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsa i (fun h => hi (Finset.mem_union_left _ h))))
        rw [hzi]; exact map_zero (u i))
    have hb_eq := fold_eq_of_subset T
      (fun i => (u i).toFun (Quot.mk (B0Rel (mod2CC (F i))) ⟨Quot.mk (TwoRel _) (b0.1 i), hcomp_z0 b b0 hb0 i⟩))
      sb sab
      (fun i hi => by
        have hzi : (⟨Quot.mk (TwoRel _) (b0.1 i), hcomp_z0 b b0 hb0 i⟩ : (Z0 (mod2CC (F i))).Carrier) =
            (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsb i hi))
        rw [hzi]; exact map_zero (u i))
      (fun i hi => by
        have hzi : (⟨Quot.mk (TwoRel _) (b0.1 i), hcomp_z0 b b0 hb0 i⟩ : (Z0 (mod2CC (F i))).Carrier) =
            (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsb i (fun h => hi (Finset.mem_union_right _ h))))
        rw [hzi]; exact map_zero (u i))
    rw [ha_eq, hb_eq]
    apply Finset.fold_congr
    intro i _
    congr 1
    apply Quot.sound
    refine ⟨Quot.mk (TwoRel ((F i).grp 1)) (w0.1 i), ?_⟩
    refine Eq.trans ?_ (mod2_cast_mk (G := (F i).grp) (Int.sub_self 1) (((F i).d 1).toFun (w0.1 i))).symm
    apply Quot.sound
    refine ⟨z.1 i, ?_⟩
    have hzi := congrArg (fun t : (S.grp 0).Carrier => t.1 i) hz
    dsimp only [S] at hzi
    change ((F i).grp 0).add (((F i).grp 0).add (a0.1 i) (((F i).grp 0).neg (b0.1 i)))
        (((F i).grp 0).neg (((Int.sub_self 1 ▸ ((ccCoprod ι F).d 1).toFun w0) : ((ccCoprod ι F).grp 0).Carrier).1 i)) =
      ((F i).grp 0).add (z.1 i) (z.1 i) at hzi
    rw [ccCoprod_proj_cast (Int.sub_self 1) (((ccCoprod ι F).d 1).toFun w0) i] at hzi
    exact hzi
  have hPre_wd : ∀ a b : (Z0 (mod2CC S)).Carrier, B0Rel (mod2CC S) a b → hPre a = hPre b := fun a b hab =>
    hPre_wd_rep a b _ _ (Classical.choose_spec (Quot.exists_rep a.1))
      (Classical.choose_spec (Quot.exists_rep b.1)) hab
  have hPre_add : ∀ a b : (Z0 (mod2CC S)).Carrier, hPre ((Z0 (mod2CC S)).add a b) = T.add (hPre a) (hPre b) := by
    classical
    intro a b
    let a0 := Classical.choose (Quot.exists_rep a.1)
    let ha0 := Classical.choose_spec (Quot.exists_rep a.1)
    let b0 := Classical.choose (Quot.exists_rep b.1)
    let hb0 := Classical.choose_spec (Quot.exists_rep b.1)
    let ab0 := (S.grp 0).add a0 b0
    have hab0 : Quot.mk (TwoRel (S.grp 0)) ab0 = ((Z0 (mod2CC S)).add a b).1 := by
      show Quot.mk (TwoRel (S.grp 0)) ((S.grp 0).add a0 b0) = (mod2Grp (S.grp 0)).add a.1 b.1
      rw [← ha0, ← hb0]; rfl
    have heq := hPre_wd_rep ((Z0 (mod2CC S)).add a b) ((Z0 (mod2CC S)).add a b)
      (Classical.choose (Quot.exists_rep ((Z0 (mod2CC S)).add a b).1)) ab0
      (Classical.choose_spec (Quot.exists_rep ((Z0 (mod2CC S)).add a b).1)) hab0
      (b0Rel_refl (mod2CC S) _)
    change hPre ((Z0 (mod2CC S)).add a b) = T.add (hPre a) (hPre b)
    dsimp only [hPre]
    rw [heq]
    let sa := Classical.choose a0.2
    let sb := Classical.choose b0.2
    let sab := Classical.choose ab0.2
    let U := sa ∪ sb ∪ sab
    have hsa := Classical.choose_spec a0.2
    have hsb := Classical.choose_spec b0.2
    have hsab := Classical.choose_spec ab0.2
    have ha_eq := fold_eq_of_subset T
      (fun i => (u i).toFun (Quot.mk (B0Rel (mod2CC (F i))) ⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩)) sa U
      (fun i hi => by have hz : (⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩ : (Z0 (mod2CC (F i))).Carrier) = (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsa i hi)); rw [hz]; exact map_zero (u i))
      (fun i hi => by have hz : (⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩ : (Z0 (mod2CC (F i))).Carrier) = (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsa i (fun h => hi (Finset.mem_union_left _ (Finset.mem_union_left _ h))))); rw [hz]; exact map_zero (u i))
    have hb_eq := fold_eq_of_subset T
      (fun i => (u i).toFun (Quot.mk (B0Rel (mod2CC (F i))) ⟨Quot.mk (TwoRel _) (b0.1 i), hcomp_z0 b b0 hb0 i⟩)) sb U
      (fun i hi => by have hz : (⟨Quot.mk (TwoRel _) (b0.1 i), hcomp_z0 b b0 hb0 i⟩ : (Z0 (mod2CC (F i))).Carrier) = (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsb i hi)); rw [hz]; exact map_zero (u i))
      (fun i hi => by have hz : (⟨Quot.mk (TwoRel _) (b0.1 i), hcomp_z0 b b0 hb0 i⟩ : (Z0 (mod2CC (F i))).Carrier) = (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsb i (fun h => hi (Finset.mem_union_left _ (Finset.mem_union_right _ h))))); rw [hz]; exact map_zero (u i))
    have hab_eq := fold_eq_of_subset T
      (fun i => (u i).toFun (Quot.mk (B0Rel (mod2CC (F i))) ⟨Quot.mk (TwoRel _) (ab0.1 i), hcomp_z0 ((Z0 (mod2CC S)).add a b) ab0 hab0 i⟩)) sab U
      (fun i hi => by have hz : (⟨Quot.mk (TwoRel _) (ab0.1 i), hcomp_z0 ((Z0 (mod2CC S)).add a b) ab0 hab0 i⟩ : (Z0 (mod2CC (F i))).Carrier) = (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsab i hi)); rw [hz]; exact map_zero (u i))
      (fun i hi => by have hz : (⟨Quot.mk (TwoRel _) (ab0.1 i), hcomp_z0 ((Z0 (mod2CC S)).add a b) ab0 hab0 i⟩ : (Z0 (mod2CC (F i))).Carrier) = (Z0 (mod2CC (F i))).zero := Subtype.ext (congrArg (Quot.mk _) (hsab i (fun h => hi (Finset.mem_union_right _ h)))); rw [hz]; exact map_zero (u i))
    rw [hab_eq, ha_eq, hb_eq, ← fold_add_dist]
    apply Finset.fold_congr
    intro i _
    refine Eq.trans ?_ ((u i).map_add _ _)
    congr 1
  let h : AbHom (H0Obj (mod2CC S)) T :=
    { toFun := Quot.lift hPre hPre_wd
      map_add := fun q1 q2 => Quot.inductionOn q1 fun a1 => Quot.inductionOn q2 fun a2 => hPre_add a1 a2 }
  refine ⟨h, fun i => abHom_ext fun q => Quot.inductionOn q fun a => ?_, fun h' hh' => abHom_ext fun q => Quot.inductionOn q fun a => ?_⟩
  · obtain ⟨x0, hx0⟩ := Quot.exists_rep a.1
    let z : (Z0 (mod2CC S)).Carrier := (H0ZMap (mod2Map (ccCoprodInj ι F i))).toFun a
    let z0 : (S.grp 0).Carrier := ((ccCoprodInj ι F i).fn 0).toFun x0
    have hz0 : Quot.mk (TwoRel (S.grp 0)) z0 = z.1 := by
      show Quot.mk (TwoRel (S.grp 0)) (((ccCoprodInj ι F i).fn 0).toFun x0) =
        (mod2Hom ((ccCoprodInj ι F i).fn 0)).toFun a.1
      rw [← hx0]; rfl
    show hPre z = (u i).toFun (Quot.mk (B0Rel (mod2CC (F i))) a)
    dsimp only [hPre]
    rw [hPre_wd_rep z z _ z0 (Classical.choose_spec (Quot.exists_rep z.1)) hz0 (b0Rel_refl (mod2CC S) z)]
    rw [fold_single T _ (Classical.choose z0.2) i
      (fun j hj => by
        have hzj : (⟨Quot.mk (TwoRel _) (z0.1 j), hcomp_z0 z z0 hz0 j⟩ : (Z0 (mod2CC (F j))).Carrier) =
            (Z0 (mod2CC (F j))).zero := Subtype.ext (congrArg (Quot.mk _) (Classical.choose_spec z0.2 j hj))
        rw [hzj]; exact map_zero (u j))
      (fun j hj => by
        have hzj : (⟨Quot.mk (TwoRel _) (z0.1 j), hcomp_z0 z z0 hz0 j⟩ : (Z0 (mod2CC (F j))).Carrier) =
            (Z0 (mod2CC (F j))).zero := Subtype.ext (congrArg (Quot.mk _) (abCoprodInj_apply_ne ι (fun k => (F k).grp 0) hj x0))
        rw [hzj]; exact map_zero (u j))]
    congr 1; apply congrArg (Quot.mk (B0Rel (mod2CC (F i)))); apply Subtype.ext
    show Quot.mk (TwoRel _) (z0.1 i) = a.1
    rw [show z0.1 i = x0 from abCoprodInj_apply_same ι (fun k => (F k).grp 0) i x0, hx0]
  · have : Std.Commutative (mod2Grp (S.grp 0)).add := ⟨(mod2Grp (S.grp 0)).add_comm⟩
    have : Std.Associative (mod2Grp (S.grp 0)).add := ⟨(mod2Grp (S.grp 0)).add_assoc⟩
    have : Std.Commutative (Z0 (mod2CC S)).add := ⟨(Z0 (mod2CC S)).add_comm⟩
    have : Std.Associative (Z0 (mod2CC S)).add := ⟨(Z0 (mod2CC S)).add_assoc⟩
    have : Std.Commutative (H0Obj (mod2CC S)).add := ⟨(H0Obj (mod2CC S)).add_comm⟩
    have : Std.Associative (H0Obj (mod2CC S)).add := ⟨(H0Obj (mod2CC S)).add_assoc⟩
    have : Std.Commutative (abCoprod ι (fun i => (F i).grp 0)).add :=
      ⟨(abCoprod ι (fun i => (F i).grp 0)).add_comm⟩
    have : Std.Associative (abCoprod ι (fun i => (F i).grp 0)).add :=
      ⟨(abCoprod ι (fun i => (F i).grp 0)).add_assoc⟩
    let a0 := Classical.choose (Quot.exists_rep a.1)
    let ha0 := Classical.choose_spec (Quot.exists_rep a.1)
    let sa0 := Classical.choose a0.2
    have ha0_fold := abCoprod_elem_eq_fold a0 sa0 (Classical.choose_spec a0.2)
    let mkMod2 : AbHom (abCoprod ι (fun i => (F i).grp 0)) (mod2Grp (S.grp 0)) :=
      { toFun := Quot.mk (TwoRel (S.grp 0)), map_add := fun _ _ => rfl }
    have ha_fold_grp : a.1 = sa0.fold (mod2Grp (S.grp 0)).add (mod2Grp (S.grp 0)).zero
        (fun i => (mod2Hom ((ccCoprodInj ι F i).fn 0)).toFun (Quot.mk (TwoRel _) (a0.1 i))) := by
      rw [← ha0]
      have hfold := congrArg mkMod2.toFun ha0_fold
      rw [fold_map_hom mkMod2] at hfold
      exact hfold
    let toMod2S0 : AbHom (Z0 (mod2CC S)) (mod2Grp (S.grp 0)) :=
      { toFun := fun z => z.1, map_add := fun _ _ => rfl }
    have ha_fold_z0 : a = sa0.fold (Z0 (mod2CC S)).add (Z0 (mod2CC S)).zero
        (fun i => (H0ZMap (mod2Map (ccCoprodInj ι F i))).toFun
          ⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩) := by
      apply Subtype.ext
      change a.1 = toMod2S0.toFun (sa0.fold (Z0 (mod2CC S)).add (Z0 (mod2CC S)).zero
        (fun i => (H0ZMap (mod2Map (ccCoprodInj ι F i))).toFun
          ⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩))
      rw [fold_map_hom toMod2S0]
      exact ha_fold_grp
    let toH0 : AbHom (Z0 (mod2CC S)) (H0Obj (mod2CC S)) :=
      { toFun := Quot.mk (B0Rel (mod2CC S)), map_add := fun _ _ => rfl }
    have hq_fold : Quot.mk (B0Rel (mod2CC S)) a = sa0.fold (H0Obj (mod2CC S)).add (H0Obj (mod2CC S)).zero
        (fun i => (H0HoMap (mod2HoMap (Quot.mk _ (ccCoprodInj ι F i)))).toFun
          (Quot.mk (B0Rel (mod2CC (F i))) ⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩)) := by
      change toH0.toFun a = _
      conv_lhs => rw [ha_fold_z0, fold_map_hom toH0]
      rfl
    show h'.toFun (Quot.mk (B0Rel (mod2CC S)) a) = hPre a
    conv_lhs => rw [hq_fold, fold_map_hom h']
    dsimp only [hPre]
    apply Finset.fold_congr
    intro i _
    exact congrArg (fun φ : AbHom (H0Obj (mod2CC (F i))) T =>
      φ.toFun (Quot.mk (B0Rel (mod2CC (F i))) ⟨Quot.mk (TwoRel _) (a0.1 i), hcomp_z0 a a0 ha0 i⟩)) (hh' i)

lemma H0Mod2_map_id (X : ChainComplex) :
    H0HoMap (mod2HoMap (stdChainHoCat.id X)) = AbHom.id (H0Obj (mod2CC X)) := by
  apply abHom_ext; intro q
  refine Quot.inductionOn q fun a => ?_
  dsimp only [stdChainHoCat, mod2HoMap, H0HoMap, H0Map, AbHom.id]
  apply congrArg (Quot.mk (B0Rel _)); apply Subtype.ext
  change (mod2Hom ((ChainMap.id X).fn 0)).toFun a.1 = a.1
  obtain ⟨x, hx⟩ := Quot.exists_rep a.1
  rw [← hx]; rfl

lemma H0Mod2_map_comp {X Y Z : ChainComplex} (g : ChainHoHom Y Z) (f : ChainHoHom X Y) :
    H0HoMap (mod2HoMap (stdChainHoCat.comp g f)) =
      AbHom.comp (H0HoMap (mod2HoMap g)) (H0HoMap (mod2HoMap f)) := by
  refine Quot.inductionOn g fun g0 => Quot.inductionOn f fun f0 => ?_
  rw [stdChainHoCat_isStandard.2.1 g0 f0]
  apply abHom_ext; intro q
  refine Quot.inductionOn q fun a => ?_
  apply congrArg (Quot.mk (B0Rel (mod2CC Z))); apply Subtype.ext
  change (mod2Hom ((ChainMap.comp g0 f0).fn 0)).toFun a.1 =
    (mod2Hom (g0.fn 0)).toFun ((mod2Hom (f0.fn 0)).toFun a.1)
  obtain ⟨x, hx⟩ := Quot.exists_rep a.1
  rw [← hx]; rfl

lemma H0Mod2_map_zero (X Y : ChainComplex) :
    H0HoMap (mod2HoMap (stdChainHoCat.zeroMor X Y)) = AbHom.zero (H0Obj (mod2CC X)) (H0Obj (mod2CC Y)) := by
  apply abHom_ext; intro q
  refine Quot.inductionOn q fun a => ?_
  dsimp only [stdChainHoCat, mod2HoMap, H0HoMap, H0Map, AbHom.zero]
  apply congrArg (Quot.mk (B0Rel _)); apply Subtype.ext
  change (mod2Hom ((ChainMap.zero X Y).fn 0)).toFun a.1 = (mod2Grp (Y.grp 0)).zero
  obtain ⟨x, hx⟩ := Quot.exists_rep a.1
  rw [← hx]; rfl

lemma H0Mod2_exact_on_cofiber {A X B : ChainComplex} {f : ChainHoHom A X} {g : ChainHoHom X B}
    (hcof : stdChainHoCat.CofiberSeq f g) :
    IsExactAt (H0HoMap (mod2HoMap f)) (H0HoMap (mod2HoMap g)) := by
  obtain ⟨f0, hB, hf, hg⟩ := (stdChainHoCat_isStandard.2.2.2.1 f g).mp hcof
  cases hB
  subst hf
  change g = Quot.mk _ (mappingConeIncl f0) at hg
  subst hg
  exact H0Mod2_exact_mappingCone f0

noncomputable def H0Mod2Functor : KainenHomologyFunctor stdChainHoCat where
  obj X := H0Obj (mod2CC X)
  map f := H0HoMap (mod2HoMap f)
  map_id := H0Mod2_map_id
  map_comp := H0Mod2_map_comp
  map_zero := H0Mod2_map_zero
  exact_on_cofiber := H0Mod2_exact_on_cofiber
  preserves_coprod := by
    intro ι F S inj hcop
    exact preserves_all_coprod (fun X => H0Obj (mod2CC X)) (fun f => H0HoMap (mod2HoMap f))
      H0Mod2_map_id H0Mod2_map_comp H0Mod2_preserves_ccCoprod hcop

lemma H0Mod2_isF2 : IsF2Valued H0Mod2Functor := by
  intro X q
  refine Quot.inductionOn q fun a => ?_
  apply congrArg (Quot.mk (B0Rel (mod2CC X)))
  apply Subtype.ext
  exact mod2Grp_two_torsion (X.grp 0) a.1

/-! ### Part 3 Witness and Part 4 Counterexample -/

abbrev ZAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

lemma cast_const_int {m n : Int} (h : m = n) (x : Int) :
    (h ▸ x : (fun _ : Int => ZAbGrp) n |>.Carrier) = x := by
  cases h; rfl

abbrev mul2Hom : AbHom ZAbGrp ZAbGrp where
  toFun x := 2 * x
  map_add x y := by dsimp only [ZAbGrp]; omega

abbrev X_triv : ChainComplex where
  grp _ := ZAbGrp
  d _ := AbHom.zero ZAbGrp ZAbGrp
  d_sq _ _ := rfl

lemma H0Mod2_nontrivial :
    ∃ X : ChainComplex, ∃ x : (H0Mod2Functor.obj X).Carrier, x ≠ (H0Mod2Functor.obj X).zero := by
  let z1 : (Z0 (mod2CC X_triv)).Carrier := ⟨Quot.mk (TwoRel ZAbGrp) 1, rfl⟩
  refine ⟨X_triv, Quot.mk (B0Rel (mod2CC X_triv)) z1, ?_⟩
  intro h0
  obtain ⟨w, hw⟩ := (quot_b0Rel_iff (mod2CC X_triv) z1 (Z0 (mod2CC X_triv)).zero).mp h0
  obtain ⟨w0, hw0⟩ := Quot.exists_rep w
  rw [← hw0] at hw
  have hw' := hw.trans (mod2_cast_mk (G := X_triv.grp) (Int.sub_self 1) ((X_triv.d 1).toFun w0))
  have hw'' : Quot.mk (TwoRel ZAbGrp) ((1 : Int) + (- (0 : Int))) = Quot.mk (TwoRel ZAbGrp) (0 : Int) :=
    hw'.trans (congrArg (Quot.mk (TwoRel ZAbGrp)) (cast_const_int (Int.sub_self 1) ((X_triv.d 1).toFun w0)))
  obtain ⟨z, hz⟩ := (quot_twoRel_iff ZAbGrp _ _).mp hw''
  have hz' : (1 + (- (0 : Int))) + (- (0 : Int)) = z + z := hz
  omega

abbrev A_ce : ChainComplex where
  grp _ := ZAbGrp
  d n := if n = 0 then mul2Hom else AbHom.zero ZAbGrp ZAbGrp
  d_sq n x := by
    change (if n - 1 = 0 then mul2Hom else AbHom.zero ZAbGrp ZAbGrp).toFun
        ((if n = 0 then mul2Hom else AbHom.zero ZAbGrp ZAbGrp).toFun x) = (0 : Int)
    by_cases h1 : n = 0 <;> by_cases h2 : n - 1 = 0
    · omega
    · simp [h1, AbHom.zero, ZAbGrp]
    · simp [h1, h2, mul2Hom, AbHom.zero, ZAbGrp]
    · simp [h1, h2, AbHom.zero, ZAbGrp]

abbrev X_ce : ChainComplex where
  grp _ := ZAbGrp
  d n := if n = 1 then mul2Hom else AbHom.zero ZAbGrp ZAbGrp
  d_sq n x := by
    change (if n - 1 = 1 then mul2Hom else AbHom.zero ZAbGrp ZAbGrp).toFun
        ((if n = 1 then mul2Hom else AbHom.zero ZAbGrp ZAbGrp).toFun x) = (0 : Int)
    by_cases h1 : n = 1 <;> by_cases h2 : n - 1 = 1
    · omega
    · simp [h1, AbHom.zero, ZAbGrp]
    · simp [h1, h2, mul2Hom, AbHom.zero, ZAbGrp]
    · simp [h1, h2, AbHom.zero, ZAbGrp]

abbrev f_ce : ChainMap A_ce X_ce where
  fn n := if n = 0 then AbHom.id ZAbGrp else AbHom.zero ZAbGrp ZAbGrp
  comm n x := by
    show (if n = 1 then mul2Hom else AbHom.zero ZAbGrp ZAbGrp).toFun
        ((if n = 0 then AbHom.id ZAbGrp else AbHom.zero ZAbGrp ZAbGrp).toFun x) =
      (if n - 1 = 0 then AbHom.id ZAbGrp else AbHom.zero ZAbGrp ZAbGrp).toFun
        ((if n = 0 then mul2Hom else AbHom.zero ZAbGrp ZAbGrp).toFun x)
    by_cases h0 : n = 0
    · subst h0
      simp [AbHom.id, AbHom.zero, ZAbGrp, mul2Hom]
    · by_cases h1 : n = 1
      · subst h1
        simp [AbHom.id, AbHom.zero, ZAbGrp, mul2Hom]
      · have hm1 : n - 1 ≠ 0 := fun h => h1 (by omega)
        simp [h0, h1, hm1, AbHom.zero, ZAbGrp]

lemma hz10_p : ((mappingCone f_ce).d 0).toFun (1, 0) = ((mappingCone f_ce).grp (0 - 1)).zero := by
  have hm1 : (0 - 1 : Int) ≠ 0 := by omega
  have h01 : (0 : Int) ≠ 1 := by omega
  apply Prod.ext
  · show (X_ce.grp (0 - 1)).add ((X_ce.d 0).toFun (1 : Int)) ((f_ce.fn (0 - 1)).toFun (0 : Int)) = (0 : Int)
    simp [X_ce, h01, AbHom.zero, ZAbGrp]
  · show (A_ce.grp (0 - 1 - 1)).neg ((A_ce.d (0 - 1)).toFun (0 : Int)) = (0 : Int)
    simp [A_ce, AbHom.zero, ZAbGrp]

lemma hz01_p : ((mappingCone f_ce).d 0).toFun (0, 1) = ((mappingCone f_ce).grp (0 - 1)).zero := by
  have hm1 : (0 - 1 : Int) ≠ 0 := by omega
  have h01 : (0 : Int) ≠ 1 := by omega
  apply Prod.ext
  · show (X_ce.grp (0 - 1)).add ((X_ce.d 0).toFun (0 : Int)) ((f_ce.fn (0 - 1)).toFun (1 : Int)) = (0 : Int)
    simp [X_ce, f_ce, hm1, h01, AbHom.zero, ZAbGrp]
  · show (A_ce.grp (0 - 1 - 1)).neg ((A_ce.d (0 - 1)).toFun (1 : Int)) = (0 : Int)
    simp [A_ce, hm1, AbHom.zero, ZAbGrp]

lemma hx1_p : (X_ce.d 0).toFun (1 : Int) = (X_ce.grp (0 - 1)).zero := by
  have h01 : (0 : Int) ≠ 1 := by omega
  simp [X_ce, h01, AbHom.zero, ZAbGrp]

lemma cast_const_cone {m n : Int} (h : m = n) (p : ((mappingCone f_ce).grp m).Carrier) :
    (h ▸ p : ((mappingCone f_ce).grp n).Carrier) = p := by
  cases h; rfl

lemma part4_not_split :
    ¬ ImageSplits (H0Functor.map (Quot.mk _ (mappingConeIncl f_ce) : ChainHoHom X_ce (mappingCone f_ce))) := by
  let g : ChainHoHom X_ce (mappingCone f_ce) := Quot.mk _ (mappingConeIncl f_ce)
  have h11 : (1 - 1 : Int) = 0 := Int.sub_self 1
  rintro ⟨r, hr⟩
  have hx_2tors : ∀ q : (H0Functor.obj X_ce).Carrier,
      (H0Functor.obj X_ce).add q q = (H0Functor.obj X_ce).zero := by
    intro q
    refine Quot.inductionOn q fun x => Quot.sound ?_
    refine ⟨x.1, ?_⟩
    change (x.1 + x.1) + (- (0 : Int)) =
      (Int.sub_self 1) ▸ ((X_ce.d 1).toFun x.1)
    rw [cast_const_int (Int.sub_self 1)]
    have h1eq : (1 : Int) = 1 := rfl
    simp [X_ce, h1eq, mul2Hom]
    omega
  have him_2tors : ∀ b : (imageSubgroup (H0Functor.map g)).Carrier,
      (imageSubgroup (H0Functor.map g)).add b b = (imageSubgroup (H0Functor.map g)).zero := by
    rintro ⟨y, ⟨q, hq⟩⟩
    apply Subtype.ext
    show (H0Functor.obj (mappingCone f_ce)).add y y = (H0Functor.obj (mappingCone f_ce)).zero
    rw [← hq, ← (H0Functor.map g).map_add, hx_2tors q, map_zero]
  let z10 : (Z0 (mappingCone f_ce)).Carrier := ⟨(1, 0), hz10_p⟩
  let z01 : (Z0 (mappingCone f_ce)).Carrier := ⟨(0, 1), hz01_p⟩
  let q10 : (H0Functor.obj (mappingCone f_ce)).Carrier := Quot.mk (B0Rel (mappingCone f_ce)) z10
  let q01 : (H0Functor.obj (mappingCone f_ce)).Carrier := Quot.mk (B0Rel (mappingCone f_ce)) z01
  have hq_double : (H0Functor.obj (mappingCone f_ce)).add q01 q01 = q10 := by
    apply Quot.sound
    refine ⟨((0 : Int), (-1 : Int)), ?_⟩
    refine Eq.trans ?_ (cast_const_cone (Int.sub_self 1) (((mappingCone f_ce).d 1).toFun ((0 : Int), (-1 : Int)))).symm
    apply Prod.ext
    · change (0 + 0 : Int) + (- (1 : Int)) =
        (X_ce.grp (1 - 1)).add ((X_ce.d 1).toFun (0 : Int)) ((f_ce.fn (1 - 1)).toFun (-1 : Int))
      simp [X_ce, f_ce, mul2Hom, AbHom.id, ZAbGrp, h11]
    · change (1 + 1 : Int) + (- (0 : Int)) =
        (A_ce.grp (1 - 1 - 1)).neg ((A_ce.d (1 - 1)).toFun (-1 : Int))
      simp [A_ce, mul2Hom, ZAbGrp, h11]
  let x1_z0 : (Z0 X_ce).Carrier := ⟨(1 : Int), hx1_p⟩
  have hq10_in_im : (H0Functor.map g).toFun (Quot.mk (B0Rel X_ce) x1_z0) = q10 := by
    apply congrArg (Quot.mk (B0Rel (mappingCone f_ce)))
    apply Subtype.ext
    rfl
  have hr_q10 : (r.toFun q10).val = q10 :=
    congrArg (fun φ : AbHom (imageSubgroup (H0Functor.map g)) (imageSubgroup (H0Functor.map g)) =>
      (φ.toFun ⟨q10, ⟨Quot.mk (B0Rel X_ce) x1_z0, hq10_in_im⟩⟩).val) hr
  have hq10_zero : q10 = (H0Functor.obj (mappingCone f_ce)).zero := by
    rw [← hr_q10, ← hq_double, r.map_add, him_2tors (r.toFun q01)]
    rfl
  obtain ⟨⟨x1, a0⟩, hw⟩ := (quot_b0Rel_iff (mappingCone f_ce) z10 (Z0 (mappingCone f_ce)).zero).mp hq10_zero
  have hw0 := hw.trans (cast_const_cone (Int.sub_self 1) (((mappingCone f_ce).d 1).toFun (x1, a0)))
  have hw1 := congrArg Prod.fst hw0
  have hw2 := congrArg Prod.snd hw0
  have h1eq : (1 : Int) = 1 := rfl
  simp only [mappingCone, z10, Z0, X_ce, f_ce, A_ce, mul2Hom, AbHom.id, AbHom.zero, ZAbGrp, h11, h1eq, ite_true] at hw1 hw2
  omega

lemma part4_counterexample :
    ∃ (h : KainenHomologyFunctor stdChainHoCat)
       (A X B : ChainComplex) (f : ChainHoHom A X) (g : ChainHoHom X B),
      stdChainHoCat.CofiberSeq f g ∧
      ¬ ImageSplits (h.map g) ∧ ¬ IsWeakCokernel (h.map f) (h.map g) := by
  have hcof : stdChainHoCat.CofiberSeq
      (Quot.mk _ f_ce : ChainHoHom A_ce X_ce)
      (Quot.mk _ (mappingConeIncl f_ce) : ChainHoHom X_ce (mappingCone f_ce)) :=
    (stdChainHoCat_isStandard.2.2.2.1 _ _).mpr ⟨f_ce, rfl, rfl, rfl⟩
  refine ⟨H0Functor, A_ce, X_ce, mappingCone f_ce,
    Quot.mk _ f_ce, Quot.mk _ (mappingConeIncl f_ce), hcof, part4_not_split, ?_⟩
  intro hwc
  exact part4_not_split ((part1 stdChainHoCat H0Functor _ _ hcof).mp hwc)

end OMA.P_mo_451766

theorem OMA.solution : type_of% @OMA.S_mo_451766.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro Obj Hom C h A X B f g hcof
    exact OMA.P_mo_451766.part1 C h f g hcof
  · intro Obj Hom C h hf2 A X B f g hcof
    exact OMA.P_mo_451766.part2 C h hf2 f g hcof
  · refine ⟨OMA.P_mo_451766.stdChainHoCat, OMA.P_mo_451766.stdChainHoCat_isStandard, ?_, ?_⟩
    · refine ⟨OMA.P_mo_451766.H0Mod2Functor, OMA.P_mo_451766.H0Mod2_nontrivial, ?_⟩
      intro A X B f g hcof
      exact OMA.P_mo_451766.part2 OMA.P_mo_451766.stdChainHoCat OMA.P_mo_451766.H0Mod2Functor
        OMA.P_mo_451766.H0Mod2_isF2 f g hcof
    · exact OMA.P_mo_451766.part4_counterexample
