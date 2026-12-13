import OMAStatements.S_mo_312870

open OMA.S_mo_312870

namespace OMA.P_mo_312870

section AddCatLemmas

universe u v

lemma add_zero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (f : D.Hom X Y) :
    D.add f (D.zero X Y) = f := by
  rw [D.add_comm, D.zero_add]

lemma add_right_neg {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (f : D.Hom X Y) :
    D.add f (D.neg f) = D.zero X Y := by
  rw [D.add_comm, D.add_left_neg]

lemma add_left_cancel {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (a b c : D.Hom X Y)
    (h : D.add a b = D.add a c) : b = c := by
  have h1 := congrArg (D.add (D.neg a)) h
  rw [← D.add_assoc, ← D.add_assoc, D.add_left_neg, D.zero_add, D.zero_add] at h1
  exact h1

lemma neg_eq_of_add_eq_zero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} {a b : D.Hom X Y}
    (h : D.add a b = D.zero X Y) : b = D.neg a := by
  apply add_left_cancel D a
  rw [h, add_right_neg]

lemma neg_neg {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (f : D.Hom X Y) :
    D.neg (D.neg f) = f :=
  (neg_eq_of_add_eq_zero D (D.add_left_neg f)).symm

lemma neg_add {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj} (f g : D.Hom X Y) :
    D.neg (D.add f g) = D.add (D.neg f) (D.neg g) := by
  apply (neg_eq_of_add_eq_zero D _).symm
  rw [D.add_assoc, D.add_comm (D.neg f) (D.neg g), ← D.add_assoc g,
      add_right_neg, D.zero_add, add_right_neg]

lemma comp_zero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (g : D.Hom Y Z) :
    D.comp g (D.zero X Y) = D.zero X Z := by
  have h := D.comp_add g (D.zero X Y) (D.zero X Y)
  rw [D.zero_add] at h
  exact add_left_cancel D (D.comp g (D.zero X Y)) _ _ (by rw [add_zero, ← h])

lemma zero_comp {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj} (f : D.Hom X Y) :
    D.comp (D.zero Y Z) f = D.zero X Z := by
  have h := D.add_comp (D.zero Y Z) (D.zero Y Z) f
  rw [D.zero_add] at h
  exact add_left_cancel D (D.comp (D.zero Y Z) f) _ _ (by rw [add_zero, ← h])

lemma comp_neg {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj}
    (g : D.Hom Y Z) (f : D.Hom X Y) :
    D.comp g (D.neg f) = D.neg (D.comp g f) := by
  apply neg_eq_of_add_eq_zero D
  rw [← D.comp_add, add_right_neg, comp_zero]

lemma neg_comp {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y Z : Obj}
    (g : D.Hom Y Z) (f : D.Hom X Y) :
    D.comp (D.neg g) f = D.neg (D.comp g f) := by
  apply neg_eq_of_add_eq_zero D
  rw [← D.add_comp, add_right_neg, zero_comp]

lemma hom_eq_zero_of_id_eq_zero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj}
    (hX : D.id X = D.zero X X) (f : D.Hom X Y) : f = D.zero X Y := by
  rw [← D.comp_id f, hX, comp_zero]

lemma hom_eq_of_id_eq_zero {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : Obj}
    (hX : D.id X = D.zero X X) (f g : D.Hom X Y) : f = g := by
  rw [hom_eq_zero_of_id_eq_zero D hX f, hom_eq_zero_of_id_eq_zero D hX g]

end AddCatLemmas

section ChainHtpyEquiv

universe u v

lemma chainHtpy_refl {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : ChainCx D}
    (f : ChainMap D X Y) : ChainHtpy D f f := by
  refine ⟨fun n => D.zero (X.obj (n + 1)) (Y.obj n), fun n => ?_⟩
  rw [add_right_neg, comp_zero, zero_comp, D.zero_add]

lemma chainHtpy_symm {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : ChainCx D}
    {f g : ChainMap D X Y} (H : ChainHtpy D f g) : ChainHtpy D g f := by
  rcases H with ⟨h, hh⟩
  refine ⟨fun n => D.neg (h n), fun n => ?_⟩
  have h1 : D.add (g.map (n + 1)) (D.neg (f.map (n + 1))) =
      D.neg (D.add (f.map (n + 1)) (D.neg (g.map (n + 1)))) := by
    rw [neg_add, neg_neg, D.add_comm]
  rw [h1, hh n, neg_add, comp_neg, neg_comp]

lemma chainHtpy_trans {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : ChainCx D}
    {f g k : ChainMap D X Y} (H1 : ChainHtpy D f g) (H2 : ChainHtpy D g k) :
    ChainHtpy D f k := by
  rcases H1 with ⟨h1, hh1⟩
  rcases H2 with ⟨h2, hh2⟩
  refine ⟨fun n => D.add (h1 n) (h2 n), fun n => ?_⟩
  have hfgk : D.add (f.map (n + 1)) (D.neg (k.map (n + 1))) =
      D.add (D.add (f.map (n + 1)) (D.neg (g.map (n + 1))))
            (D.add (g.map (n + 1)) (D.neg (k.map (n + 1)))) := by
    rw [D.add_assoc, ← D.add_assoc (D.neg (g.map (n + 1))), D.add_left_neg, D.zero_add]
  rw [hfgk, hh1 n, hh2 n, D.comp_add, D.add_comp]
  rw [D.add_assoc, D.add_assoc]
  congr 1
  rw [← D.add_assoc (D.comp (h1 (n + 1)) (X.d (n + 1))),
      D.add_comm (D.comp (h1 (n + 1)) (X.d (n + 1))),
      D.add_assoc]

lemma chainHtpy_of_kHomMk_eq {Obj : Type u} (D : AddCat.{u, v} Obj) {X Y : ChainCx D}
    {f g : ChainMap D X Y} (h : kHomMk D f = kHomMk D g) : ChainHtpy D f g := by
  let P : KHom D X Y → Prop :=
    Quot.lift (fun k => ChainHtpy D f k)
      (fun a b hab => propext
        ⟨fun ha => chainHtpy_trans D ha hab,
         fun hb => chainHtpy_trans D hb (chainHtpy_symm D hab)⟩)
  have hf : P (kHomMk D f) := chainHtpy_refl D f
  rw [h] at hf
  exact hf

end ChainHtpyEquiv

section DirPosetHelpers

universe v

lemma dirPoset_forall_nat (I : DirPoset.{v}) (i0 : I.Idx) (Q : Int → I.Idx → Prop)
    (hmono : ∀ n i j, I.le i j → Q n i → Q n j)
    (hex : ∀ n : Int, ∃ i : I.Idx, I.le i0 i ∧ Q n i) :
    ∀ (k : Nat) (a : Int), ∃ i : I.Idx, I.le i0 i ∧ ∀ m : Nat, m < k → Q (a + Int.ofNat m) i := by
  intro k
  induction k with
  | zero =>
    intro a
    exact ⟨i0, I.refl i0, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ k ih =>
    intro a
    rcases ih a with ⟨i1, hi1, h1⟩
    rcases hex (a + Int.ofNat k) with ⟨i2, _, h2⟩
    rcases I.directed i1 i2 with ⟨i, h1i, h2i⟩
    refine ⟨i, I.trans hi1 h1i, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | heq
    · exact hmono _ _ _ h1i (h1 m hlt)
    · subst heq
      exact hmono _ _ _ h2i h2

lemma dirPoset_forall_interval_ge (I : DirPoset.{v}) (i0 : I.Idx) (a b : Int)
    (Q : Int → I.Idx → Prop)
    (hmono : ∀ n i j, I.le i j → Q n i → Q n j)
    (hex : ∀ n : Int, ∃ i : I.Idx, I.le i0 i ∧ Q n i) :
    ∃ i : I.Idx, I.le i0 i ∧ ∀ n : Int, a ≤ n → n ≤ b → Q n i := by
  rcases dirPoset_forall_nat I i0 Q hmono hex ((b - a).toNat + 1) a with ⟨i, hi, hQ⟩
  refine ⟨i, hi, fun n han hnb => ?_⟩
  have hlt : (n - a).toNat < (b - a).toNat + 1 := by omega
  have heq : a + ((n - a).toNat : Int) = n := by omega
  change a + Int.ofNat (n - a).toNat = n at heq
  rw [← heq]
  exact hQ (n - a).toNat hlt

lemma dirPoset_forall_fin (I : DirPoset.{v}) (i0 : I.Idx) (n : Nat) (Q : Fin n → I.Idx → Prop)
    (hmono : ∀ k i j, I.le i j → Q k i → Q k j)
    (hex : ∀ k : Fin n, ∃ i : I.Idx, I.le i0 i ∧ Q k i) :
    ∃ i : I.Idx, I.le i0 i ∧ ∀ k : Fin n, Q k i := by
  induction n with
  | zero =>
    exact ⟨i0, I.refl i0, fun k => Fin.elim0 k⟩
  | succ n ih =>
    rcases ih (fun k => Q k.castSucc) (fun k => hmono k.castSucc) (fun k => hex k.castSucc) with
      ⟨i1, hi1, h1⟩
    rcases hex (Fin.last n) with ⟨i2, _, h2⟩
    rcases I.directed i1 i2 with ⟨i, h1i, h2i⟩
    refine ⟨i, I.trans hi1 h1i, fun k => ?_⟩
    refine Fin.lastCases ?_ (fun k' => hmono k'.castSucc _ _ h1i (h1 k')) k
    exact hmono (Fin.last n) _ _ h2i h2

end DirPosetHelpers

section Part1

universe u v

lemma lift_dg_map {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v})
    (X : ChainCx D) (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (t s : Int → Int) (a b : Int)
    (hb : ∀ n : Int, ¬ (a ≤ n ∧ n ≤ b) → D.id (X.obj (t n)) = D.zero (X.obj (t n)) (X.obj (t n)))
    (f : ∀ n : Int, D.Hom (X.obj (t n)) (c.pt.obj (s n))) :
    ∃ (i : I.Idx) (g : ∀ n : Int, D.Hom (X.obj (t n)) ((F.obj i).obj (s n))),
      ∀ n : Int, D.comp ((c.ι i).map (s n)) (g n) = f n := by
  obtain ⟨i0⟩ := I.nonempty
  let Q : Int → I.Idx → Prop := fun n i =>
    ∃ g : D.Hom (X.obj (t n)) ((F.obj i).obj (s n)), D.comp ((c.ι i).map (s n)) g = f n
  have hmono : ∀ n i j, I.le i j → Q n i → Q n j := by
    intro n i j hij ⟨g, hg⟩
    refine ⟨D.comp ((F.map hij).map (s n)) g, ?_⟩
    rw [← D.comp_assoc, c.comm hij (s n), hg]
  have hex : ∀ n : Int, ∃ i : I.Idx, I.le i0 i ∧ Q n i := by
    intro n
    rcases (hcomp (t n) (s n)).1 (f n) with ⟨i1, g, hg⟩
    rcases I.directed i0 i1 with ⟨i, h0i, h1i⟩
    exact ⟨i, h0i, hmono n i1 i h1i ⟨g, hg⟩⟩
  rcases dirPoset_forall_interval_ge I i0 a b Q hmono hex with ⟨i, _, hQ⟩
  classical
  refine ⟨i, fun n =>
    if h : a ≤ n ∧ n ≤ b then Classical.choose (hQ n h.1 h.2)
    else D.zero (X.obj (t n)) ((F.obj i).obj (s n)), fun n => ?_⟩
  by_cases h : a ≤ n ∧ n ≤ b
  · dsimp only
    rw [dif_pos h]
    exact Classical.choose_spec (hQ n h.1 h.2)
  · dsimp only
    rw [dif_neg h]
    exact hom_eq_of_id_eq_zero D (hb n h) _ _

lemma eq_at_stage {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v})
    (X : ChainCx D) (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (t s : Int → Int) (a b : Int)
    (hb : ∀ n : Int, ¬ (a ≤ n ∧ n ≤ b) → D.id (X.obj (t n)) = D.zero (X.obj (t n)) (X.obj (t n)))
    (i : I.Idx) (g1 g2 : ∀ n : Int, D.Hom (X.obj (t n)) ((F.obj i).obj (s n)))
    (heq : ∀ n : Int, D.comp ((c.ι i).map (s n)) (g1 n) = D.comp ((c.ι i).map (s n)) (g2 n)) :
    ∃ (l : I.Idx) (hil : I.le i l),
      ∀ n : Int, D.comp ((F.map hil).map (s n)) (g1 n) = D.comp ((F.map hil).map (s n)) (g2 n) := by
  let Q : Int → I.Idx → Prop := fun n j =>
    ∃ hij : I.le i j,
      D.comp ((F.map hij).map (s n)) (g1 n) = D.comp ((F.map hij).map (s n)) (g2 n)
  have hmono : ∀ n j l, I.le j l → Q n j → Q n l := by
    intro n j l hjl ⟨hij, hgn⟩
    refine ⟨I.trans hij hjl, ?_⟩
    rw [F.map_trans hij hjl (s n), D.comp_assoc, D.comp_assoc, hgn]
  have hex : ∀ n : Int, ∃ j : I.Idx, I.le i j ∧ Q n j := by
    intro n
    rcases (hcomp (t n) (s n)).2 i (g1 n) (g2 n) (heq n) with ⟨j, hij, hgn⟩
    exact ⟨j, hij, hij, hgn⟩
  rcases dirPoset_forall_interval_ge I i a b Q hmono hex with ⟨l, hil, hQ⟩
  refine ⟨l, hil, fun n => ?_⟩
  by_cases h : a ≤ n ∧ n ≤ b
  · rcases hQ n h.1 h.2 with ⟨_, hgn⟩
    exact hgn
  · exact hom_eq_of_id_eq_zero D (hb n h) _ _

lemma part1_dg_surj {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v})
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (k : Int) (f : DgHom D X c.pt k) :
    ∃ α : ColimDgHom D X F k, colimDgComp D X c k α = f := by
  have hb' : ∀ n : Int, ¬ (a ≤ n ∧ n ≤ b) → D.id (X.obj n) = D.zero (X.obj n) (X.obj n) := by
    intro n hn
    apply hb n
    omega
  rcases lift_dg_map D I X F c hcomp (fun n => n) (fun n => n + k) a b hb' f with ⟨i, g, hg⟩
  refine ⟨Quot.mk _ ⟨i, g⟩, funext fun n => hg n⟩

lemma part1_dg_inj {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v})
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (k : Int) (α β : ColimDgHom D X F k)
    (hpq : colimDgComp D X c k α = colimDgComp D X c k β) : α = β := by
  rcases Quot.exists_rep α with ⟨p, rfl⟩
  rcases Quot.exists_rep β with ⟨q, rfl⟩
  rcases p with ⟨i1, f1⟩
  rcases q with ⟨i2, f2⟩
  rcases I.directed i1 i2 with ⟨i, h1i, h2i⟩
  let g1 : DgHom D X (F.obj i) k := fun n => D.comp ((F.map h1i).map (n + k)) (f1 n)
  let g2 : DgHom D X (F.obj i) k := fun n => D.comp ((F.map h2i).map (n + k)) (f2 n)
  have heq : ∀ n : Int, D.comp ((c.ι i).map (n + k)) (g1 n) =
      D.comp ((c.ι i).map (n + k)) (g2 n) := by
    intro n
    dsimp only [g1, g2]
    rw [← D.comp_assoc, ← D.comp_assoc, c.comm h1i (n + k), c.comm h2i (n + k)]
    exact congrFun hpq n
  have hb' : ∀ n : Int, ¬ (a ≤ n ∧ n ≤ b) → D.id (X.obj n) = D.zero (X.obj n) (X.obj n) := by
    intro n hn
    apply hb n
    omega
  rcases eq_at_stage D I X F c hcomp (fun n => n) (fun n => n + k) a b hb' i g1 g2 heq with
    ⟨l, hil, hgl⟩
  apply Quot.sound
  refine ⟨l, I.trans h1i hil, I.trans h2i hil, fun n => ?_⟩
  rw [F.map_trans h1i hil (n + k), F.map_trans h2i hil (n + k), D.comp_assoc, D.comp_assoc]
  exact hgl n

lemma part1_ch_surj {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v})
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (f : ChainMap D X c.pt) :
    ∃ α : ColimChHom D X F, colimChComp D X c α = f := by
  have hb' : ∀ n : Int, ¬ (a ≤ n ∧ n ≤ b) → D.id (X.obj n) = D.zero (X.obj n) (X.obj n) := by
    intro n hn
    apply hb n
    omega
  rcases lift_dg_map D I X F c hcomp (fun n => n) (fun n => n) a b hb' f.map with ⟨i, g, hg⟩
  have hcomm_c : ∀ n : Int,
      D.comp ((c.ι i).map (n + 1)) (D.comp ((F.obj i).d n) (g n)) =
      D.comp ((c.ι i).map (n + 1)) (D.comp (g (n + 1)) (X.d n)) := by
    intro n
    rw [← D.comp_assoc, ← (c.ι i).comm n, D.comp_assoc, hg n,
        ← D.comp_assoc, hg (n + 1), f.comm n]
  rcases eq_at_stage D I X F c hcomp (fun n => n) (fun n => n + 1) a b hb' i
      (fun n => D.comp ((F.obj i).d n) (g n)) (fun n => D.comp (g (n + 1)) (X.d n)) hcomm_c with
    ⟨l, hil, hl⟩
  let gl : ChainMap D X (F.obj l) :=
    { map := fun n => D.comp ((F.map hil).map n) (g n)
      comm := fun n => by
        rw [← D.comp_assoc, (F.map hil).comm n, D.comp_assoc, hl n, ← D.comp_assoc] }
  refine ⟨Quot.mk _ ⟨l, gl⟩, ?_⟩
  cases f with | mk fmap fcomm =>
  dsimp only [colimChComp, chainMapComp]
  congr 1
  funext n
  dsimp only [gl]
  rw [← D.comp_assoc, c.comm hil n, hg n]

lemma part1_ch_inj {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v})
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (α β : ColimChHom D X F)
    (hpq : colimChComp D X c α = colimChComp D X c β) : α = β := by
  rcases Quot.exists_rep α with ⟨p, rfl⟩
  rcases Quot.exists_rep β with ⟨q, rfl⟩
  rcases p with ⟨i1, f1⟩
  rcases q with ⟨i2, f2⟩
  rcases I.directed i1 i2 with ⟨i, h1i, h2i⟩
  let g1 : ∀ n : Int, D.Hom (X.obj n) ((F.obj i).obj n) :=
    fun n => D.comp ((F.map h1i).map n) (f1.map n)
  let g2 : ∀ n : Int, D.Hom (X.obj n) ((F.obj i).obj n) :=
    fun n => D.comp ((F.map h2i).map n) (f2.map n)
  have heq : ∀ n : Int, D.comp ((c.ι i).map n) (g1 n) = D.comp ((c.ι i).map n) (g2 n) := by
    intro n
    dsimp only [g1, g2]
    rw [← D.comp_assoc, ← D.comp_assoc, c.comm h1i n, c.comm h2i n]
    have hmap := congrArg ChainMap.map hpq
    exact congrFun hmap n
  have hb' : ∀ n : Int, ¬ (a ≤ n ∧ n ≤ b) → D.id (X.obj n) = D.zero (X.obj n) (X.obj n) := by
    intro n hn
    apply hb n
    omega
  rcases eq_at_stage D I X F c hcomp (fun n => n) (fun n => n) a b hb' i g1 g2 heq with
    ⟨l, hil, hgl⟩
  apply Quot.sound
  refine ⟨l, I.trans h1i hil, I.trans h2i hil, fun n => ?_⟩
  rw [F.map_trans h1i hil n, F.map_trans h2i hil n, D.comp_assoc, D.comp_assoc]
  exact hgl n

lemma part1_k_surj {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v})
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (φ : KHom D X c.pt) :
    ∃ α : ColimKHom D X F, colimKComp D X c α = φ := by
  rcases Quot.exists_rep φ with ⟨f, rfl⟩
  rcases part1_ch_surj D I X a b hb F c hcomp f with ⟨β, hβ⟩
  rcases Quot.exists_rep β with ⟨p, rfl⟩
  refine ⟨Quot.mk _ p, ?_⟩
  change kHomMk D (chainMapComp D (c.ι p.1) p.2) = kHomMk D f
  rw [show chainMapComp D (c.ι p.1) p.2 = colimChComp D X c (Quot.mk _ p) from rfl, hβ]

lemma part1_k_inj {Obj : Type u} (D : AddCat.{u, v} Obj) (I : DirPoset.{v})
    (X : ChainCx D) (a b : Int) (hb : IsBounded D X a b)
    (F : ChainDirSys D I) (c : ChainCocone D F)
    (hcomp : ∀ n m : Int, IsCompactAt D (X.obj n) (c.deg m))
    (α β : ColimKHom D X F)
    (hpq : colimKComp D X c α = colimKComp D X c β) : α = β := by
  rcases Quot.exists_rep α with ⟨p, rfl⟩
  rcases Quot.exists_rep β with ⟨q, rfl⟩
  rcases p with ⟨i1, f1⟩
  rcases q with ⟨i2, f2⟩
  rcases I.directed i1 i2 with ⟨i, h1i, h2i⟩
  let g1 : ChainMap D X (F.obj i) := chainMapComp D (F.map h1i) f1
  let g2 : ChainMap D X (F.obj i) := chainMapComp D (F.map h2i) f2
  have hc1 : chainMapComp D (c.ι i) g1 = chainMapComp D (c.ι i1) f1 := by
    dsimp only [g1, chainMapComp]
    congr 1
    funext n
    rw [← D.comp_assoc, c.comm h1i n]
  have hc2 : chainMapComp D (c.ι i) g2 = chainMapComp D (c.ι i2) f2 := by
    dsimp only [g2, chainMapComp]
    congr 1
    funext n
    rw [← D.comp_assoc, c.comm h2i n]
  have hhtpy_c : ChainHtpy D (chainMapComp D (c.ι i) g1) (chainMapComp D (c.ι i) g2) := by
    apply chainHtpy_of_kHomMk_eq D
    rw [hc1, hc2]
    exact hpq
  rcases hhtpy_c with ⟨ht, hht⟩
  have hb1 : ∀ n : Int, ¬ (a - 1 ≤ n ∧ n ≤ b - 1) →
      D.id (X.obj (n + 1)) = D.zero (X.obj (n + 1)) (X.obj (n + 1)) := by
    intro n hn
    apply hb (n + 1)
    omega
  rcases lift_dg_map D I X F c hcomp (fun n => n + 1) (fun n => n) (a - 1) (b - 1) hb1 ht with
    ⟨j0, h0, hh0⟩
  rcases I.directed i j0 with ⟨j, hij, hj0j⟩
  let h' : ∀ n : Int, D.Hom (X.obj (n + 1)) ((F.obj j).obj n) :=
    fun n => D.comp ((F.map hj0j).map n) (h0 n)
  have hh' : ∀ n : Int, D.comp ((c.ι j).map n) (h' n) = ht n := by
    intro n
    dsimp only [h']
    rw [← D.comp_assoc, c.comm hj0j n, hh0 n]
  let g1j : ChainMap D X (F.obj j) := chainMapComp D (F.map hij) g1
  let g2j : ChainMap D X (F.obj j) := chainMapComp D (F.map hij) g2
  have heq_htpy : ∀ n : Int,
      D.comp ((c.ι j).map (n + 1)) (D.add (g1j.map (n + 1)) (D.neg (g2j.map (n + 1)))) =
      D.comp ((c.ι j).map (n + 1))
        (D.add (D.comp ((F.obj j).d n) (h' n)) (D.comp (h' (n + 1)) (X.d (n + 1)))) := by
    intro n
    rw [D.comp_add, comp_neg, D.comp_add, ← D.comp_assoc, ← (c.ι j).comm n,
        D.comp_assoc, hh' n, ← D.comp_assoc _ (h' (n + 1)), hh' (n + 1)]
    dsimp only [g1j, g2j, chainMapComp]
    rw [← D.comp_assoc, ← D.comp_assoc, c.comm hij (n + 1)]
    exact hht n
  rcases eq_at_stage D I X F c hcomp (fun n => n + 1) (fun n => n + 1) (a - 1) (b - 1) hb1 j
      (fun n => D.add (g1j.map (n + 1)) (D.neg (g2j.map (n + 1))))
      (fun n => D.add (D.comp ((F.obj j).d n) (h' n)) (D.comp (h' (n + 1)) (X.d (n + 1))))
      heq_htpy with ⟨l, hjl, hhl⟩
  apply Quot.sound
  refine ⟨l, I.trans h1i (I.trans hij hjl), I.trans h2i (I.trans hij hjl), ?_⟩
  refine ⟨fun n => D.comp ((F.map hjl).map n) (h' n), fun n => ?_⟩
  have hspec := hhl n
  rw [D.comp_add, comp_neg, D.comp_add, ← D.comp_assoc, ← (F.map hjl).comm n,
      D.comp_assoc, ← D.comp_assoc _ (h' (n + 1))] at hspec
  dsimp only [chainMapComp] at hspec ⊢
  dsimp only [g1j, g2j, g1, g2, chainMapComp] at hspec
  rw [F.map_trans h1i (I.trans hij hjl) (n + 1),
      F.map_trans h2i (I.trans hij hjl) (n + 1),
      F.map_trans hij hjl (n + 1),
      D.comp_assoc, D.comp_assoc, D.comp_assoc, D.comp_assoc]
  exact hspec

end Part1

section F2Helpers

universe v

lemma f2Lin_ext {V W : F2Vec.{v}} {f g : F2Lin V W} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f
  cases g
  congr 1
  funext x
  exact h x

lemma f2Lin_map_zero {V W : F2Vec.{v}} (f : F2Lin V W) : f.toFun V.zero = W.zero := by
  have h := f.map_add V.zero V.zero
  rw [V.zero_add] at h
  rw [h, W.add_self]

def basisVec (n : Nat) (k : Fin n) : (finVec2 n).Carrier :=
  ULift.up (fun m => decide (m = k))

def sumVec (W : F2Vec.{v}) : ∀ m : Nat, (Fin m → Bool) → (Fin m → W.Carrier) → W.Carrier
  | 0, _, _ => W.zero
  | m + 1, b, w =>
    W.add (if b 0 then w 0 else W.zero) (sumVec W m (fun k => b k.succ) (fun k => w k.succ))

lemma sumVec_false (W : F2Vec.{v}) :
    ∀ m : Nat, ∀ w : Fin m → W.Carrier, sumVec W m (fun _ => false) w = W.zero := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro w
    dsimp only [sumVec]
    rw [if_neg Bool.false_ne_true, W.zero_add]
    exact ih (fun k => w k.succ)

lemma sumVec_xor (W : F2Vec.{v}) :
    ∀ m (b1 b2 : Fin m → Bool) (w : Fin m → W.Carrier),
      sumVec W m (fun k => xor (b1 k) (b2 k)) w = W.add (sumVec W m b1 w) (sumVec W m b2 w) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _
    exact (W.zero_add W.zero).symm
  | succ m ih =>
    intro b1 b2 w
    dsimp only [sumVec]
    rw [ih (fun k => b1 k.succ) (fun k => b2 k.succ) (fun k => w k.succ)]
    have hhead : (if xor (b1 0) (b2 0) then w 0 else W.zero) =
        W.add (if b1 0 then w 0 else W.zero) (if b2 0 then w 0 else W.zero) := by
      cases h1 : b1 0 <;> cases h2 : b2 0
      · simp [W.zero_add]
      · simp [W.zero_add]
      · simp [W.add_comm, W.zero_add]
      · simp [W.add_self]
    rw [hhead, W.add_assoc, W.add_assoc]
    congr 1
    rw [← W.add_assoc (if b2 0 then w 0 else W.zero),
        W.add_comm (if b2 0 then w 0 else W.zero),
        W.add_assoc]

lemma sumVec_basis (W : F2Vec.{v}) :
    ∀ m (k : Fin m) (w : Fin m → W.Carrier),
      sumVec W m (fun i => decide (i = k)) w = w k := by
  intro m
  induction m with
  | zero => intro k; exact Fin.elim0 k
  | succ m ih =>
    intro k w
    refine Fin.cases ?_ ?_ k
    · dsimp only [sumVec]
      rw [if_pos (decide_eq_true rfl)]
      have htail : (fun i : Fin m => decide (i.succ = (0 : Fin (m + 1)))) = fun _ => false := by
        funext i
        exact decide_eq_false (Fin.succ_ne_zero i)
      rw [htail, sumVec_false, W.add_comm, W.zero_add]
    · intro k'
      dsimp only [sumVec]
      have h0 : decide ((0 : Fin (m + 1)) = k'.succ) ≠ true := by
        rw [decide_eq_false (Fin.succ_ne_zero k').symm]
        exact Bool.false_ne_true
      rw [if_neg h0, W.zero_add]
      have htail : (fun i : Fin m => decide (i.succ = k'.succ)) = fun i => decide (i = k') := by
        funext i
        exact decide_eq_decide.mpr Fin.succ_inj
      rw [htail]
      exact ih k' (fun i => w i.succ)

def mkFinLin (n : Nat) (W : F2Vec.{v}) (w : Fin n → W.Carrier) : F2Lin (finVec2 n) W where
  toFun := fun x => sumVec W n x.down w
  map_add := fun a b => sumVec_xor W n a.down b.down w

lemma mkFinLin_basis (n : Nat) (W : F2Vec.{v}) (w : Fin n → W.Carrier) (k : Fin n) :
    (mkFinLin n W w).toFun (basisVec n k) = w k :=
  sumVec_basis W n k w

def shiftFinLin (m : Nat) : F2Lin (finVec2 m) (finVec2 (m + 1)) where
  toFun := fun x => ULift.up (Fin.cases false x.down)
  map_add := fun a b => congrArg ULift.up (funext fun k => by
    refine Fin.cases ?_ (fun _ => rfl) k
    rfl)

lemma shiftFinLin_basis (m : Nat) (k : Fin m) :
    (shiftFinLin m).toFun (basisVec m k) = basisVec (m + 1) k.succ := by
  apply congrArg ULift.up
  funext i
  refine Fin.cases ?_ ?_ i
  · exact (decide_eq_false (Fin.succ_ne_zero k).symm).symm
  · intro i'
    exact decide_eq_decide.mpr Fin.succ_inj.symm

lemma f2Lin_apply_finVec2 (W : F2Vec.{v}) :
    ∀ m (b : Fin m → Bool) (f : F2Lin (finVec2 m) W),
      f.toFun (ULift.up b) = sumVec W m b (fun k => f.toFun (basisVec m k)) := by
  intro m
  induction m with
  | zero =>
    intro b f
    have hb : ULift.up b = (finVec2 0).zero := congrArg ULift.up (funext fun k => Fin.elim0 k)
    rw [hb]
    exact f2Lin_map_zero f
  | succ m ih =>
    intro b f
    let bHead : (finVec2 (m + 1)).Carrier :=
      ULift.up (Fin.cases (b 0) (fun _ => false))
    let bTail : (finVec2 m).Carrier := ULift.up (fun k => b k.succ)
    have hsplit : ULift.up b =
        (finVec2 (m + 1)).add bHead ((shiftFinLin m).toFun bTail) := by
      apply congrArg ULift.up
      funext k
      refine Fin.cases ?_ ?_ k
      · dsimp only [bHead, shiftFinLin, bTail]
        rw [Fin.cases_zero, Fin.cases_zero]
        cases b 0 <;> rfl
      · intro k'
        dsimp only [bHead, shiftFinLin, bTail]
        rw [Fin.cases_succ, Fin.cases_succ]
        cases b k'.succ <;> rfl
    rw [hsplit, f.map_add]
    dsimp only [sumVec]
    congr 1
    · cases h0 : b 0
      · have hz : bHead = (finVec2 (m + 1)).zero := by
          apply congrArg ULift.up
          funext k
          refine Fin.cases ?_ ?_ k
          · rw [Fin.cases_zero]; exact h0
          · intro k'; rw [Fin.cases_succ]
        rw [hz]
        exact f2Lin_map_zero f
      · have hbas : bHead = basisVec (m + 1) 0 := by
          apply congrArg ULift.up
          funext k
          refine Fin.cases ?_ ?_ k
          · rw [Fin.cases_zero]; exact h0
          · intro k'
            rw [Fin.cases_succ]
            exact (decide_eq_false (Fin.succ_ne_zero k')).symm
        rw [hbas, if_pos rfl]
    · let g : F2Lin (finVec2 m) W := Vect2Cat.comp f (shiftFinLin m)
      change g.toFun bTail = _
      rw [ih (fun k => b k.succ) g]
      congr 1
      funext k
      dsimp only [g, Vect2Cat]
      rw [shiftFinLin_basis]

lemma f2Lin_eq_of_basis (n : Nat) (W : F2Vec.{v}) (f1 f2 : F2Lin (finVec2 n) W)
    (h : ∀ k : Fin n, f1.toFun (basisVec n k) = f2.toFun (basisVec n k)) : f1 = f2 := by
  apply f2Lin_ext
  intro x
  cases x with | up xdown =>
  rw [f2Lin_apply_finVec2 W n xdown f1, f2Lin_apply_finVec2 W n xdown f2]
  congr 1
  funext k
  exact h k

lemma part2_compact (V : F2Vec.{v}) (hV : IsFinDim2 V) (I : DirPoset.{v})
    (F : DirSys Vect2Cat.{v} I) (c : Cocone Vect2Cat.{v} F) (hc : IsF2Colim c) :
    IsCompactAt Vect2Cat.{v} V c := by
  rcases hV with ⟨n, e, e', hee', he'e⟩
  obtain ⟨i0⟩ := I.nonempty
  constructor
  · intro f
    let Q : Fin n → I.Idx → Prop := fun k i =>
      ∃ x : (F.obj i).Carrier, (c.ι i).toFun x = f.toFun (e'.toFun (basisVec n k))
    have hmono : ∀ k i j, I.le i j → Q k i → Q k j := by
      intro k i j hij ⟨x, hx⟩
      refine ⟨(F.map hij).toFun x, ?_⟩
      change (Vect2Cat.comp (c.ι j) (F.map hij)).toFun x = _
      rw [c.comm hij, hx]
    have hex : ∀ k : Fin n, ∃ i : I.Idx, I.le i0 i ∧ Q k i := by
      intro k
      rcases hc.1 (f.toFun (e'.toFun (basisVec n k))) with ⟨i1, x, hx⟩
      rcases I.directed i0 i1 with ⟨i, h0i, h1i⟩
      exact ⟨i, h0i, hmono k i1 i h1i ⟨x, hx⟩⟩
    rcases dirPoset_forall_fin I i0 n Q hmono hex with ⟨i, _, hQ⟩
    classical
    let g : F2Lin (finVec2 n) (F.obj i) :=
      mkFinLin n (F.obj i) (fun k => Classical.choose (hQ k))
    refine ⟨i, Vect2Cat.comp g e, ?_⟩
    apply f2Lin_ext
    intro v
    have hcomp : Vect2Cat.comp (Vect2Cat.comp (c.ι i) (Vect2Cat.comp g e)) e' =
        Vect2Cat.comp f e' := by
      apply f2Lin_eq_of_basis n c.pt
      intro k
      change (c.ι i).toFun (g.toFun (e.toFun (e'.toFun (basisVec n k)))) =
        f.toFun (e'.toFun (basisVec n k))
      rw [he'e]
      dsimp only [g]
      rw [mkFinLin_basis]
      exact Classical.choose_spec (hQ k)
    have hval := congrArg (fun (m : F2Lin (finVec2 n) c.pt) => m.toFun (e.toFun v)) hcomp
    dsimp only [Vect2Cat] at hval ⊢
    rw [hee' v] at hval
    exact hval
  · intro i f1 f2 hf
    let Q : Fin n → I.Idx → Prop := fun k j =>
      ∃ hij : I.le i j,
        (F.map hij).toFun (f1.toFun (e'.toFun (basisVec n k))) =
        (F.map hij).toFun (f2.toFun (e'.toFun (basisVec n k)))
    have hmono : ∀ k j l, I.le j l → Q k j → Q k l := by
      intro k j l hjl ⟨hij, hfx⟩
      refine ⟨I.trans hij hjl, ?_⟩
      change (F.map (I.trans hij hjl)).toFun _ = (F.map (I.trans hij hjl)).toFun _
      rw [F.map_trans hij hjl]
      exact congrArg (F.map hjl).toFun hfx
    have hex : ∀ k : Fin n, ∃ j : I.Idx, I.le i j ∧ Q k j := by
      intro k
      have hck : (c.ι i).toFun (f1.toFun (e'.toFun (basisVec n k))) =
          (c.ι i).toFun (f2.toFun (e'.toFun (basisVec n k))) :=
        congrArg (fun (m : F2Lin V c.pt) => m.toFun (e'.toFun (basisVec n k))) hf
      rcases hc.2 i _ _ hck with ⟨j, hij, hfx⟩
      exact ⟨j, hij, hij, hfx⟩
    rcases dirPoset_forall_fin I i n Q hmono hex with ⟨j, hij, hQ⟩
    refine ⟨j, hij, ?_⟩
    have hcomp : Vect2Cat.comp (Vect2Cat.comp (F.map hij) f1) e' =
        Vect2Cat.comp (Vect2Cat.comp (F.map hij) f2) e' := by
      apply f2Lin_eq_of_basis n (F.obj j)
      intro k
      rcases hQ k with ⟨_, hfx⟩
      exact hfx
    cases f1 with | mk f1fun f1add =>
    cases f2 with | mk f2fun f2add =>
    dsimp only [Vect2Cat]
    congr 1
    funext v
    have hval := congrArg (fun (m : F2Lin (finVec2 n) (F.obj j)) => m.toFun (e.toFun v)) hcomp
    dsimp only [Vect2Cat] at hval ⊢
    rw [hee' v] at hval
    exact hval

end F2Helpers

section Counterexample

universe v

def inclLin (d1 d2 : Nat) : F2Lin (finVec2 d1) (finVec2 d2) where
  toFun := fun x => ULift.up (fun i => if h : i.val < d1 then x.down ⟨i.val, h⟩ else false)
  map_add := fun a b => congrArg ULift.up (funext fun i => by
    by_cases h : i.val < d1
    · dsimp only [finVec2]
      rw [dif_pos h, dif_pos h, dif_pos h]
    · dsimp only [finVec2]
      rw [dif_neg h, dif_neg h, dif_neg h]
      rfl)

lemma inclLin_refl (d : Nat) : inclLin d d = Vect2Cat.id (finVec2 d) := by
  dsimp only [inclLin, Vect2Cat]
  congr 1
  funext x
  apply congrArg ULift.up
  funext i
  rw [dif_pos i.isLt]

lemma inclLin_trans {d1 d2 d3 : Nat} (h12 : d1 ≤ d2) (h23 : d2 ≤ d3) :
    Vect2Cat.comp (inclLin d2 d3) (inclLin d1 d2) = inclLin d1 d3 := by
  dsimp only [inclLin, Vect2Cat]
  congr 1
  funext x
  apply congrArg ULift.up
  funext i
  by_cases h2 : i.val < d2
  · rw [dif_pos h2]
  · rw [dif_neg h2]
    have h1 : ¬ i.val < d1 := by omega
    rw [dif_neg h1]

def truncDim (N : Nat) (n : Int) : Nat :=
  if n.natAbs ≤ N then 1 else 0

lemma truncDim_mono {M N : Nat} (h : M ≤ N) (n : Int) : truncDim M n ≤ truncDim N n := by
  dsimp only [truncDim]
  by_cases hM : n.natAbs ≤ M
  · have hN : n.natAbs ≤ N := Nat.le_trans hM h
    rw [if_pos hM, if_pos hN]
    exact Nat.le_refl _
  · rw [if_neg hM]
    exact Nat.zero_le _

lemma truncDim_le_one (N : Nat) (n : Int) : truncDim N n ≤ 1 := by
  dsimp only [truncDim]
  split <;> omega

def truncCx (N : Nat) : ChainCx Vect2Cat.{v} where
  obj := fun n => finVec2 (truncDim N n)
  d := fun n => Vect2Cat.zero _ _
  d_sq := fun _ => rfl

def truncSys : ChainDirSys Vect2Cat.{v} natDirPoset.{v} where
  obj := fun N => truncCx N.down
  map := fun {M N} _ =>
    { map := fun n => inclLin (truncDim M.down n) (truncDim N.down n)
      comm := fun n => by
        cases h : inclLin (truncDim M.down (n + 1)) (truncDim N.down (n + 1)) with
        | mk fn fadd =>
        dsimp only [truncCx, Vect2Cat]
        congr 1
        funext x
        have hz : fn (finVec2 (truncDim M.down (n + 1))).zero =
            (finVec2 (truncDim N.down (n + 1))).zero :=
          f2Lin_map_zero ⟨fn, fadd⟩
        exact hz.symm }
  map_refl := fun N n => inclLin_refl (truncDim N.down n)
  map_trans := fun hij hjk n => (inclLin_trans (truncDim_mono hij n) (truncDim_mono hjk n)).symm

def const1Cx : ChainCx Vect2Cat.{v} where
  obj := fun _ => finVec2 1
  d := fun _ => Vect2Cat.zero _ _
  d_sq := fun _ => rfl

def truncCocone : ChainCocone Vect2Cat.{v} truncSys where
  pt := const1Cx
  ι := fun N =>
    { map := fun n => inclLin (truncDim N.down n) 1
      comm := fun n => by
        dsimp only [const1Cx, truncSys, truncCx, Vect2Cat]
        congr 1
        funext x
        have hz : (inclLin (truncDim N.down (n + 1)) 1).toFun
            (finVec2 (truncDim N.down (n + 1))).zero = (finVec2 1).zero :=
          f2Lin_map_zero _
        exact hz.symm }
  comm := fun hij n => inclLin_trans (truncDim_mono hij n) (truncDim_le_one _ n)

lemma finVec2_isFinDim2 (n : Nat) : IsFinDim2 (finVec2.{v} n) :=
  ⟨n, Vect2Cat.id (finVec2 n), Vect2Cat.id (finVec2 n), fun _ => rfl, fun _ => rfl⟩

lemma finVec2_one_id_ne_zero :
    Vect2Cat.id (finVec2.{v} 1) ≠ Vect2Cat.zero (finVec2.{v} 1) (finVec2.{v} 1) := by
  intro heq
  have hval := congrArg (fun (f : F2Lin (finVec2.{v} 1) (finVec2.{v} 1)) =>
    (f.toFun (ULift.up (fun _ => true))).down 0) heq
  exact Bool.noConfusion hval

lemma part2_counterexample :
    ∃ (F : ChainDirSys Vect2Cat.{v} natDirPoset.{v})
      (c : ChainCocone Vect2Cat.{v} F),
      (∀ n : Int, IsFinDim2 (c.pt.obj n)) ∧
      (∀ N : natDirPoset.{v}.Idx,
        IsBounded Vect2Cat.{v} (F.obj N) (-(Int.ofNat N.down)) (Int.ofNat N.down) ∧
        (∀ n : Int, IsFinDim2 ((F.obj N).obj n))) ∧
      (∀ n : Int, IsF2Colim (c.deg n)) ∧
      (¬ ∃ α : ColimKHom Vect2Cat.{v} c.pt F,
          colimKComp Vect2Cat.{v} c.pt c α = kHomMk Vect2Cat.{v} (chainMapId Vect2Cat.{v} c.pt)) ∧
      (∀ a b : Int, ¬ IsBounded Vect2Cat.{v} c.pt a b) := by
  refine ⟨truncSys, truncCocone, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    exact finVec2_isFinDim2 1
  · intro N
    constructor
    · intro n hn
      have hn' : n < -(N.down : Int) ∨ (N.down : Int) < n := hn
      have hnot : ¬ n.natAbs ≤ N.down := by omega
      have hdim : truncDim N.down n = 0 := if_neg hnot
      change Vect2Cat.id (finVec2 (truncDim N.down n)) =
        Vect2Cat.zero (finVec2 (truncDim N.down n)) (finVec2 (truncDim N.down n))
      rw [hdim]
      dsimp only [Vect2Cat]
      congr 1
      funext x
      apply congrArg ULift.up
      funext k
      exact Fin.elim0 k
    · intro n
      exact finVec2_isFinDim2 (truncDim N.down n)
  · intro n
    constructor
    · intro y
      refine ⟨ULift.up n.natAbs, ?_⟩
      have hdim : truncDim n.natAbs n = 1 := if_pos (Nat.le_refl _)
      let y' : (finVec2 (truncDim n.natAbs n)).Carrier :=
        ULift.up (fun i => y.down ⟨i.val, by omega⟩)
      refine ⟨y', ?_⟩
      change (inclLin (truncDim n.natAbs n) 1).toFun y' = y
      apply congrArg ULift.up
      funext i
      have hi : i.val < truncDim n.natAbs n := by omega
      dsimp only [inclLin, y']
      rw [dif_pos hi]
    · intro i x1 x2 hx
      refine ⟨i, natDirPoset.refl i, ?_⟩
      have hx12 : x1 = x2 := by
        by_cases hle : n.natAbs ≤ i.down
        · have hdim : truncDim i.down n = 1 := if_pos hle
          have hx' : (inclLin (truncDim i.down n) 1).toFun x1 =
              (inclLin (truncDim i.down n) 1).toFun x2 := hx
          apply congrArg ULift.up
          funext k
          have hk : k.val < truncDim i.down n := by omega
          have hval := congrArg (fun (z : (finVec2 1).Carrier) => z.down ⟨k.val, by omega⟩) hx'
          dsimp only [inclLin] at hval
          rw [dif_pos hk, dif_pos hk] at hval
          exact hval
        · have hdim : truncDim i.down n = 0 := if_neg hle
          apply congrArg ULift.up
          funext k
          have hk := k.isLt
          omega
      rw [hx12]
  · rintro ⟨α, hα⟩
    rcases Quot.exists_rep α with ⟨⟨N, f⟩, rfl⟩
    have hhtpy : ChainHtpy Vect2Cat.{v}
        (chainMapComp Vect2Cat.{v} (truncCocone.ι N) f)
        (chainMapId Vect2Cat.{v} truncCocone.pt) :=
      chainHtpy_of_kHomMk_eq Vect2Cat.{v} hα
    rcases hhtpy with ⟨h, hh⟩
    let m : Int := (N.down : Int)
    have hspec := hh m
    have hnot : ¬ (m + 1).natAbs ≤ N.down := by
      dsimp only [m]
      omega
    have hdim : truncDim N.down (m + 1) = 0 := if_neg hnot
    have hf0 : f.map (m + 1) = Vect2Cat.zero (finVec2 1) (finVec2 (truncDim N.down (m + 1))) := by
      apply f2Lin_ext
      intro x
      apply congrArg ULift.up
      funext k
      have hk := k.isLt
      omega
    have hlhs : Vect2Cat.add
        ((chainMapComp Vect2Cat.{v} (truncCocone.ι N) f).map (m + 1))
        (Vect2Cat.neg ((chainMapId Vect2Cat.{v} truncCocone.pt).map (m + 1))) =
        Vect2Cat.id (finVec2 1) := by
      dsimp only [chainMapComp, chainMapId, truncCocone, const1Cx, Vect2Cat]
      rw [hf0]
      apply f2Lin_ext
      intro x
      change (finVec2 1).add ((inclLin (truncDim N.down (m + 1)) 1).toFun (finVec2 _).zero) x = x
      rw [f2Lin_map_zero, (finVec2 1).zero_add]
    have hrhs : Vect2Cat.add
        (Vect2Cat.comp (truncCocone.pt.d m) (h m))
        (Vect2Cat.comp (h (m + 1)) (truncCocone.pt.d (m + 1))) =
        Vect2Cat.zero (finVec2 1) (finVec2 1) := by
      dsimp only [truncCocone, const1Cx, Vect2Cat]
      apply f2Lin_ext
      intro x
      dsimp only
      rw [(finVec2 1).zero_add]
      exact f2Lin_map_zero (h (m + 1))
    rw [hlhs, hrhs] at hspec
    exact finVec2_one_id_ne_zero hspec
  · intro a b hbd
    exact finVec2_one_id_ne_zero (hbd (b + 1) (Or.inr (by omega)))

end Counterexample

section Part4

universe v

lemma part4_exactness (I : DirPoset.{v}) (F : ChainDirSys Vect2Cat.{v} I)
    (c : ChainCocone Vect2Cat.{v} F) (hc : ∀ n : Int, IsF2Colim (c.deg n)) (n : Int) :
    (∀ z : (c.pt.obj n).Carrier, (c.pt.d n).toFun z = (c.pt.obj (n + 1)).zero →
      ∃ (i : I.Idx) (x : ((F.obj i).obj n).Carrier),
        ((F.obj i).d n).toFun x = ((F.obj i).obj (n + 1)).zero ∧
        ((c.ι i).map n).toFun x = z) ∧
    (∀ (i : I.Idx) (x : ((F.obj i).obj (n + 1)).Carrier) (y : (c.pt.obj n).Carrier),
      (c.pt.d n).toFun y = ((c.ι i).map (n + 1)).toFun x →
      ∃ (j : I.Idx) (hij : I.le i j) (w : ((F.obj j).obj n).Carrier),
        ((F.obj j).d n).toFun w = ((F.map hij).map (n + 1)).toFun x) := by
  constructor
  · intro z hz
    rcases (hc n).1 z with ⟨i, x0, hx0⟩
    dsimp only [ChainCocone.deg, ChainDirSys.deg] at x0 hx0
    have hcz : ((c.ι i).map (n + 1)).toFun (((F.obj i).d n).toFun x0) =
        ((c.ι i).map (n + 1)).toFun ((F.obj i).obj (n + 1)).zero := by
      have hcomm : ((c.ι i).map (n + 1)).toFun (((F.obj i).d n).toFun x0) =
          (c.pt.d n).toFun (((c.ι i).map n).toFun x0) :=
        congrArg (fun (f : F2Lin ((F.obj i).obj n) (c.pt.obj (n + 1))) => f.toFun x0)
          ((c.ι i).comm n).symm
      rw [hcomm, hx0, hz, f2Lin_map_zero]
    rcases (hc (n + 1)).2 i _ _ hcz with ⟨j, hij, hj⟩
    dsimp only [ChainDirSys.deg] at hj
    refine ⟨j, ((F.map hij).map n).toFun x0, ?_, ?_⟩
    · have hcomm : ((F.obj j).d n).toFun (((F.map hij).map n).toFun x0) =
          ((F.map hij).map (n + 1)).toFun (((F.obj i).d n).toFun x0) :=
        congrArg (fun (f : F2Lin ((F.obj i).obj n) ((F.obj j).obj (n + 1))) => f.toFun x0)
          ((F.map hij).comm n)
      rw [hcomm, hj, f2Lin_map_zero]
    · have hcomm : ((c.ι j).map n).toFun (((F.map hij).map n).toFun x0) =
          ((c.ι i).map n).toFun x0 :=
        congrArg (fun (f : F2Lin ((F.obj i).obj n) (c.pt.obj n)) => f.toFun x0)
          (c.comm hij n)
      rw [hcomm, hx0]
  · intro i x y hy
    rcases (hc n).1 y with ⟨k, w0, hw0⟩
    dsimp only [ChainCocone.deg, ChainDirSys.deg] at w0 hw0
    rcases I.directed i k with ⟨l, hil, hkl⟩
    let w1 := ((F.map hkl).map n).toFun w0
    let x1 := ((F.map hil).map (n + 1)).toFun x
    have hcl : ((c.ι l).map (n + 1)).toFun (((F.obj l).d n).toFun w1) =
        ((c.ι l).map (n + 1)).toFun x1 := by
      have hcomm1 : ((c.ι l).map (n + 1)).toFun (((F.obj l).d n).toFun w1) =
          (c.pt.d n).toFun (((c.ι l).map n).toFun w1) :=
        congrArg (fun (f : F2Lin ((F.obj l).obj n) (c.pt.obj (n + 1))) => f.toFun w1)
          ((c.ι l).comm n).symm
      have hcomm2 : ((c.ι l).map n).toFun w1 = ((c.ι k).map n).toFun w0 :=
        congrArg (fun (f : F2Lin ((F.obj k).obj n) (c.pt.obj n)) => f.toFun w0)
          (c.comm hkl n)
      have hcomm3 : ((c.ι l).map (n + 1)).toFun x1 = ((c.ι i).map (n + 1)).toFun x :=
        congrArg (fun (f : F2Lin ((F.obj i).obj (n + 1)) (c.pt.obj (n + 1))) => f.toFun x)
          (c.comm hil (n + 1))
      rw [hcomm1, hcomm2, hw0, hy, hcomm3]
    rcases (hc (n + 1)).2 l _ _ hcl with ⟨j, hlj, hj⟩
    dsimp only [ChainDirSys.deg] at hj
    refine ⟨j, I.trans hil hlj, ((F.map hlj).map n).toFun w1, ?_⟩
    have hcomm1 : ((F.obj j).d n).toFun (((F.map hlj).map n).toFun w1) =
        ((F.map hlj).map (n + 1)).toFun (((F.obj l).d n).toFun w1) :=
      congrArg (fun (f : F2Lin ((F.obj l).obj n) ((F.obj j).obj (n + 1))) => f.toFun w1)
        ((F.map hlj).comm n)
    have hcomm2 : ((F.map (I.trans hil hlj)).map (n + 1)).toFun x =
        ((F.map hlj).map (n + 1)).toFun x1 :=
      congrArg (fun (f : F2Lin ((F.obj i).obj (n + 1)) ((F.obj j).obj (n + 1))) => f.toFun x)
        (F.map_trans hil hlj (n + 1))
    rw [hcomm1, hj, ← hcomm2]

end Part4

end OMA.P_mo_312870

theorem OMA.solution : type_of% @OMA.S_mo_312870.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro Obj D I X a b hb F c hcomp
    refine ⟨fun k => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact OMA.P_mo_312870.part1_dg_surj D I X a b hb F c hcomp k
    · exact OMA.P_mo_312870.part1_dg_inj D I X a b hb F c hcomp k
    · exact OMA.P_mo_312870.part1_ch_surj D I X a b hb F c hcomp
    · exact OMA.P_mo_312870.part1_ch_inj D I X a b hb F c hcomp
    · exact OMA.P_mo_312870.part1_k_surj D I X a b hb F c hcomp
    · exact OMA.P_mo_312870.part1_k_inj D I X a b hb F c hcomp
  · exact OMA.P_mo_312870.part2_compact
  · exact OMA.P_mo_312870.part2_counterexample
  · exact OMA.P_mo_312870.part4_exactness
