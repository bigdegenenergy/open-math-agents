import OMAStatements.S_mo_278070

open OMA.S_mo_278070

namespace OMA.P_mo_278070

theorem below_one {p q : PosRat} (h : PosRat.lt p q) (hq : q.num < q.den) :
    p.num < p.den := by
  have h' : p.num * q.den < q.num * p.den := h
  have h'' := Nat.mul_lt_mul_of_pos_right hq p.den_pos
  rw [Nat.mul_comm q.den p.den] at h''
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans h' h'')

theorem between_one (p : PosRat) (hp : p.num < p.den) :
    ∃ q : PosRat, PosRat.lt p q ∧ q.num < q.den := by
  refine ⟨⟨p.num + p.den, 2 * p.den, Nat.add_pos_left p.num_pos _, 
    Nat.mul_pos (by decide) p.den_pos⟩, ?_, ?_⟩
  · change p.num * (2 * p.den) < (p.num + p.den) * p.den
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) p.den_pos
  · change p.num + p.den < 2 * p.den
    omega

theorem cut_ext (x y : ENNReal) (h : x.cut = y.cut) : x = y := by
  cases x
  cases y
  cases h
  rfl

def phi' (A : PosNat → Prop) : ENNReal where
  cut p := (∃ k, A k) ∧ p.num < p.den
  down h hp := ⟨hp.1, below_one h hp.2⟩
  open_above {p} hp := by
    obtain ⟨q, hq, hq'⟩ := between_one p hp.2
    exact ⟨q, hq, hp.1, hq'⟩

def mu' : LscSubmeasure where
  phi := phi'
  phi_empty := by
    apply cut_ext
    funext p
    apply propext
    exact ⟨fun h => h.1.elim (fun _ hk => hk), False.elim⟩
  mono A B h p hp := by
    obtain ⟨⟨k, hk⟩, hlt⟩ := hp
    exact ⟨⟨k, h k hk⟩, hlt⟩
  subadd A B p hp := by
    obtain ⟨⟨k, hk⟩, hlt⟩ := hp
    rcases hk with ha | hb
    · exact Or.inl ⟨⟨k, ha⟩, hlt⟩
    · exact Or.inr (Or.inl ⟨⟨k, hb⟩, hlt⟩)
  lsc A := by
    apply cut_ext
    funext p
    apply propext
    change ((∃ k, A k) ∧ p.num < p.den) ↔
      (∃ n : Nat, (∃ k : PosNat, A k ∧ k.val ≤ n) ∧ p.num < p.den)
    constructor
    · rintro ⟨⟨k, hk⟩, hp⟩
      exact ⟨k.val, ⟨k, hk, Nat.le_refl _⟩, hp⟩
    · rintro ⟨n, ⟨k, hk, _⟩, hp⟩
      exact ⟨⟨k, hk⟩, hp⟩

theorem tail_iff (A : PosNat → Prop) (p : PosRat) :
    (tailNorm mu' A).cut p ↔ (∀ n : Nat, ∃ k : PosNat, A k ∧ n < k.val) ∧ p.num < p.den := by
  change (∃ r : PosRat, PosRat.lt p r ∧
    ∀ n : Nat, (∃ k : PosNat, A k ∧ n < k.val) ∧ r.num < r.den) ↔ _
  constructor
  · rintro ⟨r, hpr, hr⟩
    exact ⟨fun n => (hr n).1, below_one hpr (hr 0).2⟩
  · rintro ⟨hA, hp⟩
    obtain ⟨r, hpr, hr⟩ := between_one p hp
    exact ⟨r, hpr, fun n => ⟨hA n, hr⟩⟩

theorem unbounded_all (n : Nat) : ∃ k : PosNat, True ∧ n < k.val :=
  ⟨⟨n+1, Nat.succ_pos n⟩, trivial, Nat.lt_succ_self n⟩

end OMA.P_mo_278070

open OMA.P_mo_278070

theorem OMA.solution : type_of% @OMA.S_mo_278070.main := by
  intro h
  have hpos : ENNReal.lt ENNReal.zero (tailNorm mu' (fun _ => True)) := by
    refine ⟨fun p hp => False.elim hp, ⟨⟨1, 2, by decide, by decide⟩, ?_, ?_⟩⟩
    · exact (tail_iff _ _).2 ⟨unbounded_all, by decide⟩
    · exact id
  have hle : ENNReal.le (tailNorm mu' (fun _ => True)) (mu'.phi (fun _ => True)) := by
    intro p hp
    exact ⟨⟨⟨1, by decide⟩, trivial⟩, ((tail_iff _ _).1 hp).2⟩
  have hfinite : ENNReal.lt (mu'.phi (fun _ => True)) ENNReal.top := by
    refine ⟨fun _ _ => trivial, ⟨⟨1, 1, by decide, by decide⟩, trivial, ?_⟩⟩
    intro hp
    exact (Nat.lt_irrefl 1) hp.2
  obtain ⟨B, _, hB, hstrict⟩ := h mu' (fun _ => True) hpos hle hfinite
  obtain ⟨p, hp, _⟩ := hB.2
  have hunbounded := ((tail_iff B p).1 hp).1
  obtain ⟨q, hq, hnq⟩ := hstrict.2
  exact hnq ((tail_iff B q).2 ⟨hunbounded, ((tail_iff _ q).1 hq).2⟩)
