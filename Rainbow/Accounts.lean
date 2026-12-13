import Rainbow.BudgetTest
open Finset
namespace Rainbow.Ports
open scoped Classical
variable {W : Type*} {X T U : Finset W} {E D : Finset (W × W)}
  {G F M J : W → W → Prop} {r : W → ℕ} {R : W → Prop}

def Single (F : W → W → Prop) : Prop := ∀ x y z, F x y → F x z → y = z

/-- Each edge has a payer in U. Each payer has at most one possible partner. -/
theorem bill (ori : Graph.Oriented E) (one : Single J)
    (hit : ∀ x y, (x,y) ∈ E → (x ∈ U ∧ J x y) ∨ (y ∈ U ∧ J y x)) :
    E.card ≤ U.card := by
  let f (a : W × W) := if a.1 ∈ U ∧ J a.1 a.2 then a.1 else a.2
  have key (a : W × W) (h : a ∈ E) :
      f a ∈ U ∧ ∃ b, J (f a) b ∧ (a = (f a,b) ∨ a = (b,f a)) := by
    rcases a with ⟨x,y⟩
    by_cases z : x ∈ U ∧ J x y
    · have v : f (x,y) = x := if_pos z
      rw [v]; exact ⟨z.1,y,z.2,Or.inl rfl⟩
    have v : f (x,y) = y := if_neg z
    have e := (hit x y h).resolve_left z
    rw [v];exact ⟨e.1,x,e.2,Or.inr rfl⟩
  apply card_le_card_of_injOn f (fun x hx => (key _ hx).1)
  intro a ha b hb eq
  obtain ⟨_,u,p,x⟩ := key a ha
  obtain ⟨_,v,q,y⟩ := key b hb
  rw [eq] at x p
  have e := one _ _ _ p q
  subst v
  rcases x with i|i <;> rcases y with j|j
  · exact i.trans j.symm
  · exact (ori _ _ (i ▸ ha) (j ▸ hb)).elim
  · exact (ori _ _ (i ▸ ha) (j ▸ hb)).elim
  exact i.trans j.symm

def Down (F : W → W → Prop) (r : W → ℕ) (x y : W) := F x y ∧ r y < r x

structure Ranked (F : W → W → Prop) (r : W → ℕ) : Prop where
  flip : ∀ x y, F x y → F y x
  diff : ∀ x y, F x y → r x ≠ r y
  single : Single (Down F r)

theorem Ranked.count (f : Ranked F r) (e : Inside F T E) : E.card ≤ T.card - 1 := by
  rcases T.eq_empty_or_nonempty with eq|ne
  · have : E = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro ⟨x,y⟩ h
      have m := (e.2 x y h).1
      simp [eq] at m
    simp [this]
  obtain ⟨a,ha,minimal⟩ := exists_min_image T r ne
  rw [← card_erase_of_mem ha]
  apply bill e.1 f.single
  intro x y xy
  obtain ⟨p,q,h⟩ := e.2 _ _ xy
  rcases lt_or_gt_of_ne (f.diff _ _ h) with b|b
  · exact .inr ⟨mem_erase.mpr ⟨fun u => (not_lt_of_ge (minimal x p)) (u ▸ b),q⟩,
      f.flip _ _ h,b⟩
  exact .inl ⟨mem_erase.mpr ⟨fun u => (not_lt_of_ge (minimal y q)) (u ▸ b),p⟩,h,b⟩

theorem Ranked.acyclic (f : Ranked F r) (sub : ∀ x ∈ T, ∀ y ∈ T, G x y → F x y) :
    ¬ Graph.HasCycle G T := by
  rintro ⟨l,a,c⟩
  have pos : ((range l).image a).Nonempty :=
    ⟨a 0,mem_image_of_mem _ (mem_range.mpr (by have := c.1;omega))⟩
  obtain ⟨x,hx,mx⟩ := exists_max_image _ r pos
  obtain ⟨u,v,ne,p,q⟩ := c.two hx
  obtain ⟨hu,_,ux⟩ := c.arc p
  obtain ⟨_,hv,xv⟩ := c.arc q
  have i := f.flip _ _ (sub _ (c.sub hu) _ (c.sub hx) ux)
  have j := sub _ (c.sub hx) _ (c.sub hv) xv
  exact ne (f.single x u v ⟨i,lt_of_le_of_ne (mx _ hu) (f.diff _ _ i).symm⟩
    ⟨j,lt_of_le_of_ne (mx _ hv) (f.diff _ _ j).symm⟩)

/-- A forest and a matching crossing the two parts. -/
structure Split (G F M : W → W → Prop) (r : W → ℕ) (R : W → Prop) : Prop where
  rank : Ranked F r
  one : Single M
  sym : ∀ x y, M x y → M y x
  cross : ∀ x y, M x y → (R x ↔ ¬ R y)
  all : ∀ x y, G x y → F x y ∨ M x y

theorem Split.numbers (s : Split G F M r R) (e : Inside G T E) (pos : T.Nonempty) :
    E.card + 1 ≤ T.card + T.card/2 ∧ E.card + (T.filter R).card + 1 ≤ 2*T.card := by
  let L := E.filter fun a => M a.1 a.2
  have rem : Inside F T (E \ L) := by
    refine ⟨fun i j a b => e.1 i j (mem_sdiff.mp a).1 (mem_sdiff.mp b).1,?_⟩
    intro i j a
    obtain ⟨h,neg⟩ := mem_sdiff.mp a
    obtain ⟨u,v,w⟩ := e.2 _ _ h
    exact ⟨u,v,(s.all _ _ w).resolve_right (fun k => neg (mem_filter.mpr ⟨h,k⟩))⟩
  have o : Graph.Oriented L := fun i j a b => e.1 i j (mem_filter.mp a).1 (mem_filter.mp b).1
  have first : L.card ≤ (T.filter R).card := by
    apply bill o s.one
    intro x y h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨u,v,_⟩ := e.2 _ _ a
    by_cases k : R y
    · exact .inr ⟨mem_filter.mpr ⟨v,k⟩,s.sym _ _ b⟩
    exact .inl ⟨mem_filter.mpr ⟨u,(s.cross x y b).mpr k⟩,b⟩
  have second : L.card ≤ (T \ T.filter R).card := by
    apply bill o s.one
    intro x y h
    obtain ⟨a,b⟩ := mem_filter.mp h
    obtain ⟨u,v,_⟩ := e.2 _ _ a
    by_cases k : R y
    · exact .inl ⟨mem_sdiff.mpr ⟨u,fun l => (s.cross x y b).mp (mem_filter.mp l).2 k⟩,b⟩
    exact .inr ⟨mem_sdiff.mpr ⟨v,fun l => k (mem_filter.mp l).2⟩,s.sym _ _ b⟩
  have z := card_sdiff_add_card_eq_card (filter_subset R T)
  have a := card_sdiff_add_card_eq_card (show L ⊆ E from filter_subset _ _)
  have b := s.rank.count rem
  have h := card_pos.mpr pos
  constructor <;> omega

theorem Split.sparse (s : Split G F M r R) (X : Finset W) : Sparse X G :=
  fun _ _ p _ e => (s.numbers e p).1

/-- A one-out orientation off the marked part suffices in the split class. -/
theorem Split.accept (s : Split G F M r R) (X : Finset W) (one : Single J)
    (cover : ∀ x y, G x y → ¬ (R x ∧ R y) → J x y ∨ J y x) : Valid X G R := by
  intro T _ pos E e
  have core : Inside F (T.filter R) (inner R E) := by
    refine ⟨fun x y a b => e.1 x y (mem_filter.mp a).1 (mem_filter.mp b).1,?_⟩
    intro x y h
    obtain ⟨a,p,q⟩ := mem_filter.mp h
    obtain ⟨u,v,w⟩ := e.2 _ _ a
    exact ⟨mem_filter.mpr ⟨u,p⟩,mem_filter.mpr ⟨v,q⟩,
      (s.all x y w).resolve_right (fun l => (s.cross _ _ l).mp p q)⟩
  have out : (E \ inner R E).card ≤ T.card := by
    apply bill (fun x y a b => e.1 x y (mem_sdiff.mp a).1 (mem_sdiff.mp b).1) one
    intro x y h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    obtain ⟨u,v,w⟩ := e.2 _ _ a
    exact (cover _ _ w (fun i => b (mem_filter.mpr ⟨a,i⟩))).imp (fun k => ⟨u,k⟩) (fun k => ⟨v,k⟩)
  have part := card_sdiff_add_card_eq_card (show inner R E ⊆ E from filter_subset _ _)
  exact ⟨by omega,s.rank.count core,(s.numbers e pos).2⟩

end Rainbow.Ports
