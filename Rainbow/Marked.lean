import Rainbow.Sparsity

/-! Keep the same marked vertices on every part of every rainbow graph. -/
namespace Rainbow.Gem
open Finset
open scoped Classical
variable {X Y I V W C : Type*} {c : V → V → C} {S : Finset V}

/-- Two local palettes with three simultaneous budgets. -/
def Marked (c : V → V → C) (S : Finset V) : Prop :=
  ∃ R : V → Prop, ∀ T ⊆ S, T.Nonempty → ∃ P Q : Finset C,
    P.card ≤ T.card ∧ Q.card ≤ (T.filter R).card - 1 ∧
    (P ∪ Q).card + (T.filter R).card + 1 ≤ 2*T.card ∧
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ((R x ∧ R y) → c x y ∈ Q) ∧ (¬ (R x ∧ R y) → c x y ∈ P)

lemma count_filter_map (T : Finset W) (f : W → V) (R : V → Prop)
    (i : Set.InjOn f ↑T) :
    ((T.image f).filter R).card = (T.filter (fun x => R (f x))).card := by
  rw [filter_image,card_image_of_injOn (i.mono (coe_subset.mpr (filter_subset _ _)))]

theorem marked_map {h : W → W → C} {T : Finset W} (hc : Marked c S) (f : W → V)
    (maps : ∀ x ∈ T, f x ∈ S) (inj : Set.InjOn f ↑T)
    (eq : ∀ x ∈ T, ∀ y ∈ T, h x y = c (f x) (f y)) : Marked h T := by
  obtain ⟨R,r⟩ := hc
  refine ⟨fun x => R (f x),?_⟩
  intro U sub pos
  have i := inj.mono (coe_subset.mpr sub)
  obtain ⟨P,Q,a,b,d,w⟩ := r (U.image f) (image_subset_iff.mpr fun x hx => maps _ (sub hx))
    (pos.image f)
  rw [count_filter_map U f R i] at b d
  rw [card_image_of_injOn i] at a d
  refine ⟨P,Q,a,b,d,?_⟩
  intro x hx y hy ne
  rw [eq _ (sub hx) _ (sub hy)]
  exact w _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (fun e => ne (i hx hy e))

theorem marked_grow [DecidableEq V] {d : V → V → C} {x : V} {i : C}
    (hc : Marked c (S.erase x)) (sc : ∀ u v, d u v = d v u)
    (inside : ∀ y ∈ S.erase x, ∀ z ∈ S.erase x, d y z = c y z)
    (star : ∀ y ∈ S.erase x, d x y = i) : Marked d S := by
  obtain ⟨R,r⟩ := hc
  let A : V → Prop := fun u => u ≠ x ∧ R u
  refine ⟨A,?_⟩
  intro T sub pos
  have eq : @Finset.filter V A (fun u => Classical.propDecidable (A u)) T = (T.erase x).filter R := by
    ext u
    simp only [A,mem_filter,mem_erase]
    tauto
  rw [eq]
  unfold A
  have sb : T.erase x ⊆ S.erase x := erase_subset_erase x sub
  rcases (T.erase x).eq_empty_or_nonempty with emp|ne
  · have only (u) (hu : u ∈ T) : u = x := by
      by_contra e
      exact (not_mem_empty u) (emp ▸ mem_erase.mpr ⟨e,hu⟩ : u ∈ (∅ : Finset V))
    have z := card_pos.mpr pos
    refine ⟨∅,∅,by simp,by simp,by simp [emp];omega,?_⟩
    intro u hu v hv uv
    exact (uv ((only _ hu).trans (only _ hv).symm)).elim
  obtain ⟨P,Q,a,b,e,w⟩ := r _ sb ne
  by_cases has : x ∈ T
  · have size := card_erase_add_one has
    have pi := card_insert_le i P
    have add : (insert i P ∪ Q).card ≤ (P ∪ Q).card + 1 := by
      rw [insert_union]
      exact card_insert_le _ _
    refine ⟨insert i P,Q,by omega,b,by omega,?_⟩
    intro u hu v hv uv
    by_cases ux : u = x
    · subst u
      simp [star v (sb (mem_erase.mpr ⟨uv.symm,hv⟩))]
    have u' := mem_erase.mpr ⟨ux,hu⟩
    by_cases vx : v = x
    · subst v
      rw [sc,star _ (sb u')]
      simp
    have v' := mem_erase.mpr ⟨vx,hv⟩
    rw [inside _ (sb u') _ (sb v')]
    have z := w _ u' _ v' uv
    exact ⟨fun h => z.1 ⟨h.1.2,h.2.2⟩,fun h => mem_insert_of_mem
      (z.2 fun k => h ⟨⟨ux,k.1⟩,vx,k.2⟩)⟩
  rw [erase_eq_of_not_mem has] at a b e w sb ⊢
  refine ⟨P,Q,a,b,e,?_⟩
  intro u hu v hv uv
  have ux : u ≠ x := fun h => has (h ▸ hu)
  have vx : v ≠ x := fun h => has (h ▸ hv)
  rw [inside _ (sb hu) _ (sb hv)]
  have z := w _ hu _ hv uv
  exact ⟨fun h => z.1 ⟨h.1.2,h.2.2⟩,fun h => z.2 fun k => h ⟨⟨ux,k.1⟩,vx,k.2⟩⟩

theorem marked_paint [LinearOrder Y] [LinearOrder I]
    (c : X ⊕ Y → X ⊕ Y → C) (p : X → C) (d : Y → C)
    (u : X → I) (v : Y → I) (q : I → C) (sc : ∀ x y, c x y = c y x)
    (left : ∀ x z, c (.inl x) (.inl z) = p x ∨ c (.inl x) (.inl z) = p z)
    (cross : ∀ x y, c (.inl x) (.inr y) = p x ∨ (u x = v y ∧ c (.inl x) (.inr y) = d y))
    (right : ∀ y z, c (.inr y) (.inr z) =
      if v y = v z then d (min y z) else q (min (v y) (v z)))
    (S : Finset (X ⊕ Y)) : Marked c S := by
  let R : X ⊕ Y → Prop := Sum.elim (fun _ => False) (fun _ => True)
  refine ⟨R,?_⟩
  intro T _ pos
  let A := T.toLeft
  let B := T.toRight
  have size : A.card + B.card = T.card := card_toLeft_add_card_toRight
  have count : (T.filter R).card = B.card := by
    have e : T.filter R = B.image Sum.inr := by
      ext x
      cases x <;> simp [R,B]
    rw [e,card_image_of_injective _ Sum.inr_injective]
  rw [count]
  obtain ⟨D,db,da,d₁,d₂⟩ := available A B u v
  obtain ⟨Q,qb,q₁⟩ := groups B v
  let P := A.image p ∪ D.image d
  have pm {x} (hx : x ∈ A) : p x ∈ P := mem_union_left _ (mem_image_of_mem _ hx)
  have cm (x) (hx : .inl x ∈ T) (y) (hy : .inr y ∈ T) :
      c (.inl x) (.inr y) ∈ P := by
    rcases cross x y with e|⟨e,h⟩
    · rw [e]; exact pm (mem_toLeft.mpr hx)
    · rw [h]; exact mem_union_right _ (mem_image_of_mem _ (d₁ _ (mem_toLeft.mpr hx)
        _ (mem_toRight.mpr hy) e))
  let J := B.filter fun y => ∃ z ∈ B, v z = v y ∧ y < z
  have jb : J.card + (B.image v).card ≤ B.card := by
    have cover : B.image v ⊆ (B \ J).image v := by
      intro i hi
      obtain ⟨y,hy,hv⟩ := mem_image.mp hi
      let F := B.filter fun z => v z = i
      have ne : F.Nonempty := ⟨y,mem_filter.mpr ⟨hy,hv⟩⟩
      obtain ⟨hm,he⟩ := mem_filter.mp (max'_mem F ne)
      refine mem_image.mpr ⟨F.max' ne,mem_sdiff.mpr ⟨hm,?_⟩,he⟩
      intro h
      obtain ⟨z,hz,e,lt⟩ := (mem_filter.mp h).2
      exact (not_lt_of_ge (le_max' F z (mem_filter.mpr ⟨hz,e.trans he⟩))) lt
    have h := (card_le_card cover).trans card_image_le
    have z := card_sdiff_add_card_eq_card (show J ⊆ B from filter_subset _ _)
    omega
  let L := J.image d ∪ Q.image q
  have cols : L.card ≤ B.card - 1 := by
    have a : L.card ≤ J.card + Q.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    rcases B.eq_empty_or_nonempty with h|h
    · simp [h,J,L,show Q = ∅ by simpa [h] using qb]
    have z := card_pos.mpr (h.image v)
    omega
  have pl : P.card ≤ A.card+D.card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine ⟨P,L,by omega,cols,?_,?_⟩
  · have i := card_pos.mpr pos
    have jl : J ⊆ D := by
      intro y hy
      obtain ⟨a,z,b,e,lt⟩ := mem_filter.mp hy
      have w := d₂ _ a _ b e.symm lt.ne
      rwa [min_eq_left lt.le] at w
    have cover : P ∪ L ⊆ P ∪ Q.image q := by
      refine union_subset subset_union_left (union_subset ?_ subset_union_right)
      exact fun _ a => mem_union_left _ (mem_union_right _ (image_mono d jl a))
    have card := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add pl (show (Q.image q).card ≤ Q.card from card_image_le)))
    rcases B.eq_empty_or_nonempty with h|h
    · rw [h,card_empty] at db size ⊢
      simp [h] at qb
      have eq := card_eq_zero.mpr qb
      omega
    have z := card_pos.mpr (h.image v)
    omega
  rintro (x|y) hx (w|z) hz ne
  · refine ⟨fun h => False.elim h.1,fun _ => ?_⟩
    rcases left x w with h|h
    · rw [h]; exact pm (mem_toLeft.mpr hx)
    · rw [h]; exact pm (mem_toLeft.mpr hz)
  · exact ⟨fun h => False.elim h.1,fun _ => cm _ hx _ hz⟩
  · rw [sc]; exact ⟨fun h => False.elim h.2,fun _ => cm _ hz _ hx⟩
  · refine ⟨fun _ => ?_,fun h => (h ⟨trivial,trivial⟩).elim⟩
    rw [right]
    have hy : y ∈ B := mem_toRight.mpr hx
    have hz' : z ∈ B := mem_toRight.mpr hz
    split
    next e =>
      apply mem_union_left
      apply mem_image_of_mem
      rcases lt_or_gt_of_ne (show y ≠ z from fun eq => ne (congrArg Sum.inr eq)) with a|a
      · rw [min_eq_left a.le]; exact mem_filter.mpr ⟨hy,z,hz',e.symm,a⟩
      rw [min_eq_right a.le]; exact mem_filter.mpr ⟨hz',y,hy,e,a⟩
    next e => exact mem_union_right _ (mem_image_of_mem _ (q₁ _ hy _ hz' e))

end Rainbow.Gem
