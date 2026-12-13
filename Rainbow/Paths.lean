import Rainbow.Accounts

namespace Rainbow.Ports
open Finset
open scoped Classical
variable {W I : Type*} {X U : Finset W} {G F M : W → W → Prop} {r : W → ℕ}
    {R : W → Prop} {A : Finset I} {use : I → W → W → Prop}

/-- A route may use more edges than its witnessing path. A pair is undirected. -/
def Routes (G : W → W → Prop) (U : Finset W) (A : Finset I)
    (use : I → W → W → Prop) : Prop :=
  (∀ i ∈ A, ∀ j ∈ A, ∀ x y, use i x y → use j x y → i = j) ∧
  (∀ i ∈ A, ∀ x y, use i x y → use i y x) ∧
  ∀ i ∈ A, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
    ((G x y ∧ use i x y) ∨ ∃ z, G x z ∧ use i x z ∧ G y z ∧ use i y z)

def Capacity (X : Finset W) (G : W → W → Prop) : Prop :=
  ∀ U ⊆ X, U.Nonempty → ∀ (I : Type) (A : Finset I) (use : I → W → W → Prop),
    Routes G U A use → A.card + 1 ≤ 2*U.card

lemma charge_paths (one : Single F)
    (dis : ∀ i ∈ A, ∀ j ∈ A, ∀ x y, use i x y → use j x y → i = j)
    (hit : ∀ i ∈ A, ∃ x ∈ U, ∃ y, F x y ∧ use i x y) : A.card ≤ U.card := by
  rcases A.eq_empty_or_nonempty with h|⟨i,hi⟩
  · simp [h]
  obtain ⟨x,_,_⟩ := hit i hi
  haveI : Nonempty W := ⟨x⟩
  choose! p mem step using hit
  apply card_le_card_of_injOn p mem
  intro i hi j hj eq
  obtain ⟨x,l,u⟩ := step _ hi
  obtain ⟨y,d,v⟩ := step _ hj
  rw [eq] at l u
  have z := one _ _ _ l d
  subst y
  exact dis _ hi _ hj _ _ u v

theorem Split.paths (s : Split G F M r R) (pos : U.Nonempty) (p : Routes G U A use) :
    A.card + 1 ≤ 2*U.card := by
  obtain ⟨a,ha,low⟩ := exists_min_image U r pos
  let B := A.filter fun i => ∃ x ∈ U, ∃ y, M x y ∧ use i x y
  have sb : B ⊆ A := filter_subset _ _
  have b : B.card ≤ U.card := charge_paths (use:=use) s.one
    (fun i h j k => p.1 i (sb h) j (sb k)) (fun _ h => (mem_filter.mp h).2)
  have rest : (A \ B).card ≤ (U.erase a).card := by
    apply charge_paths (use:=use) s.rank.single
      (fun i h j k => p.1 i (mem_sdiff.mp h).1 j (mem_sdiff.mp k).1)
    intro i hi
    obtain ⟨h,no⟩ := mem_sdiff.mp hi
    have keep (x) (hx : x ∈ U) (z) (g : G x z) (u : use i x z) : F x z :=
      (s.all _ _ g).resolve_right fun e => no (mem_filter.mpr ⟨h,x,hx,z,e,u⟩)
    obtain ⟨x,hx,y,hy,ne,w⟩ := p.2.2 i h
    rcases w with ⟨g,u⟩|⟨z,g,u,d,v⟩
    · have t := keep _ hx _ g u
      rcases lt_or_gt_of_ne (s.rank.diff _ _ t) with l|l
      · exact ⟨y,mem_erase.mpr ⟨fun e => (not_lt_of_ge (low _ hx)) (e ▸ l),hy⟩,
          x,⟨s.rank.flip _ _ t,l⟩,p.2.1 i h _ _ u⟩
      exact ⟨x,mem_erase.mpr ⟨fun e => (not_lt_of_ge (low _ hy)) (e ▸ l),hx⟩,y,⟨t,l⟩,u⟩
    have t := keep _ hx _ g u
    have j := keep _ hy _ d v
    have l := s.rank.diff _ _ t
    have k := s.rank.diff _ _ j
    by_contra! fail
    have block (w) (hw : w ∈ U) (e : F w z) (a' : use i w z) (lt : r z < r w) :
        r w = r a := by
      by_contra diff
      exact fail w (mem_erase.mpr ⟨fun e => diff (congrArg r e),hw⟩) z ⟨e,lt⟩ a'
    have lx := block x hx t u
    have ly := block y hy j v
    have ax := low _ hx
    have ay := low _ hy
    by_cases xz : r x < r z
    · exact ne (s.rank.single z _ _ ⟨s.rank.flip _ _ t,xz⟩ ⟨s.rank.flip _ _ j,by omega⟩)
    have xx : x = a := by
      by_contra xne
      exact fail _ (mem_erase.mpr ⟨xne,hx⟩) _ ⟨t,by omega⟩ u
    have yy : y = a := by
      by_contra yne
      exact fail _ (mem_erase.mpr ⟨yne,hy⟩) _ ⟨j,by omega⟩ v
    exact ne (xx.trans yy.symm)
  have := card_sdiff_add_card_eq_card sb
  have := card_erase_add_one ha
  omega

theorem Split.capacity (s : Split G F M r R) (X : Finset W) : Capacity X G :=
  fun _ _ h _ _ _ p => s.paths h p

end Rainbow.Ports
