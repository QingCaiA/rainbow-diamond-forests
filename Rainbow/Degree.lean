import Rainbow.Allocation
namespace Rainbow.Ports
open Finset
open scoped Classical

variable {W : Type*} {G F M : W → W → Prop} {X : Finset W}
    {r : W → ℕ} {R : W → Prop}

/-- Degeneracy exactly two, tested on finite induced subgraphs. -/
def Two (X : Finset W) (G : W → W → Prop) : Prop :=
  (∀ T ⊆ X, T.Nonempty → ∃ v ∈ T, (T.filter (G v)).card ≤ 2) ∧
  ∃ T ⊆ X, T.Nonempty ∧ ∀ v ∈ T, 2 ≤ (T.filter (G v)).card

theorem Split.two (s : Split G F M r R) (sym : ∀ x y, G x y → G y x)
    (cy : Graph.HasCycle G X) : Two X G := by
  constructor
  · intro T _ pos
    obtain ⟨x,hx,mx⟩ := exists_max_image T r pos
    refine ⟨x,hx,?_⟩
    have count (D : W → W → Prop) (one : Single D) : (T.filter (D x)).card ≤ 1 :=
      card_le_one.mpr fun _ a _ b => one x _ _ (mem_filter.mp a).2 (mem_filter.mp b).2
    have sub : T.filter (G x) ⊆ T.filter (M x) ∪ T.filter (Down F r x) := by
      intro y hy
      obtain ⟨u,v⟩ := mem_filter.mp hy
      rcases s.all _ _ v with a|a
      · exact mem_union_right _ (mem_filter.mpr ⟨u,a,
          lt_of_le_of_ne (mx _ u) (s.rank.diff _ _ a).symm⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨u,a⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (count _ s.one) (count _ s.rank.single)))
  obtain ⟨l,a,h⟩ := cy
  let T := (range l).image a
  refine ⟨T,h.sub,⟨a 0,mem_image_of_mem _ (mem_range.mpr (by have := h.1;omega))⟩,?_⟩
  intro x hx
  obtain ⟨u,v,ne,p,q⟩ := h.two hx
  obtain ⟨hu,_,e⟩ := h.arc p
  obtain ⟨_,hv,d⟩ := h.arc q
  have pair : ({u,v} : Finset W) ⊆ T.filter (G x) :=
    insert_subset (mem_filter.mpr ⟨hu,sym _ _ e⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,d⟩))
  exact (card_pair ne).ge.trans (card_le_card pair)

theorem exact_two {n : ℕ} (B : Frame n) (i : Fin n) :
    Two univ (net B) := (cut B (fun _ => 0)).two (fun _ _ => net.flip) (triangle B i)

theorem attached_two {n m : ℕ} (B : Frame n) (a : Spare B) (i : Fin n) (A : Fringe (Point n) m) :
    Two univ (add A (net B)) := by
  obtain ⟨_,_,_,_,s⟩ := (extend A (witness a)).1
  apply s.two _ (extend_cycle A (triangle B i))
  rintro (x|x) (y|y) e
  · exact net.flip e
  · exact e
  · exact e
  exact Or.symm e

end Rainbow.Ports
