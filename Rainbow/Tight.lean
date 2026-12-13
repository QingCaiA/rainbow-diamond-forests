import Rainbow.Blocks

namespace Rainbow.Ports
open Finset
open scoped Classical
variable {n : ℕ} {B : Frame n} {i j : Fin n} {R : Point n → Prop}

noncomputable def cell (i : Fin n) := (univ : Finset (Fin 4)).image (Prod.mk i)
noncomputable def internal : Finset (Fin 4 × Fin 4) := {(0,1),(0,2),(0,3),(1,2),(1,3)}
noncomputable def liftEdge (i : Fin n) (a : Fin 4 × Fin 4) : Point n × Point n := ((i,a.1),(i,a.2))
noncomputable def piece (i : Fin n) := internal.image (liftEdge i)

lemma mem_cell {x : Point n} : x ∈ cell i ↔ x.1 = i := by
  rcases x with ⟨u,v⟩
  simp [cell,eq_comm]

theorem cell_full (B : Frame n) (i : Fin n) :
    Full univ (net B) (cell i) (piece i) 2 := by
  have all : ∀ x y : Fin 4, (x,y) ∈ internal → x.val < y.val ∧ diamond x y := by
    unfold diamond internal
    decide
  have each (x y : Point n) (e : (x,y) ∈ piece i) :
      x ∈ cell i ∧ y ∈ cell i ∧ x.2.val < y.2.val ∧ net B x y := by
    obtain ⟨⟨a,b⟩,h,k⟩ := mem_image.mp e
    cases Prod.mk.inj k with
    | intro p q =>
      subst x; subst y
      exact ⟨mem_cell.mpr rfl,mem_cell.mpr rfl,(all a b h).1,.inl ⟨rfl,(all a b h).2⟩⟩
  refine ⟨subset_univ _,le_rfl,?_,⟨?_,?_⟩,?_⟩
  · unfold cell
    rw [card_image_of_injective _ (show Function.Injective (Prod.mk i : Fin 4 → Point n) from
      fun _ _ h => (Prod.mk.inj h).2),card_univ,Fintype.card_fin]
  · intro x y a b
    exact (not_lt_of_ge (each x y a).2.2.1.le (each y x b).2.2.1)
  · intro x y a
    obtain ⟨u,v,_,h⟩ := each x y a
    exact ⟨u,v,h⟩
  unfold piece
  have inj : Function.Injective (liftEdge i) := by
    intro a b h
    obtain ⟨l,r⟩ := Prod.mk.inj h
    exact Prod.ext (Prod.mk.inj l).2 (Prod.mk.inj r).2
  rw [card_image_of_injective _ inj]
  decide

lemma forced (r : Valid univ (net B) R) {a : Fin 4} (u : Used B i a) : R (i,a) := by
  obtain ⟨⟨j,b⟩,h⟩ := u
  have ne : i ≠ j := by
    rcases h with h|h
    · exact fun e => (B.less _ _ h).ne (congrArg Fin.val e.symm)
    exact fun e => (B.less _ _ h).ne (congrArg Fin.val e)
  have dis : Disjoint (cell i) (cell j) :=
    disjoint_left.mpr fun _ a b => ne ((mem_cell.mp a).symm.trans (mem_cell.mp b))
  exact (bridge r (cell_full B i) (cell_full B j) dis
    (x:=(i,a)) (y:=(j,b)) (mem_cell.mpr rfl) (mem_cell.mpr rfl) (.inr h)).1

theorem demanded (r : Valid univ (net B) R) (i : Fin n) :
    ∃ a b : Fin 4, diamond a b ∧ ∀ z, Used B i z → z = a ∨ z = b := by
  have full := cell_full B i
  obtain ⟨size,num⟩ := full.tight r
  obtain ⟨⟨x,y⟩,e⟩ := card_pos.mp (show 0 < (inner R (piece i)).card by omega)
  obtain ⟨u,p,q⟩ := mem_filter.mp e
  obtain ⟨mx,my,g⟩ := full.edges.2 _ _ u
  have hx := mem_cell.mp mx
  have hy := mem_cell.mp my
  have same : x.1 = y.1 := hx.trans hy.symm
  have edge : diamond x.2 y.2 := by
    rcases g with h|j|j
    · exact h.2
    · exact ((B.less x y j).ne (congrArg Fin.val same.symm)).elim
    exact ((B.less y x j).ne (congrArg Fin.val same)).elim
  have ne : x ≠ y := fun k => edge.1 (congrArg Prod.snd k)
  have sub : ({x,y} : Finset _) ⊆ (cell i).filter R :=
    insert_subset (mem_filter.mpr ⟨mx,p⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨my,q⟩))
  have eq := eq_of_subset_of_card_le sub (by rw [size];simp [ne])
  refine ⟨x.2,y.2,edge,?_⟩
  intro z hz
  have h : (i,z) ∈ (cell i).filter R := mem_filter.mpr ⟨mem_cell.mpr rfl,forced r hz⟩
  rw [← eq,mem_insert,mem_singleton] at h
  exact h.imp (congrArg Prod.snd) (congrArg Prod.snd)

theorem required (p : Pass univ (net B)) : Compatible B := by
  obtain ⟨R,r⟩ := p
  rintro i ⟨u,v⟩
  obtain ⟨a,b,⟨_,e⟩,h⟩ := demanded r i
  have l := h _ u
  have k := h _ v
  omega

theorem exact_test (B : Frame n) : Pass univ (net B) ↔ Local B :=
  ⟨fun ⟨_,r⟩ => demanded r,accept_local⟩

theorem criterion (a : Spare B) : Pass univ (net B) ↔ Compatible B :=
  ⟨required,accepted a⟩

end Rainbow.Ports
