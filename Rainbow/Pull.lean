import Rainbow.BudgetTest
import Rainbow.Marked
namespace Rainbow.Ports
open Finset
open scoped Classical
variable {W V C : Type*} {X : Finset W} {G : W → W → Prop}
  {c : V → V → C}

theorem pull [Fintype V] (m : Gem.Marked c univ) (cp : Graph.Copy c X G) :
    Pass X G := by
  obtain ⟨f,i,h⟩ := cp
  let a (x y : W) := c (f x) (f y)
  obtain ⟨R,r⟩ := Gem.marked_map (h:=a) m f (fun _ _ => mem_univ _) i
    (fun _ _ _ _ => rfl)
  refine ⟨R,?_⟩
  intro T sub pos E edges
  obtain ⟨P,Q,p,q,total,w⟩ := r T sub pos
  let g (e : W × W) := a e.1 e.2
  have good : Set.InjOn g ↑E := by
    rintro ⟨x,y⟩ u ⟨z,v⟩ l eq
    obtain ⟨hx,hy,e⟩ := edges.2 x y u
    obtain ⟨hz,hv,s⟩ := edges.2 z v l
    rcases h x (sub hx) y (sub hy) e z (sub hz) v (sub hv) s eq with j|⟨rfl,rfl⟩
    · exact Prod.ext j.1 j.2
    exact (edges.1 x y u l).elim
  have each (x y : W) (e : (x,y) ∈ E) := w x (edges.2 _ _ e).1 y (edges.2 _ _ e).2.1
    (show x ≠ y by intro l;subst y;exact edges.1 _ _ e e)
  have left : (E \ inner R E).card ≤ P.card := by
    refine card_le_card_of_injOn g ?_ (good.mono (coe_subset.mpr sdiff_subset))
    rintro ⟨x,y⟩ e
    obtain ⟨l,bad⟩ := mem_sdiff.mp e
    exact (each _ _ l).2 (fun u => bad (mem_filter.mpr ⟨l,u⟩))
  have right : (inner R E).card ≤ Q.card := by
    refine card_le_card_of_injOn g ?_ (good.mono (coe_subset.mpr (filter_subset _ _)))
    rintro ⟨x,y⟩ e
    obtain ⟨l,ok⟩ := mem_filter.mp e
    exact (each _ _ l).1 ok
  have all : E.card ≤ (P ∪ Q).card := by
    refine card_le_card_of_injOn g ?_ good
    rintro ⟨x,y⟩ e
    by_cases k : R x ∧ R y
    · exact mem_union_right _ ((each _ _ e).1 k)
    exact mem_union_left _ ((each _ _ e).2 k)
  have part := card_sdiff_add_card_eq_card (show inner R E ⊆ E from filter_subset _ _)
  exact ⟨by omega,right.trans q,by omega⟩

end Rainbow.Ports
