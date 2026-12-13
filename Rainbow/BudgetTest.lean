import Rainbow.Graph
namespace Rainbow.Ports
open Finset
open scoped Classical
variable {W : Type*} {G : W → W → Prop} {X T U : Finset W}
  {E D : Finset (W × W)} {R : W → Prop}

/-- Edges are stored once. The orientation need not agree with any vertex order. -/
def Inside (G : W → W → Prop) (T : Finset W) (E : Finset (W × W)) : Prop :=
  Graph.Oriented E ∧ ∀ x y, (x,y) ∈ E → x ∈ T ∧ y ∈ T ∧ G x y

noncomputable def inner (R : W → Prop) (E : Finset (W × W)) :=
  E.filter fun e => R e.1 ∧ R e.2

/-- With m vertices, r marked, e edges and u marked-marked edges. -/
def Limits (m r e u : ℕ) : Prop :=
  e ≤ m + u ∧ u ≤ r - 1 ∧ e + r + 1 ≤ 2*m

def Valid (X : Finset W) (G : W → W → Prop) (R : W → Prop) : Prop :=
  ∀ T ⊆ X, T.Nonempty → ∀ E, Inside G T E →
    Limits T.card (T.filter R).card E.card (inner R E).card

def Pass (X : Finset W) (G : W → W → Prop) : Prop := ∃ R, Valid X G R

def Sparse (X : Finset W) (G : W → W → Prop) : Prop :=
  ∀ T ⊆ X, T.Nonempty → ∀ E, Inside G T E → E.card + 1 ≤ T.card + T.card/2

theorem sparse (p : Pass X G) : Sparse X G := by
  obtain ⟨R,h⟩ := p
  intro T st pos E edges
  obtain ⟨a,b,c⟩ := h T st pos E edges
  have t := card_pos.mpr pos
  by_cases z : (T.filter R).card = 0
  · have cap := h T st pos E edges
    have empty : inner R E = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro ⟨x,y⟩ he
      obtain ⟨e,k,_⟩ := mem_filter.mp he
      exact (not_mem_empty x) (card_eq_zero.mp z ▸
        (show x ∈ T.filter R from mem_filter.mpr ⟨(edges.2 _ _ e).1,k⟩))
    rw [empty,card_empty] at a
    by_cases two : 2 ≤ T.card
    · omega
    have no : E = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      rintro ⟨x,y⟩ e
      obtain ⟨a',b',_⟩ := edges.2 _ _ e
      have eq := card_le_one.mp (show T.card ≤ 1 by omega) _ a' _ b'
      subst y
      exact edges.1 _ _ e e
    rw [no,card_empty];omega
  omega

/-- A tight even subgraph. Extra target edges are immaterial. -/
structure Full (X : Finset W) (G : W → W → Prop) (T : Finset W)
    (E : Finset (W × W)) (s : ℕ) : Prop where
  sub : T ⊆ X
  many : 2 ≤ s
  size : T.card = 2*s
  edges : Inside G T E
  count : E.card + 1 = 3*s

variable {s t : ℕ}

lemma Full.pos (h : Full X G T E s) : T.Nonempty := by
  have := h.many
  rw [← card_pos,h.size]
  omega

lemma Full.tight (h : Full X G T E s) (r : Valid X G R) :
    (T.filter R).card = s ∧ (inner R E).card + 1 = s := by
  obtain ⟨a,b,c⟩ := r T h.sub h.pos E h.edges
  have := h.many
  have := h.size
  have := h.count
  omega

lemma Inside.mono (h : Inside G T E) (sub : T ⊆ U) : Inside G U E :=
  ⟨h.1,fun i j e => ⟨sub (h.2 i j e).1,sub (h.2 i j e).2.1,(h.2 i j e).2.2⟩⟩

/-- Any edge between two disjoint tight subgraphs must join their marked halves. -/
theorem bridge [DecidableEq W] (r : Valid X G R)
    (a : Full X G T E s) (b : Full X G U D t)
    (dis : Disjoint T U) {x y : W} (hx : x ∈ T) (hy : y ∈ U) (xy : G x y) :
    R x ∧ R y := by
  have apart := disjoint_left.mp dis
  have e := a.edges
  have d := b.edges
  have sep : Disjoint E D := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ H K
    exact apart (e.2 i j H).1 (d.2 i j K).1
  have fresh : (x,y) ∉ E ∪ D := by
    intro h
    rcases mem_union.mp h with w|w
    · exact apart (e.2 _ _ w).2.1 hy
    exact apart hx (d.2 _ _ w).1
  have valid : Inside G (T ∪ U) (insert (x,y) (E ∪ D)) := by
    constructor
    · intro i j p q
      simp only [mem_insert,mem_union,Prod.mk.injEq] at p q
      rcases p with ⟨rfl,rfl⟩|p|p
      · rcases q with ⟨rfl,_⟩|q|q
        · exact apart hx hy
        · exact apart (e.2 _ _ q).1 hy
        exact apart hx (d.2 _ _ q).2.1
      · rcases q with ⟨rfl,rfl⟩|q|q
        · exact apart (e.2 _ _ p).1 hy
        · exact e.1 i j p q
        exact apart (e.2 _ _ p).1 (d.2 _ _ q).2.1
      rcases q with ⟨rfl,rfl⟩|q|q
      · exact apart hx (d.2 _ _ p).2.1
      · exact apart (e.2 _ _ q).1 (d.2 _ _ p).2.1
      exact d.1 _ _ p q
    intro i j p
    rcases mem_insert.mp p with eq|w
    · cases Prod.mk.inj eq with
      | intro hi hj =>
        subst i; subst j
        exact ⟨mem_union_left _ hx,mem_union_right _ hy,xy⟩
    exact (mem_union.mp w).elim ((e.mono subset_union_left).2 _ _)
      ((d.mono subset_union_right).2 _ _)
  have cap := (r _ (union_subset a.sub b.sub) (a.pos.mono subset_union_left) _ valid).1
  by_contra bad
  have eq : inner R (insert (x,y) (E ∪ D)) = inner R E ∪ inner R D := by
    simp only [inner,filter_insert,if_neg bad,filter_union]
  rw [eq,card_insert_of_not_mem fresh,card_union_of_disjoint sep,
    card_union_of_disjoint dis] at cap
  have i := card_union_le (inner R E) (inner R D)
  have ca := a.count
  have cb := b.count
  have sa := a.size
  have sb := b.size
  have ia := (a.tight r).2
  have ib := (b.tight r).2
  omega

end Rainbow.Ports
