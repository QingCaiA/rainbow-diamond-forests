import Rainbow.Stars

namespace Rainbow.Ports
open Finset
open scoped Classical
variable {W V : Type*} {m : ℕ} {G F M : W → W → Prop} {r : W → ℕ} {R : W → Prop}

/-- Add any number of leaves and isolates. The new vertices have a birth order. -/
structure Fringe (W : Type*) (m : ℕ) where
  link : Fin m → W ⊕ Fin m → Prop
  one : ∀ i x y, link i x → link i y → x = y
  older : ∀ i j, link i (.inr j) → j.val < i.val

variable {A : Fringe W m}

noncomputable def base (G : W → W → Prop) : W ⊕ Fin m → W ⊕ Fin m → Prop :=
  Sum.elim (fun x => Sum.elim (G x) (fun _ => False)) (fun _ _ => False)

noncomputable def add (A : Fringe W m) (G : W → W → Prop) : W ⊕ Fin m → W ⊕ Fin m → Prop :=
  Sum.elim (fun x => Sum.elim (G x) (fun j => A.link j (.inl x)))
    (fun i => Sum.elim (fun y => A.link i (.inl y))
      (fun j => A.link i (.inr j) ∨ A.link j (.inr i)))

noncomputable def stamp (L : ℕ) (r : W → ℕ) : W ⊕ Fin m → ℕ :=
  Sum.elim r (fun i => L+1+i.val)

theorem raise_rank (A : Fringe W m) (h : Ranked F r) {L : ℕ} (b : ∀ x, r x ≤ L) :
    Ranked (add A F) (stamp L r) := by
  have step (i : Fin m) (y : W ⊕ Fin m) (e : Down (add A F) (stamp L r) (.inr i) y) :
      A.link i y := by
    cases y with
    | inl => exact e.1
    | inr j =>
      rcases e with ⟨u|v,d⟩
      · exact u
      have := A.older _ _ v
      change L+1+j.val < L+1+i.val at d
      omega
  have old (x : W) (j : Fin m) (e : Down (add A F) (stamp L r) (.inl x) (.inr j)) :
      False := by
    have y : L+1+j.val < r x := e.2
    have := b x
    omega
  constructor
  · rintro (x|i) (y|j) e
    · exact h.flip _ _ e
    · exact e
    · exact e
    exact Or.symm e
  · rintro (x|i) (y|j) e
    · exact h.diff _ _ e
    · change r x ≠ L+1+j.val
      have := b x
      omega
    · change L+1+i.val ≠ r y
      have := b y
      omega
    change L+1+i.val ≠ L+1+j.val
    rcases e with e|e <;> have := A.older _ _ e <;> omega
  rintro (x|i) y z e d
  · rcases y with y|j
    · rcases z with z|k
      · exact congrArg Sum.inl (h.single x y z ⟨e.1,e.2⟩ ⟨d.1,d.2⟩)
      exact (old _ _ d).elim
    exact (old _ _ e).elim
  exact A.one _ _ _ (step _ _ e) (step _ _ d)

theorem extend [Fintype W] (A : Fringe W m) (w : Witness G) : Witness (add A G) := by
  obtain ⟨⟨F,M,r,R,s⟩,P,D,t,q⟩ := w
  have bigger (a : W → ℕ) (x : W) : a x ≤ univ.sup a := le_sup (mem_univ x)
  constructor
  · refine ⟨add A F,base M,stamp (univ.sup r) r,Sum.elim R (fun _ => False),
      raise_rank A s.rank (bigger r),?_,?_,?_,?_⟩
    · rintro (x|i) (y|j) (z|k) e d <;> simp only [base,Sum.elim_inl,Sum.elim_inr] at e d
      all_goals first | contradiction | exact congrArg Sum.inl (s.one _ _ _ e d)
    · rintro (x|i) (y|j) e <;> simp only [base,Sum.elim_inl,Sum.elim_inr] at e
      all_goals first | contradiction | exact s.sym _ _ e
    · rintro (x|i) (y|j) e <;> simp only [base,Sum.elim_inl,Sum.elim_inr] at e
      all_goals first | contradiction | exact s.cross _ _ e
    rintro (x|i) (y|j) e
    · exact s.all _ _ e
    all_goals exact .inl e
  refine ⟨Sum.elim P (fun _ => False),add A D,stamp (univ.sup t) t,
    raise_rank A q.1 (bigger t),?_,?_,?_⟩
  · rintro (x|i) (y|j) a b e
    · exact q.2.1 _ _ a b e
    all_goals exact e
  · rintro (x|i) (y|j) a b e <;> simp only [Sum.elim_inl,Sum.elim_inr] at a b
    all_goals first | contradiction | exact q.2.2.1 _ _ a b e
  rintro (x|i) (y|j) (z|k) a b e d <;> simp only [Sum.elim_inl,Sum.elim_inr] at a b
  all_goals first | contradiction | exact congrArg Sum.inl (q.2.2.2 _ _ _ a b e d) | exact A.one _ _ _ e d

theorem pull_test [Fintype W] [Fintype V] {g : V → V → Prop} (p : Pass univ g)
    (f : W → V) (i : Function.Injective f) (sub : ∀ x y, G x y → g (f x) (f y)) :
    Pass univ G := by
  obtain ⟨R,r⟩ := p
  refine ⟨fun x => R (f x),?_⟩
  intro T _ pos E e
  let l (a : W × W) := (f a.1,f a.2)
  have inj : Function.Injective l := fun _ _ h =>
    Prod.ext (i (Prod.mk.inj h).1) (i (Prod.mk.inj h).2)
  have ok : Inside g (T.image f) (E.image l) := by
    constructor
    · intro x y a b
      obtain ⟨⟨s,t⟩,u,z⟩ := mem_image.mp a
      obtain ⟨⟨m',n⟩,v,k⟩ := mem_image.mp b
      have d : (s,t) = (n,m') := inj (z.trans (congrArg Prod.swap k).symm)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
      exact e.1 _ _ u v
    intro x y a
    obtain ⟨⟨s,t⟩,u,z⟩ := mem_image.mp a
    obtain ⟨d,h⟩ := Prod.mk.inj z
    subst x;subst y
    obtain ⟨b,c,j⟩ := e.2 _ _ u
    exact ⟨mem_image_of_mem _ b,mem_image_of_mem _ c,sub _ _ j⟩
  have h := r _ (subset_univ _) (pos.image f) _ ok
  have eq : inner R (E.image l) = (inner (fun x => R (f x)) E).image l := by
    unfold inner
    rw [filter_image]
  rw [eq,Gem.count_filter_map T f R i.injOn,card_image_of_injective _ i,
    card_image_of_injective _ inj,card_image_of_injective _ inj] at h
  exact h

theorem extend_cycle [Fintype W] (A : Fringe W m) (cy : Graph.HasCycle G univ) :
    Graph.HasCycle (add A G) univ := by
  obtain ⟨l,a,h,e,i,v⟩ := cy
  exact ⟨l,fun j => Sum.inl (a j),h,congrArg Sum.inl e,
    fun _ hx _ hy eq => i hx hy (Sum.inl.inj eq),fun j hj => ⟨mem_univ _,(v j hj).2⟩⟩

theorem grow [Fintype W] [DecidableEq W] (A : Fringe W m)
    (cy : Graph.HasCycle G univ) (w : Witness G) (bad : ¬ Pass univ G) :
    Failure univ (add A G) := by
  have neg : ¬ Pass univ (add A G) :=
    fun h => bad (pull_test h Sum.inl Sum.inl_injective (fun _ _ e => e))
  exact ⟨extend_cycle A cy,(extend A w).passes _,neg,rejected neg⟩

theorem decorated (n : ℕ) (A : Fringe (Point (n+3)) m) :
    Failure univ (add A (net (fan n))) :=
  grow A (triangle _ 0) (witness (fan_spare n)) (infinite_family n).2.2.2.2.1

end Rainbow.Ports
