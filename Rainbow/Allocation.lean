import Rainbow.Grow

namespace Rainbow.Ports
open Finset
open scoped Classical
variable {W E : Type*} {a b : E → W} {S : Finset W}
    {G F M : W → W → Prop} {r : W → ℕ} {R : W → Prop}

/-- Packet and slot definitions from the earlier short-path theorem. -/
def Packets (S : Finset W) (G : W → W → Prop) (a b : E → W) :=
  ∃ H : E → W → W → Prop,
    (∀ i x y, H i x y → x ∈ S ∧ y ∈ S ∧ G x y) ∧
    (∀ i j x y, H i x y → H j x y ∨ H j y x → i = j) ∧
    ∀ i, a i ≠ b i ∧ (H i (a i) (b i) ∨
      ∃ z, a i ≠ z ∧ b i ≠ z ∧ H i (a i) z ∧ H i (b i) z)

def Slots (a b : E → W) :=
  ∃ (r : W → ℕ) (s : E → W ⊕ ℕ), Function.Injective s ∧
    ∀ i, s i = .inl (a i) ∨ s i = .inl (b i) ∨ s i = .inr (min (r (a i)) (r (b i)))

lemma reverse_order [Fintype W] (r : W → ℕ) :
    ∃ f : W → ℕ, Function.Injective f ∧ ∀ x y, r x < r y → f y < f x := by
  let e := Fintype.equivFin W
  let m := Fintype.card W
  let g (x) := r x * m + (e x).val
  have up (x y) (h : r x < r y) : g x < g y := by
    have w := Nat.mul_le_mul_right m h
    rw [Nat.succ_mul] at w
    have u : (e x).val < m := (e x).isLt
    unfold g
    omega
  have hi (x : W) : g x ≤ univ.sup g := le_sup (mem_univ x)
  refine ⟨fun x => univ.sup g - g x,?_,?_⟩
  · intro x y eq
    change univ.sup g - g x = univ.sup g - g y at eq
    have gg : g x = g y := by have := hi x;have := hi y;omega
    have z : r x = r y := by
      rcases lt_trichotomy (r x) (r y) with t|t|t
      · exact ((up x y t).ne gg).elim
      · exact t
      exact ((up y x t).ne gg.symm).elim
    unfold g at gg
    rw [z] at gg
    exact e.injective (Fin.ext (Nat.add_left_cancel gg))
  intro x y h
  change univ.sup g - g y < univ.sup g - g x
  have := up x y h
  have := hi y
  omega

theorem Split.slots [Fintype W] (t : Split G F M r R) (p : Packets S G a b) : Slots a b := by
  obtain ⟨H,edge,dis,w⟩ := p
  obtain ⟨f,inj,rev⟩ := reverse_order r
  let U (i : E) (x y : W) := H i x y ∨ H i y x
  let pays (i : E) : W ⊕ ℕ → Prop := Sum.elim
    (fun x => ∃ y, M x y ∧ U i x y)
    (fun m => ∃ x y, f x = m ∧ Down F r x y ∧ U i x y)
  have get (i : E) : ∃ u : W ⊕ ℕ, pays i u ∧
      (u = .inl (a i) ∨ u = .inl (b i) ∨ u = .inr (min (f (a i)) (f (b i)))) := by
    obtain ⟨ne,h|⟨z,_,_,v,q⟩⟩ := w i
    · rcases t.all _ _ (edge _ _ _ h).2.2 with l|l
      · rcases lt_or_gt_of_ne (t.rank.diff _ _ l) with k|k
        · exact ⟨.inr _,⟨b i,a i,rfl,⟨t.rank.flip _ _ l,k⟩,.inr h⟩,
            .inr (.inr (congrArg Sum.inr (min_eq_right (rev _ _ k).le).symm))⟩
        exact ⟨.inr _,⟨a i,b i,rfl,⟨l,k⟩,.inl h⟩,
          .inr (.inr (congrArg Sum.inr (min_eq_left (rev _ _ k).le).symm))⟩
      exact ⟨.inl (a i),⟨b i,l,.inl h⟩,.inl rfl⟩
    rcases t.all _ _ (edge _ _ _ v).2.2 with l|l
    · rcases t.all _ _ (edge _ _ _ q).2.2 with k|k
      · have lower (x y : W) (e : F x z) (j : F y z) (d : x ≠ y)
            (h : f x ≤ f y) : r z < r x := by
          rcases lt_or_gt_of_ne (t.rank.diff _ _ e) with o|o
          · have rxy : r y ≤ r x := le_of_not_gt (fun g => (not_lt_of_ge h) (rev _ _ g))
            exact (d (t.rank.single z _ _ ⟨t.rank.flip _ _ e,o⟩
              ⟨t.rank.flip _ _ j,rxy.trans_lt o⟩)).elim
          exact o
        rcases le_total (f (a i)) (f (b i)) with o|o
        · exact ⟨.inr _,⟨a i,z,rfl,⟨l,lower _ _ l k ne o⟩,.inl v⟩,
            .inr (.inr (congrArg Sum.inr (min_eq_left o).symm))⟩
        exact ⟨.inr _,⟨b i,z,rfl,⟨k,lower _ _ k l ne.symm o⟩,.inl q⟩,
          .inr (.inr (congrArg Sum.inr (min_eq_right o).symm))⟩
      exact ⟨.inl (b i),⟨z,k,.inl q⟩,.inr (.inl rfl)⟩
    exact ⟨.inl (a i),⟨z,l,.inl v⟩,.inl rfl⟩
  choose s h ok using get
  refine ⟨f,s,?_,ok⟩
  intro i j eq
  have both (x y) (a' : U i x y) (b' : U j x y) : i = j :=
    a'.elim (fun a => dis i j _ _ a b') (fun a => dis i j _ _ a b'.symm)
  have l := h i
  have k := h j
  rw [eq] at l
  cases v : s j with
  | inl x =>
    rw [v] at l k
    obtain ⟨y,u,p⟩ := l
    obtain ⟨z,d,q⟩ := k
    have := t.one _ _ _ u d
    subst z
    exact both _ _ p q
  | inr m =>
    rw [v] at l k
    obtain ⟨x,y,u,d,p⟩ := l
    obtain ⟨a',z,v',e,q⟩ := k
    have := inj (u.trans v'.symm)
    subst a'
    have := t.rank.single _ _ _ d e
    subst z
    exact both _ _ p q

theorem stronger (n : ℕ) {m : ℕ} (A : Fringe (Point (n+3)) m) {I : Type*}
    {a b : I → Point (n+3) ⊕ Fin m}
    (p : Packets univ (add A (net (fan n))) a b) : Slots a b := by
  obtain ⟨_,_,_,_,s⟩ := (extend A (witness (fan_spare n))).1
  exact s.slots p

end Rainbow.Ports
