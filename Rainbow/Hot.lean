import Rainbow.Square
import Rainbow.Relaxed
import Rainbow.Packing
import Mathlib.Tactic.FinCases

/-! Many disjoint colour pairs on a spine constrain both ends of a page. -/
open Finset
namespace Rainbow.Gem
open Book

variable {V C : Type*} {c : V → V → C} {x y z w u t : V}

private noncomputable def arcs : Fin 7 → Fin 5 × Fin 5 :=
  [(2,0),(0,1),(2,1),(2,3),(1,3),(2,4),(3,4)].get

private lemma arcs_cover : ∀ i j, square 5 i j →
    ∃ t, arcs t = (i,j) ∨ arcs t = (j,i) := by
  unfold square
  decide

private lemma common : ∀ i j, i ≠ j → ∃ k, square 5 i k ∧ square 5 j k := by
  unfold square
  decide

/-- Apex a, path b-d-e-f. Distinct edge colours already force vertex injectivity. -/
theorem seven (sc : ∀ x y, c x y = c y x) {a b d e f : V}
    (h : [c a b,c b d,c a d,c a e,c d e,c a f,c e f].Nodup) :
    Graph.Copy c univ (square 5) := by
  let g : Fin 5 → V := [b,d,a,e,f].get
  let L := [c a b,c b d,c a d,c a e,c d e,c a f,c e f]
  have read (i : Fin 7) : c (g (arcs i).1) (g (arcs i).2) = L.get i := by
    fin_cases i <;> rfl
  have pick (i j : Fin 5) (edge : square 5 i j) :
      ∃ t : Fin 7, (arcs t = (i,j) ∨ arcs t = (j,i)) ∧ c (g i) (g j) = L.get t := by
    obtain ⟨t,p⟩ := arcs_cover i j edge
    refine ⟨t,p,?_⟩
    rw [← read]
    rcases p with e'|e' <;> rw [e']
    exact sc _ _
  have unique (i j : Fin 5) (e₁ : square 5 i j) (k l : Fin 5) (e₂ : square 5 k l)
      (eq : c (g i) (g j) = c (g k) (g l)) : (i=k ∧ j=l) ∨ (i=l ∧ j=k) := by
    obtain ⟨t,ht,r⟩ := pick i j e₁
    obtain ⟨s,hs,p⟩ := pick k l e₂
    have ts : t = s := (List.nodup_iff_injective_get.mp h) (r.symm.trans (eq.trans p))
    subst s
    rcases ht with ht|ht <;> rcases hs with hs|hs <;>
      have e' := Prod.mk.inj (ht.symm.trans hs)
    · exact .inl e'
    · exact .inr e'
    · exact .inr e'.symm
    · exact .inl e'.symm
  refine ⟨g,?_,fun i _ j _ a' k _ l _ b' => unique i j a' k l b'⟩
  intro i _ j _ eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨k,e₁,e₂⟩ := common i j ne
  exact (unique i k e₁ j k e₂ (by rw [eq])).elim (fun e' => ne e'.1)
    (fun e' => e₁.1 e'.1)

private lemma page_rev (sc : ∀ x y, c x y = c y x) (h : Page c x y z) :
    Page c y x z :=
  ⟨h.yv,h.xv,h.diff.symm,by rw [sc y x]; exact h.right,by rw [sc y x]; exact h.left⟩

variable [DecidableEq C]

private lemma pack_rev (sc : ∀ x y, c x y = c y x) (p : Pack c x y 12) :
    Pack c y x 12 := by
  obtain ⟨f,h,d⟩ := p
  refine ⟨f,fun i => page_rev sc (h i),fun i j ne => ?_⟩
  have e (a : V) : inks c y x a = inks c x y a := by simp [inks,Finset.pair_comm]
  rw [e,e]
  exact d i j ne

/-- A bounded forbidden palette misses some page of a large packing. -/
lemma fresh (p : Pack c x y 12) (F : Finset C) (hF : F.card < 12) :
    ∃ v, Page c x y v ∧ c x v ∉ F ∧ c y v ∉ F := by
  obtain ⟨f,h,d⟩ := p
  by_contra! no
  have one (i : Fin 12) : ∃ j ∈ F, j ∈ inks c x y (f i) := by
    by_cases u : c x (f i) ∈ F
    · exact ⟨_,u,by simp [inks]⟩
    exact ⟨_,no _ (h i) u,by simp [inks]⟩
  choose r hr using one
  have b : (univ : Finset (Fin 12)).card ≤ F.card := by
    apply card_le_card_of_injOn r (fun i _ => (hr i).1)
    intro i _ j _ eq
    by_contra ne
    exact disjoint_left.mp (d i j ne) (hr i).2 (eq.symm ▸ (hr j).2)
  simp at b
  omega

private lemma bend (sc : ∀ x y, c x y = c y x) (p : Pack c x y 12)
    (h : Page c x y z) (g : Page c x y w)
    (a : c x z ≠ c x w) (b : c y z ≠ c x w)
    (j : c z w ≠ c x y) (e : c z w ≠ c x z)
    (f : c z w ≠ c x w) (k : c z w ≠ c y z) :
    Graph.Copy c univ (square 5) := by
  let F := [c x z,c y z,c x w,c z w].toFinset
  obtain ⟨u,r,s,t'⟩ := fresh p F ((List.toFinset_card_le _).trans_lt (by simp))
  simp [F] at s t'
  apply seven sc (a := x) (b := u) (d := y) (e := z) (f := w)
  rw [sc u y]
  simp [r.diff,r.left,r.right,s.1,s.2.1,s.2.2.1,s.2.2.2,t'.1,t'.2.1,t'.2.2.1,t'.2.2.2,
    h.left.symm,h.right.symm,g.left.symm,j.symm,h.diff,a,e.symm,b,k.symm,f.symm]

private lemma detour (sc : ∀ x y, c x y = c y x)
    (bad : ¬ Graph.Copy c univ (square 5)) (p : Pack c x y 12)
    (h : Page c x y z) (g : Page c x y w)
    (a : c x z ≠ c x w) (b : c y z ≠ c x w) (d : c x z ≠ c y w)
    (l : c y z ≠ c y w) (j : c z w ≠ c x y) : c z w = c x z ∨ c z w = c x w := by
  by_contra! u'
  by_cases k : c z w = c y z
  · have e : c w z ≠ c y w := by
      intro eq
      exact l (k.symm.trans ((sc z w).trans eq))
    exact bad (bend sc p g h a.symm d.symm
      (by rw [sc w z];exact j) (by rw [sc w z]; exact u'.2)
      (by rw [sc w z];exact u'.1) e)
  exact bad (bend sc p h g a b j u'.1 u'.2 k)

/-- Two colour-disjoint pages on a rich spine have their joining edge in its colour. -/
theorem join_colour (sc : ∀ x y, c x y = c y x)
    (bad : ¬ Graph.Copy c univ (square 5)) (p : Pack c x y 12)
    (h : Page c x y z) (g : Page c x y w)
    (a : c x z ≠ c x w) (b : c y z ≠ c x w) (d : c x z ≠ c y w)
    (l : c y z ≠ c y w) : c z w = c x y := by
  by_contra j
  have v := detour sc bad p h g a b d l j
  have u' := detour sc bad (pack_rev sc p) (page_rev sc h) (page_rev sc g)
    l d b a (by rw [sc y x];exact j)
  rcases v with v|v <;> rcases u' with u'|u' <;> have e := v.symm.trans u'
  · exact h.diff e
  · exact d e
  · exact b e.symm
  · exact g.diff e

/-- Compare two rich spines through x having the same page z. -/
theorem compare_spines (sc : ∀ x y, c x y = c y x)
    (bad : ¬ Graph.Copy c univ (square 5))
    (p : Pack c x y 12) (h : Page c x y z)
    (r : Pack c x u 12) (g : Page c x u z) :
    c x u = c x y ∨ c x u = c y z := by
  by_contra! j
  let F := [c x z,c y z,c x u].toFinset
  obtain ⟨w,m,a,b⟩ := fresh p F ((List.toFinset_card_le _).trans_lt (by simp))
  simp [F] at a b
  have wz := join_colour sc bad p h m (Ne.symm a.1) (Ne.symm a.2.1) (Ne.symm b.1) (Ne.symm b.2.1)
  let G := [c x z,c u z,c x y,c y z,c x w,c y w].toFinset
  obtain ⟨t,n,d,e⟩ := fresh r G ((List.toFinset_card_le _).trans_lt (by simp))
  simp [G] at d e
  have tz := join_colour sc bad r g n (Ne.symm d.1) (Ne.symm d.2.1) (Ne.symm e.1) (Ne.symm e.2.1)
  apply bad
  apply seven sc (a := z) (b := t) (d := x) (e := w) (f := y)
  rw [tz,sc t x,sc z x,wz,sc z y,sc w y]
  simp [n.left.symm,g.left.symm,j.1,(Ne.symm a.2.2),j.2,(Ne.symm b.2.2),d.1,d.2.2.1,
    d.2.2.2.2.1,d.2.2.2.1,d.2.2.2.2.2,h.left,(Ne.symm a.1),h.diff,(Ne.symm b.1),
    m.left.symm,h.right.symm,m.right.symm,a.2.1,m.diff,(Ne.symm b.2.1)]

/-- A pair of colours per incident edge suffices for all exceptional pages. -/
theorem relaxed (sc : ∀ x y, c x y = c y x) (bad : ¬ Graph.Copy c univ (square 5))
    (S : Finset V) : Nonempty (Relaxed c S 25) := by
  classical
  have may (x z : V) : ∃ J : Finset C, J.card ≤ 2 ∧
      ∀ y, Pack c x y 12 → Page c x y z → c x y ∈ J := by
    by_cases h : ∃ y, Pack c x y 12 ∧ Page c x y z
    · obtain ⟨y,p,g⟩ := h
      refine ⟨{c x y,c y z},(card_insert_le _ _).trans (by simp),?_⟩
      intro u r m
      simpa only [mem_insert,mem_singleton] using compare_spines sc bad p g r m
    exact ⟨∅,by simp,fun y p g => (h ⟨y,p,g⟩).elim⟩
  choose J hJ using may
  have ex (x y : V) : ∃ L : Finset C, L.card ≤ 25 ∧
      ∀ z, x ≠ z → y ≠ z → c x z = c y z ∨ c x z ∈ L ∨ c y z ∈ L ∨
        (c x y ∈ J x z ∧ c x y ∈ J y z) := by
    by_cases p : Pack c x y 12
    · refine ⟨{c x y},by simp,?_⟩
      intro z xz yz
      by_contra! no
      have h : Page c x y z := ⟨xz,yz,no.1,mt mem_singleton.mpr no.2.1,
        mt mem_singleton.mpr no.2.2.1⟩
      apply no.2.2.2 ((hJ x z).2 y p h)
      rw [sc x y]
      exact (hJ y z).2 x (pack_rev sc p) (page_rev sc h)
    obtain ⟨L,d,g⟩ := transversal p
    refine ⟨insert (c x y) L,(card_insert_le _ _).trans (by omega),?_⟩
    intro z xz yz
    by_contra! no
    have e := no.2.2.1
    have a := no.2.1
    simp only [mem_insert,not_or] at a e
    exact (g z ⟨xz,yz,no.1,a.1,e.1⟩).elim a.2 e.2
  choose L hL using ex
  exact ⟨L,J,fun x _ y _ => (hL x y).1,fun x _ z _ => (hJ x z).1,
    fun x _ y _ z _ => (hL x y).2 z⟩

end Rainbow.Gem
