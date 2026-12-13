import Rainbow.Blocks
import Rainbow.Paths
namespace Rainbow.Ports
open Finset
open scoped Classical

variable {W : Type*} {G : W → W → Prop} {X : Finset W}

/-- The open packing feedback test, with the single edge budget across all components. -/
def Test [DecidableEq W] (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ Q ⊆ X, ¬ Graph.HasCycle G (X \ Q) ∧
    (∀ x ∈ X, ∀ y ∈ Q, ∀ z ∈ Q, G x y → G x z → y = z) ∧
    ∀ x ∈ Q, ∀ y ∈ Q, G x y → ∀ z ∈ Q, ∀ w ∈ Q, G z w →
      (x=z ∧ y=w) ∨ (x=w ∧ y=z)

def Three [DecidableEq W] (X : Finset W) (G : W → W → Prop) :=
  Test X G ∧ Capacity X G ∧ Sparse X G

/-- A stronger witnessed form convenient for adding trees. -/
def Quiet (G : W → W → Prop) (P : W → Prop) (F : W → W → Prop) (r : W → ℕ) :=
  Ranked F r ∧ (∀ x y, ¬ P x → ¬ P y → G x y → F x y) ∧
  (∀ x y, P x → P y → ¬ G x y) ∧
  ∀ x y z, P y → P z → G x y → G x z → y = z

theorem Quiet.test [DecidableEq W] {P : W → Prop} {F : W → W → Prop} {r : W → ℕ}
    (q : Quiet G P F r) (X : Finset W) : Test X G := by
  refine ⟨X.filter P,filter_subset _ _,q.1.acyclic ?_,?_,?_⟩
  · intro x hx y hy
    exact q.2.1 x y (fun k => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,k⟩))
      (fun k => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,k⟩))
  · intro x _ y hy z hz
    exact q.2.2.2 x y z (mem_filter.mp hy).2 (mem_filter.mp hz).2
  intro x hx y hy e
  exact (q.2.2.1 x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 e).elim

/-- An ordered forest plus a matching, together with a quiet feedback set. -/
def Witness (G : W → W → Prop) : Prop :=
  (∃ F M r R, Split G F M r R) ∧ ∃ P F r, Quiet G P F r

theorem Witness.passes [DecidableEq W] (w : Witness G) (X : Finset W) : Three X G := by
  obtain ⟨⟨_,_,_,_,s⟩,_,_,_,q⟩ := w
  exact ⟨q.test X,s.capacity X,s.sparse X⟩

variable {n : ℕ} {B : Frame n}

noncomputable def strip (a : Fin 4) : Fin 4 :=
  if a = 2 then 0 else if a = 0 then 1 else if a = 3 then 2 else 3

theorem witness (s : Spare B) : Witness (net B) := by
  have t : (∀ x y, strip x = strip y → x = y) ∧
      (∀ x y, x ≠ 1 → y ≠ 1 → diamond x y → steps (strip x).val (strip y).val) := by
    unfold diamond steps
    decide
  let p := fun _ : Fin n => strip
  have right (x y : Point n) (h : net B x y) (hy : y.2 = 1) :
      x.1 = y.1 ∧ x.2 ≠ 1 := by
    rcases h with ⟨e,ne,_⟩|j|j
    · exact ⟨e,fun g => ne (g.trans hy.symm)⟩
    · exact ((s _ _ j).2 hy).elim
    exact ((s _ _ j).1 hy).elim
  refine ⟨⟨_,_,_,_,cut B (fun _ => 0)⟩,
    fun x => x.2 = 1,track B p,level B p,track_rank B p (fun _ _ _ => t.1 _ _),?_,?_,?_⟩
  · rintro x y a b (⟨e,d⟩|j)
    · exact .inl ⟨e,t.2 _ _ a b d⟩
    exact .inr j
  · intro x y a b e
    exact (right _ _ e b).2 a
  intro x y z a b e d
  exact Prod.ext ((right _ _ e a).1.symm.trans (right _ _ d b).1) (a.trans b.symm)

theorem three (s : Spare B) : Three univ (net B) := (witness s).passes _

theorem triangle (B : Frame n) (i : Fin n) : Graph.HasCycle (net B) univ := by
  let a (j : ℕ) : Point n := (i,if j = 1 then 1 else if j = 2 then 2 else 0)
  have cases3 (j : ℕ) (hj : j < 3) : j=0 ∨ j=1 ∨ j=2 := by omega
  refine ⟨3,a,le_rfl,rfl,?_,?_⟩
  · intro x hx y hy eq
    have e := congrArg Prod.snd eq
    rcases cases3 x (mem_range.mp hx) with rfl|rfl|rfl <;>
      rcases cases3 y (mem_range.mp hy) with rfl|rfl|rfl <;>
        first | rfl | simp [a] at e
  intro j hj
  refine ⟨mem_univ _,.inl ⟨rfl,?_⟩⟩
  rcases cases3 _ hj with rfl|rfl|rfl <;> simp [a,diamond]

end Rainbow.Ports
