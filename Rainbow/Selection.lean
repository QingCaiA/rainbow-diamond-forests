import Rainbow.Checks
import Rainbow.Tight
namespace Rainbow.Ports
open Finset
variable {n : ℕ} {B : Frame n} {i : Fin n} {Q : Finset (Point n)}

def chosen (p : Fin n → Fin 4) (x : Point n) := x.2 = p x.1

def OnlyOne (G : Point n → Point n → Prop) (P : Point n → Prop) :=
  ∀ x y z w, P x → P y → P z → P w → G x y → G z w →
    (x=z ∧ y=w) ∨ (x=w ∧ y=z)

/-- Pick one spine vertex in each block. Every bridge uses either two picks or none,
and in the entire forest at most one bridge may use two picks. -/
def Plan (B : Frame n) : Prop :=
  ∃ p : Fin n → Fin 4, (∀ i, (p i).val < 2) ∧
    (∀ x y, join B x y → chosen p x → chosen p y) ∧ OnlyOne (join B) (chosen p)

lemma tri_hit (h : ¬ Graph.HasCycle (net B) (univ \ Q)) (i : Fin n)
    (u : (i,0) ∉ Q) (v : (i,1) ∉ Q) (a : Fin 4) (l : 2 ≤ a.val) : (i,a) ∈ Q := by
  by_contra out
  let f (j : ℕ) : Point n := (i,if j = 1 then 1 else if j = 2 then a else 0)
  have cases3 (j : ℕ) (hj : j < 3) : j=0 ∨ j=1 ∨ j=2 := by omega
  have ha : a ≠ 0 := by omega
  have hb : a ≠ 1 := by omega
  apply h
  refine ⟨3,f,le_rfl,rfl,?_,?_⟩
  · intro x hx y hy eq
    have e := congrArg Prod.snd eq
    rcases cases3 x (mem_range.mp hx) with rfl|rfl|rfl <;>
      rcases cases3 y (mem_range.mp hy) with rfl|rfl|rfl <;>
        first | rfl | simp [f,ha,hb,ha.symm,hb.symm] at e
  intro j hj
  refine ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,.inl ⟨rfl,?_⟩⟩ <;>
    rcases cases3 j hj with rfl|rfl|rfl <;> simp [f,diamond,u,v,out,ha,hb,hb.symm]

theorem plan_of_test (t : Test univ (net B)) : Plan B := by
  obtain ⟨Q,_,hit,op,one⟩ := t
  have some_spine (i : Fin n) : ∃ a : Fin 4, a.val < 2 ∧ (i,a) ∈ Q := by
    by_cases u : (i,0) ∈ Q
    · exact ⟨0,by decide,u⟩
    by_cases v : (i,1) ∈ Q
    · exact ⟨1,by decide,v⟩
    have e := op (i,0) (mem_univ _) _ (tri_hit hit _ u v 2 (by decide)) _
      (tri_hit hit _ u v 3 (by decide)) (.inl ⟨rfl,by simp [diamond]⟩)
      (.inl ⟨rfl,by simp [diamond]⟩)
    exact absurd (Prod.mk.inj e).2 (by decide)
  choose p hp q using some_spine
  have pick (x : Point n) (hx : chosen p x) : x ∈ Q := by
    have eq : x = (x.1,p x.1) := Prod.ext rfl hx
    exact eq.symm ▸ q x.1
  refine ⟨p,hp,?_,?_⟩
  · intro x y j cx
    unfold chosen
    by_contra out
    have d : net B y (y.1,p y.1) := .inl ⟨rfl,out,Or.inr (hp y.1)⟩
    have e := op y (mem_univ _) _ (pick _ cx) _ (q y.1) (.inr j.flip) d
    have v := congrArg Prod.fst e
    rcases j with j|j
    · exact (B.less _ _ j).ne (congrArg Fin.val v.symm)
    exact (B.less _ _ j).ne (congrArg Fin.val v)
  intro x y z w a b d e j k
  exact one _ (pick _ a) _ (pick _ b) (.inr j) _ (pick _ d) _ (pick _ e) (.inr k)

noncomputable def line (s a : Fin 4) : Fin 4 :=
  if a = 2 then 0 else if a = 3 then 2 else if a = s then 3 else 1

theorem test_of_plan (t : Plan B) : Test univ (net B) := by
  classical
  obtain ⟨p,h,lock,one⟩ := t
  let Q := univ.filter (chosen p)
  have mem (x : Point n) : x ∈ Q ↔ chosen p x := by simp [Q]
  have l : ∀ s : Fin 4, s.val < 2 →
      (∀ x y, line s x = line s y → x = y) ∧
      (∀ x y, x ≠ s → y ≠ s → diamond x y → steps (line s x).val (line s y).val) := by
    unfold diamond steps
    decide
  have local_or (x y) (hy : chosen p y) (g : net B x y) :
      (x.1 = y.1 ∧ ¬ chosen p x) ∨ (join B x y ∧ chosen p x) := by
    rcases g with ⟨e,d,_⟩|j
    · left
      refine ⟨e,fun hx => d (hx.trans ((congrArg p e).trans hy.symm))⟩
    exact .inr ⟨j,lock _ _ j.flip hy⟩
  have ext (x y) (a : chosen p x) (b : chosen p y) (e : net B x y) :=
    ((local_or x y b e).resolve_left fun d => d.2 a).1
  refine ⟨Q,subset_univ _,?_,?_,?_⟩
  · apply (track_rank B (fun i => line (p i)) (fun i _ _ => (l _ (h i)).1 _ _)).acyclic
    rintro x hx y hy (⟨e,d⟩|j)
    · have a : x.2 ≠ p x.1 := fun u => (mem_sdiff.mp hx).2 ((mem _).mpr u)
      have b : y.2 ≠ p y.1 := fun u => (mem_sdiff.mp hy).2 ((mem _).mpr u)
      left
      refine ⟨e,?_⟩
      rw [e] at a ⊢
      exact (l _ (h _)).2 _ _ a b d
    exact .inr j
  · intro x _ y hy z hz e d
    have a := (mem y).mp hy
    have b := (mem z).mp hz
    rcases local_or x y a e with ⟨u,v⟩|⟨u,v⟩ <;>
      rcases local_or x z b d with ⟨j,k⟩|⟨j,k⟩
    · have yz := u.symm.trans j
      exact Prod.ext yz (a.trans ((congrArg p yz).trans b.symm))
    · exact (v k).elim
    · exact (k v).elim
    rcases one x y x z v a v b u j with eq|eq
    · exact eq.2
    exact eq.2.trans eq.1
  intro x hx y hy a z hz w hw b
  have i := (mem x).mp hx
  have j := (mem y).mp hy
  have u := (mem z).mp hz
  have v := (mem w).mp hw
  exact one x y z w i j u v (ext _ _ i j a) (ext _ _ u v b)

theorem tests (B : Frame n) :
    (Three univ (net B) ↔ Plan B) ∧
    ((Three univ (net B) ∧ Pass univ (net B)) ↔ Plan B ∧ Local B) := by
  have s := cut B (fun _ => 0)
  have a : Three univ (net B) ↔ Plan B :=
    ⟨fun t => plan_of_test t.1,fun h => ⟨test_of_plan h,s.capacity _,s.sparse _⟩⟩
  exact ⟨a,and_congr a (exact_test B)⟩

end Rainbow.Ports
