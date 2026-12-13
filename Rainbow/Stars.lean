import Rainbow.Selection
import Rainbow.Orders

namespace Rainbow.Ports
open Finset
variable {n : ℕ}

def BadOrder {W : Type*} (X : Finset W) (G : W → W → Prop) :=
  (∀ k : ℕ, 4096 ≤ k → ∃ N : ℕ, IsLeast {m | Graph.Universal X G k m} N ∧
    (N:ℝ) ≤ 49153*cubeScale k) ∧ Below X G ∧ ¬ Top X G

theorem rejected {W : Type*} {X : Finset W} {G : W → W → Prop} (bad : ¬ Pass X G) :
    BadOrder X G := ⟨fun _ => bound bad,below bad,exclusive (below bad)⟩

def Failure {W : Type*} [DecidableEq W] (X : Finset W) (G : W → W → Prop) :=
  Graph.HasCycle G X ∧ Three X G ∧ ¬ Pass X G ∧ BadOrder X G

theorem classify {B : Frame n} (i : Fin n) :
    Failure univ (net B) ↔ Plan B ∧ ¬ Local B := by
  rw [← (tests B).1,← exact_test B]
  exact ⟨fun a => ⟨a.2.1,a.2.2.1⟩,fun ⟨h,u⟩ => ⟨triangle B i,h,u,rejected u⟩⟩

/-- The centre uses both pages as soon as there are at least two leaves. -/
noncomputable def fan (n : ℕ) : Frame (n+3) where
  exit := fun _ => 0
  joins := fun x y => x.1 ≠ 0 ∧ x.2 = 0 ∧
    y = (0,if x.1.val = 1 then 2 else 3)
  less := by
    rintro x y ⟨e,_,rfl⟩
    change 0 < x.1.val
    exact Nat.pos_of_ne_zero (fun h => e (Fin.ext h))
  port := fun _ _ a => a.2.1
  unique := fun _ _ _ l r => l.2.2.trans r.2.2.symm

lemma fan_spare (n : ℕ) : Spare (fan n) := by
  rintro x y ⟨_,a,rfl⟩
  simp only [a]
  split <;> decide

lemma fan_conflict (n : ℕ) : ¬ Compatible (fan n) := by
  intro h
  apply h 0
  exact ⟨⟨(1,0),.inr ⟨by simp,rfl,rfl⟩⟩,⟨(2,0),.inr ⟨by intro z; have h := congrArg Fin.val z; change 2 = 0 at h; omega,rfl,rfl⟩⟩⟩

theorem fan_connected (n : ℕ) : Graph.Connected (net (fan n)) univ := by
  refine ⟨univ_nonempty,?_⟩
  intro T proper pos
  by_contra! no
  have close (x y : Point (n+3)) (e : net (fan n) x y) : x ∈ T ↔ y ∈ T := by
    constructor
    · intro hx
      by_contra hy
      exact no y (mem_univ _) hy x hx e.flip
    intro hy
    by_contra hx
    exact no x (mem_univ _) hx y hy e
  have same (i : Fin (n+3)) (a : Fin 4) : (i,a) ∈ T ↔ (i,0) ∈ T := by
    by_cases eq : a = 0
    · rw [eq]
    exact close _ _ (.inl ⟨rfl,eq,Or.inr (by simp)⟩)
  have all (x : Point (n+3)) : x ∈ T ↔ (0,0) ∈ T := by
    apply (same x.1 x.2).trans
    by_cases eq : x.1 = 0
    · rw [eq]
    exact (close (x.1,0) (0,if x.1.val = 1 then 2 else 3)
      (.inr (.inl ⟨eq,rfl,rfl⟩))).trans (same _ _)
  obtain ⟨x,hx⟩ := pos
  exact proper.2 fun y _ => (all y).mpr ((all x).mp hx)

theorem infinite_family (n : ℕ) :
    Fintype.card (Point (n+3)) = 4*(n+3) ∧ Graph.Connected (net (fan n)) univ ∧
    Failure univ (net (fan n)) := by
  have bad : ¬ Pass univ (net (fan n)) := fun p => fan_conflict n (required p)
  exact ⟨by simp [Point,mul_comm],fan_connected n,triangle _ 0,three (fan_spare n),
    bad,rejected bad⟩

theorem twelve : Failure univ (net (fan 0)) := (infinite_family 0).2.2

end Rainbow.Ports
