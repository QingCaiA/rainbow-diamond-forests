import Rainbow.GemLower
import Rainbow.Orders

namespace Rainbow.Ports
open Finset Filter
open scoped Classical

/-- Uniformly over all finite target patterns carried by small types. -/
def All (k N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (W : Type) (X : Finset W) (G : W → W → Prop), Graph.Copy c X G → Pass X G

theorem gem_fails : ¬ Pass univ (Gem.square 5) := by
  let E : Finset (Fin 5 × Fin 5) := {(0,1),(1,2),(2,3),(3,4),(0,2),(1,3),(2,4)}
  have ori : Graph.Oriented E := by unfold Graph.Oriented; decide
  have e : ∀ i j, (i,j) ∈ E → i ∈ univ ∧ j ∈ univ ∧ Gem.square 5 i j := by
    unfold Gem.square
    decide
  intro hit
  have b := sparse hit univ Subset.rfl univ_nonempty E ⟨ori,e⟩
  rw [show E.card = 7 by decide,card_univ,Fintype.card_fin] at b
  omega

/-- The order of enforcing the stronger test on all rainbow graphs at once. -/
theorem sharp :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ, IsLeast {n | All k n} N ∧
      cubeScale k / L < N ∧ (N:ℝ) ≤ 49153*cubeScale k := by
  obtain ⟨L,hL,h⟩ := Gem.gem_witness
  refine ⟨L,hL,?_⟩
  filter_upwards [h,eventually_ge_atTop 4096] with k hl hk
  have up : All k ⌈49152*cubeScale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,m,_,t⟩ := simultaneous (n:=n) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,m,t⟩
  have ex : ∃ N, All k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_,?_⟩
  · have pos : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
    apply (Nat.floor_lt (by positivity)).mp
    by_contra! low
    obtain ⟨w,ws,_,hit⟩ := hl
    obtain ⟨c,m,ok⟩ := Nat.find_spec ex _ low w ws
    exact gem_fails (ok _ _ _ (hit c m))
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈49152*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 49152*cubeScale k)
  linarith only [hn,h',big]

end Rainbow.Ports
