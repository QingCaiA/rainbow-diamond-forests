import Rainbow.Joint
import Rainbow.Pull
open Filter Finset
namespace Rainbow.Ports
variable {W : Type*} {G : W → W → Prop} {X : Finset W} {k n : ℕ}

def Matches (w : Fin k → ℕ) (c : Fin n → Fin n → Fin k) : Prop :=
  (∀ x y, c x y = c y x) ∧ ∀ i, mass c univ {i} = 2*w i

/-- The same meaning as the highest order in the private cycle problem. -/
def Top (X : Finset W) (G : W → W → Prop) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal X G k n} N ∧ a*scale k ≤ N ∧ (N:ℝ) ≤ b*scale k

def Below (X : Finset W) (G : W → W → Prop) : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal X G k n} N ∧ M*N < scale k

theorem simultaneous (hk : 4096 ≤ k) (hn : 49152*cubeScale k ≤ n)
    (w : Fin k → ℕ) (hw : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧ Gem.Marked c univ ∧
      ∀ (W : Type*) (X : Finset W) (G : W → W → Prop), Graph.Copy c X G → Pass X G := by
  obtain ⟨c,sc,m,h⟩ := Gem.universal_marked hk hn w hw
  exact ⟨c,⟨sc,m⟩,h,fun _ _ _ => pull h⟩

theorem bound (bad : ¬ Pass X G) (hk : 4096 ≤ k) :
    ∃ N : ℕ, IsLeast {n | Graph.Universal X G k n} N ∧ (N:ℝ) ≤ 49153*cubeScale k := by
  classical
  have up : Graph.Universal X G k ⌈49152*cubeScale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,⟨sc,m⟩,_,free⟩ := simultaneous (n:=n) hk
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,sc,m,fun cp => bad (free W X G cp)⟩
  have ex : ∃ N, Graph.Universal X G k N := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have big : 1 ≤ cubeScale k :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have hn : (Nat.find ex:ℝ) ≤ ↑⌈49152*cubeScale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have h' := Nat.ceil_lt_add_one (by positivity : 0 ≤ 49152*cubeScale k)
  linarith only [hn,h',big]

theorem below (bad : ¬ Pass X G) : Below X G := by
  intro M hm
  filter_upwards [eventually_ge_atTop 4096,grow_ratio (M*49153+1)] with k hk r
  obtain ⟨N,l,u⟩ := bound bad hk
  have pos : 0 < cubeScale k := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k)) _
  exact ⟨N,l,by linarith only [mul_le_mul_of_nonneg_left u hm,r,pos]⟩

theorem exclusive (low : Below X G) : ¬ Top X G := by
  rintro ⟨a,_,ha,_,b⟩
  obtain ⟨k,⟨N,l,z,_⟩,⟨P,t,d⟩⟩ := (b.and (low (1/a) (by positivity))).exists
  have := l.unique t
  subst P
  rw [one_div,inv_mul_lt_iff₀ ha] at d
  exact (not_lt_of_ge z d)

theorem necessary (high : Top X G) : Pass X G :=
  Classical.byContradiction fun bad => exclusive (below bad) high

end Rainbow.Ports
