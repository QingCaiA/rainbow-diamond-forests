import Rainbow.Power
namespace Rainbow.Book
lemma parameters (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℕ, 1 ≤ t ∧ 64*k ≤ t^3 ∧ ((t*t^3 + 2*t^3:ℕ):ℝ) ≤ 12288*cubeScale k := by
  have ex : ∃ t : ℕ, 64*k ≤ t^3 :=
    ⟨64*k,by simpa using pow_le_pow_right₀ (by omega : 1 ≤ 64*k) (by decide : 1 ≤ 3)⟩
  let t := Nat.find ex
  have lo : 64*k ≤ t^3 := Nat.find_spec ex
  have ht : 2 ≤ t := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show t ≤ 1 by omega) 3
    rw [one_pow] at this
    omega
  have hprev : (t-1)^3 < 64*k := lt_of_not_ge (Nat.find_min ex (by change t-1 < t; omega))
  have up : t^3 ≤ 512*k := by
    have := Nat.pow_le_pow_left (show t ≤ 2*(t-1) by omega) 3
    rw [mul_pow] at this
    omega
  refine ⟨t,by omega,lo,?_⟩
  have cc : 0 ≤ cubeScale k := Real.rpow_nonneg (by positivity) _
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,cubeScale_pow]
  have sum : t*t^3+2*t^3 ≤ 3*t^4 := by
    linarith only [Nat.mul_le_mul_right (t^3) ht,Nat.zero_le (t^4)]
  exact_mod_cast show (t*t^3+2*t^3)^3 ≤ 12288^3*k^4 from calc
    _ ≤ (3*t^4)^3 := Nat.pow_le_pow_left sum _
    _ = 3^3*(t^3)^4 := by ring
    _ ≤ 3^3*(512*k)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = _ := by ring

end Rainbow.Book
