import Rainbow.Budget
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Filter
namespace Rainbow
noncomputable def cubeScale (k : ℕ) : ℝ := (k : ℝ) ^ ((4 : ℝ) / 3)

theorem cubeScale_pow (k : ℕ) : (cubeScale k)^3 = (k : ℝ)^4 := by
  unfold cubeScale
  rw [← Real.rpow_mul_natCast (by positivity)]
  rw [show (4 : ℝ)/3 * (↑(3 : ℕ) : ℝ) = (↑(4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem grow_ratio (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, M*cubeScale k ≤ scale k := by
  have large : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratio : Tendsto (fun k : ℕ => (k:ℝ)/(Real.log k)^3) atTop atTop := by
    refine ((Real.tendsto_exp_div_pow_atTop 3).comp large).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply,Real.exp_log (Nat.cast_pos.mpr hk)]
  filter_upwards [large.eventually (eventually_gt_atTop 0),
    ratio.eventually (eventually_ge_atTop (M^6))] with k hl hm
  apply Real.le_sqrt_of_sq_le
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  calc
    _ = M^6*((cubeScale k)^3)^2 := by ring
    _ ≤ ((k:ℝ)/(Real.log k)^3)*((cubeScale k)^3)^2 :=
      mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by rw [cubeScale_pow]; ring

end Rainbow
