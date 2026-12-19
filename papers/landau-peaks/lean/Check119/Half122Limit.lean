import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace Half122
open Filter Real Topology

theorem halfRatio : Tendsto (fun n : ℕ => ((n/2:ℕ):ℝ)/n) atTop (𝓝 (1/2)) := by
  have t : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun n : ℕ => (1:ℝ)/2-1/n) atTop (𝓝 (1/2)) by
      simpa using (tendsto_const_nhds (x:=(1:ℝ)/2)).sub t) tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h : (0:ℝ)<n := by exact_mod_cast hn
    have l : (n:ℝ)≤2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n≤2*(n/2)+1 by omega)
    field_simp
    linarith
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h : (0:ℝ)<n := by exact_mod_cast hn
  apply (div_le_div_iff₀ h (by norm_num)).mpr
  rw [one_mul]
  exact_mod_cast (show n/2*2≤n by omega)

theorem constant (g : ℕ → ℝ)
    (landau : Tendsto (fun n : ℕ => log (g n)/√((n:ℝ)*log n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => log (g (n/2))/√((n:ℝ)*log n)) atTop (𝓝 (1/√2)) := by
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with n hn
    omega
  have ln : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have l := (halfRatio.log (by norm_num)).div_atTop ln
  have r := (tendsto_const_nhds (x:=(1:ℝ))).add l
  have w := (landau.comp half).mul (halfRatio.mul r).sqrt
  rw [add_zero,mul_one,one_mul,Real.sqrt_div (by norm_num),sqrt_one] at w
  apply w.congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  have a : (1:ℝ)<((n/2:ℕ):ℝ) := by exact_mod_cast (show 1<n/2 by omega)
  have b : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have p := log_pos a
  have q := log_pos b
  have x : (0:ℝ)<((n/2:ℕ):ℝ) := by linarith
  have y : (0:ℝ)<n := by linarith
  simp only [Function.comp_apply,log_div x.ne' y.ne']
  rw [show (n/2:ℕ) / (n:ℝ) * (1+(log ((n/2:ℕ):ℝ)-log n)/log n) =
    (((n/2:ℕ):ℝ)*log ((n/2:ℕ):ℝ))/((n:ℝ)*log n) by field_simp;ring,
    Real.sqrt_div (by positivity)]
  field_simp
end Half122
