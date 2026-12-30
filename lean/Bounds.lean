module

public import Window
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! The two possible launch times and the width of the transition. -/
namespace Window
open Filter Topology

theorem base_le (q N m : ℕ) (hq : 2 ≤ q) (hm : Nat.clog q N ≤ m) :
    Real.sqrt N ≤ (Real.sqrt q)^m := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [← pow_mul, mul_comm m, pow_mul, Real.sq_sqrt (by positivity)]
  exact_mod_cast (Nat.clog_le_iff_le_pow hq).mp hm

theorem from_increment (q N m k : ℕ) (hq : 2 ≤ q) (hm : Nat.clog q N ≤ m)
    (C : ℝ) (hc : 0 ≤ C) (err : ℕ → ℝ) (prob : |err m| ≤ 1)
    (inc : ∀ t, |(Real.sqrt q)^(t+2) * err (t+2) - (Real.sqrt q)^t * err t| ≤
      C * Real.sqrt N) :
    |err (m+2*k)| ≤ (1 + C*k) / (q:ℝ)^k := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have h := telescope (fun n => (Real.sqrt q)^n * err n) _ inc m k
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (Real.sqrt q)^(m+2*k)),
    abs_of_pos (by positivity : 0 < (Real.sqrt q)^m), pow_add, pow_mul,
    Real.sq_sqrt qp.le] at h
  apply (le_div_iff₀ (by positivity : 0 < (q:ℝ)^k)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Real.sqrt q)^m)
  nlinarith only [h, mul_le_mul_of_nonneg_left prob (by positivity : 0 ≤ (Real.sqrt q)^m),
    mul_le_mul_of_nonneg_left (base_le q N m hq hm) (by positivity : 0 ≤ C*k)]

end Window
