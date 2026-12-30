module

public import Bounds
public import Walk
public import Parity
public import Spectrum
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Expansion of the endpoint law. The point coefficient vanishes on
both exceptional eigenspaces because the reference law agrees there. -/
noncomputable section
namespace Window
open Finset

def multiplier (q x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2*q*x/(q+1)
  | n+2 => 2*x*multiplier q x (n+1) - multiplier q x n

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

theorem walk_trivial (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    {f : V → ℝ} (s : ℝ) (hs : s^2 = 1) (he : Eig G (s*((q:ℝ)+1)) f)
    (t : ℕ) (v : V) : walk G q t v f = s^t * f v := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  induction t using Nat.twoStepInduction generalizing v with
  | zero => simp [walk_zero]
  | one =>
    rw [walk_one, he, pow_one, div_eq_iff (by positivity : (q:ℝ)+1 ≠ 0)]
    ring
  | more n ih jh =>
    apply mul_left_cancel₀ qp.ne'
    rw [walk_step G q hq reg, ih]
    simp only [jh, ← mul_sum, he v, pow_add s n 2, hs, pow_succ]
    linear_combination (s^n * ((q:ℝ)+1) * f v) * hs

theorem walk_multiplier (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    {f : V → ℝ} (x : ℝ) (he : Eig G (2 * Real.sqrt q * x) f)
    (t : ℕ) (v : V) :
    (Real.sqrt q)^t * walk G q t v f = f v * multiplier q x t := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ q by positivity)
  induction t using Nat.twoStepInduction generalizing v with
  | zero => simp [walk_zero, multiplier]
  | one =>
    rw [pow_one, walk_one, he, multiplier]
    field_simp
    linear_combination (x * f v) * sq
  | more n ih jh =>
    rw [pow_add, sq, mul_assoc, walk_step G q hq reg, mul_sub, ih, multiplier]
    have h : (Real.sqrt q)^(n+1) * ∑ w ∈ G.neighborFinset v, walk G q (n+1) w f =
        2 * Real.sqrt q * x * f v * multiplier q x (n+1) := by
      rw [mul_sum]
      simp only [jh, ← sum_mul, he v]
    rw [pow_succ] at h
    have rp : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
    apply mul_left_cancel₀ rp.ne'
    linear_combination h

private theorem centered_mode (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (v : V) (l : ℝ)
    (f : V → ℝ) (he : Eig G l f) (hn : f ≠ 0) :
    ∃ x a : ℝ, x^2 ≤ 1 ∧ a^2 ≤ (f v)^2 ∧ ∀ t,
      (Real.sqrt q)^t * (walk G q t v f - ref G t v f) = a * multiplier q x t := by
  by_cases hp : l = (q:ℝ)+1
  · subst l
    refine ⟨0, 0, by norm_num, by simpa using sq_nonneg (f v), ?_⟩
    intro t
    have h := walk_trivial G q hq reg (f := f) 1 (by norm_num) (by simpa using he) t v
    simp [h, ref_plus G q reg conn t v he]
  by_cases hm : l = -((q:ℝ)+1)
  · subst l
    refine ⟨0, 0, by norm_num, by simpa using sq_nonneg (f v), ?_⟩
    intro t
    have h := walk_trivial G q hq reg (f := f) (-1) (by norm_num) (by simpa using he) t v
    simp [h, ref_minus G q reg conn t v he]
  have rp : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  let x := l / (2 * Real.sqrt q)
  have hx : |x| ≤ 1 := by
    unfold x
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt q),
      div_le_one (by positivity : 0 < 2 * Real.sqrt q)]
    exact ram l (eig_hasEigenvalue G he hn) hp hm
  refine ⟨x, f v, ?_, le_rfl, ?_⟩
  · nlinarith [sq_abs x, abs_nonneg x]
  intro t
  rw [ref_other G q reg t v he hp hm, sub_zero]
  apply walk_multiplier G q hq reg
  rwa [show 2 * Real.sqrt q * x = l from mul_div_cancel₀ _ (by positivity)]

theorem vertex_expansion (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (v : V) :
    ∃ (x a : V → ℝ) (φ : V → V → ℝ) (z : V → ℕ → ℝ),
      (∀ i, x i ^ 2 ≤ 1) ∧ (∀ i, z i 0 = 1) ∧
      (∀ i, z i 1 = 2*(q:ℝ)*x i/((q:ℝ)+1)) ∧
      (∀ i t, z i (t+2) = 2*x i*z i (t+1) - z i t) ∧
      (∑ i, (a i)^2) ≤ 1 ∧
      (∀ f : V → ℝ, (∑ i, (coeff (φ i) f)^2) = ∑ u, (f u)^2) ∧
      (∀ t (f : V → ℝ), (Real.sqrt q)^t * (walk G q t v f - ref G t v f) =
        ∑ i, a i * coeff (φ i) f * z i t) := by
  obtain ⟨l, φ, he, hn, hp, hc, hf⟩ := basis_exists G
  choose x a hx ha hm using
    fun i => centered_mode G q hq reg conn ram v (l i) (φ i) (he i) (hn i)
  refine ⟨x, a, φ, fun i => multiplier q (x i), hx, fun i => ?_, fun i => ?_,
    fun i t => ?_, (sum_le_sum fun i _ => ha i).trans (hp v).le, hc, ?_⟩
  · simp only [multiplier]
  · simp only [multiplier]
  · simp only [multiplier]
  intro t f
  conv_lhs => rw [← hf f]
  simp only [map_sum, map_smul, smul_eq_mul, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  linear_combination coeff (φ i) f * hm i t

end Window
