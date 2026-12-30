module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Bounded total variation window: the scalar spectral argument.
The input is the finite expansion of a centered event probability.
Vertex.lean constructs this expansion and Mixing.lean applies it to events.
-/
namespace Window
open Finset

def energy (x a b : ℝ) := a^2 + b^2 - 2*x*a*b

theorem initial (q x : ℝ) (hq : 0 < q) :
    energy x 1 (2*q*x/(q+1)) ≤ 1 := by
  have h : 0 < q+1 := by positivity
  have he : energy x 1 (2*q*x/(q+1)) = 1 - 4*q*x^2/(q+1)^2 := by
    unfold energy
    field_simp
    ring
  rw [he]
  exact sub_le_self _ (by positivity)

theorem conserve (x : ℝ) (z : ℕ → ℝ)
    (step : ∀ n, z (n+2) = 2*x*z (n+1) - z n) (n : ℕ) :
    energy x (z n) (z (n+1)) = energy x (z 0) (z 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change energy x (z (n+1)) (z (n+2)) = _
    rw [step, ← ih]
    unfold energy
    ring

theorem diff (x : ℝ) (hx : x^2 ≤ 1) (z : ℕ → ℝ)
    (start : energy x (z 0) (z 1) ≤ 1)
    (step : ∀ n, z (n+2) = 2*x*z (n+1) - z n) (n : ℕ) :
    |z (n+2) - z n| ≤ 2 := by
  have h := (conserve x z step n).le.trans start
  unfold energy at h
  have hsq : (z (n+2) - z n)^2 ≤ 4 := by
    rw [step]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (z (n+1)))]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (z (n+2)-z n + 2), sq_nonneg (z (n+2)-z n - 2)]

variable {ι : Type*} [Fintype ι]

theorem two_steps (x a b : ι → ℝ) (z : ι → ℕ → ℝ)
    (hx : ∀ i, x i ^ 2 ≤ 1)
    (start : ∀ i, energy (x i) (z i 0) (z i 1) ≤ 1)
    (step : ∀ i n, z i (n+2) = 2*x i*z i (n+1) - z i n)
    (ha : ∑ i, (a i)^2 ≤ 1) (N : ℝ) (hN : 0 ≤ N)
    (hb : ∑ i, (b i)^2 ≤ N/4) (n : ℕ) :
    |(∑ i, a i * b i * z i (n+2)) - (∑ i, a i * b i * z i n)| ≤ Real.sqrt N := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => |a i|) (fun i => |b i|)
  simp only [sq_abs] at cs
  have hs : (∑ i, |a i| * |b i|)^2 ≤ N/4 := by
    apply cs.trans
    exact (mul_le_mul ha hb (by positivity) (by norm_num)).trans (by simp)
  rw [← Finset.sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, |a i| * |b i| * 2 := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (diff _ (hx i) _ (start i) (step i) n) (by positivity)
    _ ≤ Real.sqrt N := by
      rw [← sum_mul]
      nlinarith only [hs, Real.sq_sqrt hN, Real.sqrt_nonneg N,
        sq_nonneg ((∑ i, |a i| * |b i|) * 2 - Real.sqrt N)]

theorem telescope (f : ℕ → ℝ) (C : ℝ) (h : ∀ t, |f (t+2) - f t| ≤ C) (m k : ℕ) :
    |f (m+2*k)| ≤ |f m| + k*C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
    have e := abs_add_le (f (m+2*k+2) - f (m+2*k)) (f (m+2*k))
    rw [sub_add_cancel] at e
    linarith [h (m+2*k)]

/-- Rescaled centered event error grows additively with the excess time. -/
theorem window (x a b : ι → ℝ) (z : ι → ℕ → ℝ)
    (q r N : ℝ) (hq : 0 < q) (hr : 1 ≤ r) (hN : 0 ≤ N)
    (hx : ∀ i, x i ^ 2 ≤ 1)
    (z0 : ∀ i, z i 0 = 1) (z1 : ∀ i, z i 1 = 2*q*x i/(q+1))
    (step : ∀ i n, z i (n+2) = 2*x i*z i (n+1) - z i n)
    (ha : ∑ i, (a i)^2 ≤ 1) (hb : ∑ i, (b i)^2 ≤ N/4)
    (err : ℕ → ℝ) (prob : ∀ n, |err n| ≤ 1)
    (spectral : ∀ n, r^n * err n = ∑ i, a i * b i * z i n)
    (m k : ℕ) (base : Real.sqrt N ≤ r^m) :
    |err (m+2*k)| ≤ (1+k : ℝ) / r^(2*k) := by
  have rp : 0 < r := by linarith
  have hi (i : ι) : energy (x i) (z i 0) (z i 1) ≤ 1 := by
    rw [z0,z1]
    exact initial q _ hq
  have bound (n : ℕ) : |r^(n+2)*err (n+2) - r^n*err n| ≤ Real.sqrt N := by
    rw [spectral,spectral]
    exact two_steps x a b z hx hi step ha N hN hb n
  have u := telescope (fun n => r^n * err n) (Real.sqrt N) bound m k
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < r^(m+2*k)),
      abs_of_pos (by positivity : 0 < r^m), pow_add] at u
  apply (le_div_iff₀ (by positivity : 0 < r^(2*k))).mpr
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^m)
  nlinarith only [u, mul_le_mul_of_nonneg_left (prob m) (by positivity : 0 ≤ r^m),
    mul_le_mul_of_nonneg_left base (by positivity : (0:ℝ) ≤ k)]

end Window
