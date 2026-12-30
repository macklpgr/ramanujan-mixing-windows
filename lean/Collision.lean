module

public import EdgeWalk
public import Vertex

@[expose] public section

/-!
An exact collision criterion for a bounded vertex L² window.
All densities here use uniform measure on the full vertex set, including
on bipartite graphs. No collision upper bound is assumed in the estimates
for the change in the norm.
-/
noncomputable section
namespace Window
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Singleton masses of a linear functional on test functions. -/
def mass (L : (V → ℝ) →ₗ[ℝ] ℝ) (w : V) := L (ind {w})

theorem mass_eval (L : (V → ℝ) →ₗ[ℝ] ℝ) (f : V → ℝ) :
    ∑ w, mass L w * f w = L f := by
  have h : (∑ w, f w • ind {w}) = f := by
    funext u
    simp [ind]
  calc
    _ = L (∑ w, f w • ind {w}) := by
      simp only [map_sum, map_smul, mass, smul_eq_mul, mul_comm]
    _ = _ := by rw [h]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

open Classical in
/-- The reciprocal fraction of vertices on the allowed side. -/
def parityFactor : ℝ := if ∃ s, Signs G s then 2 else 1

/-- Probability that two independent trajectories from v have the same endpoint. -/
def collision (t : ℕ) (v : V) : ℝ := ∑ w, mass (walk G q t v) w ^ 2

/-- Count ordered trajectory pairs, allowing repetitions and distinct paths
to the same endpoint. -/
theorem collision_paths (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) :
    collision G q t v =
      ((vertexPaths G t v ×ˢ vertexPaths G t v).filter
        (fun p => (finalPair t p.2).2 = (finalPair t p.1).2)).card / (pathCount q t : ℝ)^2 := by
  rw [collision]
  simp only [sq]
  rw [mass_eval, walk_uniform G q reg]
  simp only [mass, walk_uniform G q reg, vertexPaths_card G q reg, ind, mem_singleton]
  rw [← sum_div, div_div, ← sum_product', sum_boole]

/-- L² norm of the difference of densities relative to full uniform measure. -/
def vertexL2 (t : ℕ) (v : V) : ℝ := Real.sqrt
  ((Fintype.card V:ℝ) * ∑ w, (mass (walk G q t v) w - mass (ref G t v) w)^2)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem weight_on_side (t : ℕ) (v w : V) (hw : color G w = (-1:ℝ)^t * color G v) :
    weight G t v w = parityFactor G := by
  by_cases hs : ∃ s, Signs G s
  · have hv : ((-1:ℝ)^t * color G v)^2 = 1 := by
      rw [mul_pow, (color_signs G hs).1, ← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    rw [weight, hw, ← sq, hv, parityFactor, ite_eq_left hs]
    norm_num
  · simp [weight, parityFactor, color_zero G hs, hs]

private theorem walk_weight (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) :
    walk G q t v (weight G t v) = parityFactor G := by
  have hp : (pathCount q t : ℝ) ≠ 0 := by
    have : 0 < q := by omega
    cases t <;> rw [pathCount] <;> positivity
  rw [walk_uniform G q reg]
  have hsum : (∑ p ∈ vertexPaths G t v, weight G t v (finalPair t p).2) =
      ∑ _p ∈ vertexPaths G t v, parityFactor G :=
    sum_congr rfl fun p h => weight_on_side G t v _ (vertexPaths_color G t v p h)
  rw [hsum, sum_const, nsmul_eq_mul, vertexPaths_card G q reg, mul_div_cancel_left₀ _ hp]

omit [DecidableEq V] in
private theorem ref_weight (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) :
    ref G t v (weight G t v) = parityFactor G := by
  have : Nonempty V := ⟨v⟩
  by_cases hs : ∃ s, Signs G s
  · rw [ref_side G q reg t v hs]
    have hp : ((side G t v).card:ℝ) ≠ 0 := by
      intro h
      have eq := side_card G q reg t v hs
      rw [h, mul_zero] at eq
      exact (by positivity : (Fintype.card V:ℝ) ≠ 0) eq.symm
    have hsum : (∑ w ∈ side G t v, weight G t v w) = ∑ _w ∈ side G t v, parityFactor G :=
      sum_congr rfl fun w hw => weight_on_side G t v w (mem_filter.mp hw).2
    rw [hsum, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hp]
  · rw [ref_uniform G t v hs, weight_sum G q reg, div_self (by positivity),
      parityFactor, ite_eq_right hs]

omit [DecidableRel G.Adj] in
private theorem reference_dot (t : ℕ) (v : V) (L : (V → ℝ) →ₗ[ℝ] ℝ) :
    (Fintype.card V:ℝ) * (∑ w, mass L w * mass (ref G t v) w) = L (weight G t v) := by
  have : Nonempty V := ⟨v⟩
  rw [mul_sum, ← mass_eval L]
  apply sum_congr rfl
  intro w _
  have h : mass (ref G t v) w = weight G t v w / (Fintype.card V:ℝ) := by
    simp [mass, ref_ind]
  rw [h, mul_left_comm, mul_div_cancel₀ _ (by positivity)]

/-- The parity correction is two on bipartite graphs, one otherwise. -/
theorem vertexL2_sq (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) :
    vertexL2 G q t v ^ 2 = (Fintype.card V:ℝ) * collision G q t v - parityFactor G := by
  rw [vertexL2, Real.sq_sqrt (by positivity)]
  have expand (w : V) :
      (mass (walk G q t v) w - mass (ref G t v) w)^2 =
        mass (walk G q t v) w ^ 2 -
        2 * (mass (walk G q t v) w * mass (ref G t v) w) +
        mass (ref G t v) w * mass (ref G t v) w := by ring
  simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [mul_add, mul_sub, mul_left_comm _ 2, reference_dot G t v (walk G q t v),
    reference_dot G t v (ref G t v), walk_weight G q hq reg, ref_weight G q reg, collision]
  ring

/-- A support bound forces early L² divergence without any spectral assumption. -/
theorem vertexL2_early (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) :
    (Fintype.card V:ℝ) / (((q:ℝ)+1)*q^t) - parityFactor G ≤ vertexL2 G q (t+1) v ^ 2 := by
  obtain ⟨S, hc, hS⟩ := walk_support G q hq reg t v
  have hsq : (∑ w, (ind S w)^2) = (S.card:ℝ) := by
    simp [ind, ite_pow]
  have cs := sum_mul_sq_le_sq_mul_sq univ (mass (walk G q (t+1) v)) (ind S)
  rw [mass_eval, hS, one_pow, hsq] at cs
  have hn : 0 ≤ collision G q (t+1) v := by unfold collision; positivity
  have hle : (S.card:ℝ) ≤ ((q:ℝ)+1)*q^t := by exact_mod_cast hc
  have hpos : 0 < q := by omega
  rw [vertexL2_sq G q hq reg]
  apply sub_le_sub _ le_rfl
  rw [div_le_iff₀ (by positivity), mul_assoc]
  exact le_mul_of_one_le_right (by positivity)
    (cs.trans (mul_le_mul_of_nonneg_left hle hn))

private def countNorm (f : V → ℝ) := Real.sqrt (∑ w, f w ^ 2)

omit [DecidableEq V] in
private theorem countNorm_sq (f : V → ℝ) : countNorm f ^ 2 = ∑ w, f w ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem mass_cs (L : (V → ℝ) →ₗ[ℝ] ℝ) (f : V → ℝ) :
    L f ≤ countNorm (mass L) * countNorm f := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (mass L) f
  rw [mass_eval, ← countNorm_sq, ← countNorm_sq, ← mul_pow] at cs
  exact le_of_sq_le_sq cs (by unfold countNorm; positivity)

private theorem mass_self (L : (V → ℝ) →ₗ[ℝ] ℝ) : L (mass L) = countNorm (mass L)^2 := by
  rw [← mass_eval, countNorm_sq]
  simp only [sq]

/-- Evaluate on the first mass vector and apply Cauchy--Schwarz to the second. -/
private theorem norm_diff_le (L M : (V → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) (hb : 0 ≤ b)
    (h : ∀ f, a * L f - b * M f ≤ 2 * countNorm f) :
    a * countNorm (mass L) - b * countNorm (mass M) ≤ 2 := by
  have hn : 0 ≤ countNorm (mass L) := Real.sqrt_nonneg _
  rcases hn.eq_or_lt with h0 | hp
  · rw [← h0, mul_zero, zero_sub]
    have : 0 ≤ countNorm (mass M) := Real.sqrt_nonneg _
    linarith [mul_nonneg hb this]
  · apply le_of_mul_le_mul_right _ hp
    have hL := h (mass L)
    rw [mass_self] at hL
    linarith only [hL, mul_le_mul_of_nonneg_left (mass_cs M (mass L)) hb]

private theorem norm_diff (L M : (V → ℝ) →ₗ[ℝ] ℝ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ f, |a * L f - b * M f| ≤ 2 * countNorm f) :
    |a * countNorm (mass L) - b * countNorm (mass M)| ≤ 2 := by
  rw [abs_sub_le_iff]
  constructor
  · exact norm_diff_le L M a b hb fun f => (le_abs_self _).trans (h f)
  · apply norm_diff_le M L b a ha
    intro f
    exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact h f)

private theorem vertexL2_eval (t : ℕ) (v : V) :
    vertexL2 G q t v = Real.sqrt (Fintype.card V) *
      countNorm (mass (walk G q t v - ref G t v)) := by
  rw [vertexL2, Real.sqrt_mul (by positivity)]
  simp only [countNorm, mass, LinearMap.sub_apply]

/-- Two-step bound for the norm, at every time. -/
theorem vertexL2_increment (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (t : ℕ) (v : V) :
    |(Real.sqrt q)^(t+2) * vertexL2 G q (t+2) v - (Real.sqrt q)^t * vertexL2 G q t v| ≤
      2 * Real.sqrt (Fintype.card V) := by
  obtain ⟨x, a, φ, z, hx, z0, z1, step, ha, parseval, expand⟩ :=
    vertex_expansion G q hq reg conn ram v
  have hi (i : V) : energy (x i) (z i 0) (z i 1) ≤ 1 := by
    rw [z0, z1]
    exact initial q _ (by exact_mod_cast (show 0 < q by omega))
  rw [vertexL2_eval, vertexL2_eval, mul_left_comm, mul_left_comm ((Real.sqrt q)^t),
    ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply norm_diff _ _ _ _ (by positivity) (by positivity)
  intro f
  rw [LinearMap.sub_apply, LinearMap.sub_apply, expand, expand]
  have hf : ∑ i, coeff (φ i) f ^ 2 ≤ (4 * ∑ w, f w ^ 2) / 4 := by
    rw [parseval]
    exact le_of_eq (by ring)
  have h := two_steps x a (fun i => coeff (φ i) f) z hx hi step ha _ (by positivity) hf t
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)] at h
  rw [show Real.sqrt 4 = 2 by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
  exact h

/-- In either parity, a bounded norm at one fixed offset controls it at
the starting time too. The estimate uses no collision hypothesis. -/
theorem vertexL2_shift (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (m h : ℕ)
    (hm : Nat.clog q (Fintype.card V) ≤ m) (v : V) :
    |(q:ℝ)^h * vertexL2 G q (m+2*h) v - vertexL2 G q m v| ≤ 2 * (h:ℝ) := by
  let E := fun t => (Real.sqrt q)^t * vertexL2 G q t v
  have hi (t : ℕ) : |(E (t+2) - E m) - (E t - E m)| ≤ 2 * Real.sqrt (Fintype.card V) := by
    rw [sub_sub_sub_cancel_right]
    exact vertexL2_increment G q hq reg conn ram t v
  have ht := telescope (fun t => E t - E m) _ hi m h
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  simp only [sub_self, abs_zero, zero_add] at ht
  unfold E at ht
  rw [pow_add, pow_mul, Real.sq_sqrt qp.le, mul_assoc, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt q)^m)] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Real.sqrt q)^m)
  apply ht.trans
  linarith only [mul_le_mul_of_nonneg_left (base_le q _ m hq hm)
    (by positivity : 0 ≤ (h:ℝ))]

/-- An upper bound on collisions at the launch time is equivalent to the
whole corresponding parity of the L² upper window. -/
theorem collision_criterion (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (m : ℕ)
    (hm : Nat.clog q (Fintype.card V) ≤ m) (v : V) (C : ℝ) (hC : 0 ≤ C) :
    (Fintype.card V:ℝ) * collision G q m v ≤ C^2 + parityFactor G ↔
    ∀ h : ℕ, vertexL2 G q (m+2*h) v ≤ (C+2*(h:ℝ)) / (q:ℝ)^h := by
  rw [← sub_le_iff_le_add, ← vertexL2_sq G q hq reg]
  constructor
  · intro hs h
    have hpos : 0 < q := by omega
    have h0 := le_of_sq_le_sq hs hC
    rw [le_div_iff₀ (by positivity : 0 < (q:ℝ)^h)]
    linarith only [h0, (abs_le.mp (vertexL2_shift G q hq reg conn ram m h hm v)).2]
  · intro hs
    have h0 : vertexL2 G q m v ≤ C := by simpa using hs 0
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h0 2

/-- Conversely, a bound at any fixed later offset gives a collision bound
at launch, with an explicit loss. -/
theorem collision_of_later (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (m h : ℕ)
    (hm : Nat.clog q (Fintype.card V) ≤ m) (v : V) (B : ℝ)
    (hb : vertexL2 G q (m+2*h) v ≤ B) :
    (Fintype.card V:ℝ) * collision G q m v ≤ ((q:ℝ)^h * B + 2*(h:ℝ))^2 + parityFactor G := by
  rw [← sub_le_iff_le_add, ← vertexL2_sq G q hq reg]
  apply pow_le_pow_left₀ (show 0 ≤ vertexL2 G q m v from Real.sqrt_nonneg _) _ 2
  linarith only [(abs_le.mp (vertexL2_shift G q hq reg conn ram m h hm v)).1,
    mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (q:ℝ)^h)]

/-- Simultaneous criterion at the two consecutive starting times. The
right side covers every later integer time, with natural-number division. -/
theorem collision_window (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (C : ℝ) (hC : 0 ≤ C) :
    let m := Nat.clog q (Fintype.card V)
    (∀ (v : V) (j : ℕ), j ≤ 1 →
      (Fintype.card V:ℝ) * collision G q (m+j) v ≤ C^2 + parityFactor G) ↔
    ∀ (v : V) (k : ℕ), vertexL2 G q (m+k) v ≤
      (C + 2 * ((k/2 : ℕ):ℝ)) / (q:ℝ)^(k/2) := by
  intro m
  constructor
  · intro hc v k
    have hm : Nat.clog q (Fintype.card V) ≤ m + k%2 := Nat.le_add_right _ _
    have h := (collision_criterion G q hq reg conn ram (m + k%2) hm v C hC).mp
      (hc v (k%2) (by omega)) (k/2)
    rwa [show m + k%2 + 2*(k/2) = m+k by omega] at h
  · intro he v j hj
    have hm : Nat.clog q (Fintype.card V) ≤ m+j := Nat.le_add_right _ _
    have h0 : vertexL2 G q (m+j) v ≤ C := by
      simpa [show j/2 = 0 by omega] using he v j
    simpa using collision_of_later G q hq reg conn ram (m+j) 0 hm v C (by simpa using h0)

end Window
