module

public import EdgeModes
public import Bounds
public import Mathlib.Tactic.Choose

@[expose] public section

/-!
The two-step difference splits into two orthonormal basis expansions,
one followed by a single non-backtracking transition. Contractivity
keeps the second term under control.
-/
noncomputable section
namespace Window
open Finset

section Synthesis

variable {ι : Type*} [Fintype ι]

private def synthesis (φ : ι → ι → ℝ) (c a : ι → ℝ) : ι → ℝ :=
  ∑ i, (c i * a i) • φ i

private theorem synthesis_bound (φ : ι → ι → ℝ)
    (hs : ∀ d : ι → ℝ, (∑ e, (∑ i, d i * φ i e)^2) = ∑ i, (d i)^2)
    (c a : ι → ℝ) (N A : ℝ) (hc : ∑ i, (c i)^2 ≤ N/4) (ha : ∀ i, |a i| ≤ 2*A) :
    ∑ e, (synthesis φ c a e)^2 ≤ A^2 * N := by
  simp only [synthesis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hs (fun i => c i * a i)]
  calc
    _ ≤ ∑ i, (c i)^2 * (2*A)^2 := by
      apply sum_le_sum
      intro i _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((ha i).trans (le_abs_self _))) (sq_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (2*A))]

private theorem point_bound (f : ι → ℝ) (e : ι) (N A : ℝ) (hN : 0 ≤ N) (ha : 0 ≤ A)
    (hf : ∑ w, (f w)^2 ≤ A^2 * N) : |f e| ≤ A * Real.sqrt N := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, Real.sq_sqrt hN]
  exact (single_le_sum (f := fun w => (f w)^2) (fun w _ => sq_nonneg _) (mem_univ e)).trans hf

private theorem half_event_sq [DecidableEq ι] (S : Finset ι) :
    ∑ e, ((ind S - fun _ : ι => (1:ℝ)/2) e)^2 = (Fintype.card ι:ℝ) / 4 := by
  calc
    _ = ∑ _e : ι, (1:ℝ)/4 := by
      apply sum_congr rfl
      intro e _
      simp only [Pi.sub_apply, ind]
      split <;> norm_num
    _ = _ := by simp [div_eq_mul_inv]

end Synthesis

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

private def edgeDiff (t : ℕ) (e : Arc G) : (Arc G → ℝ) →ₗ[ℝ] ℝ :=
  (Real.sqrt q)^(t+2) • (edgeLaw G q (t+2) e - edgeRef G q (t+2) e) -
    (Real.sqrt q)^t • (edgeLaw G q t e - edgeRef G q t e)

private theorem edgeDiff_apply (t : ℕ) (e : Arc G) (f : Arc G → ℝ) :
    edgeDiff G q t e f =
      (Real.sqrt q)^(t+2) * (edgeLaw G q (t+2) e f - edgeRef G q (t+2) e f) -
      (Real.sqrt q)^t * (edgeLaw G q t e f - edgeRef G q t e f) := rfl

private theorem edge_synthesis (t : ℕ) (e : Arc G) (φ : Arc G → Arc G → ℝ)
    (a b c f : Arc G → ℝ) (hf : ∑ i, c i • φ i = f)
    (hd : ∀ i, edgeDiff G q t e (φ i) = a i * φ i e + b i * B G q (φ i) e) :
    edgeDiff G q t e f = synthesis φ c a e + B G q (synthesis φ c b) e := by
  change edgeDiff G q t e f = synthesis φ c a e + edgeLaw G q 1 e (synthesis φ c b)
  rw [← hf]
  simp only [synthesis, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, hd, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [show edgeLaw G q 1 e (φ i) = B G q (φ i) e from rfl]
  ring

theorem edge_arc_nonempty (reg : G.IsRegularOfDegree (q+1)) (conn : G.Connected) :
    Nonempty (Arc G) := by
  have : Nonempty V := conn.nonempty
  apply Fintype.card_pos_iff.mp
  rw [arc_card G q reg]
  positivity

/-- Worst-start total variation, maximizing over all directed edges and events. -/
def edgeTV (t : ℕ) : ℝ :=
  sSup (Set.range (fun p : Arc G × Finset (Arc G) =>
    |edgeLaw G q t p.1 (ind p.2) - edgeRef G q t p.1 (ind p.2)|))

theorem edge_lower (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (conn : G.Connected)
    (t : ℕ) : 1 - 2*(q:ℝ)^t / ((Fintype.card V:ℝ)*((q:ℝ)+1)) ≤ edgeTV G q t := by
  obtain ⟨e⟩ := edge_arc_nonempty G q reg conn
  obtain ⟨S, hc, hS⟩ := edgeLaw_support G q hq reg t e
  calc
    _ ≤ edgeLaw G q t e (ind S) - edgeRef G q t e (ind S) := by
      rw [hS]
      apply sub_le_sub_left
      apply (edgeRef_bound G q t e S).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
    _ ≤ |edgeLaw G q t e (ind S) - edgeRef G q t e (ind S)| := le_abs_self _
    _ ≤ edgeTV G q t := by
      unfold edgeTV
      exact le_csSup (Set.finite_range _).bddAbove ⟨(e,S), rfl⟩

/-- The rescaled event error changes by at most (1+√q)√N in two steps. -/
theorem edge_increment (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (t : ℕ) (e : Arc G) (S : Finset (Arc G)) :
    |(Real.sqrt q)^(t+2) * (edgeLaw G q (t+2) e (ind S) - edgeRef G q (t+2) e (ind S)) -
      (Real.sqrt q)^t * (edgeLaw G q t e (ind S) - edgeRef G q t e (ind S))| ≤
      (1 + Real.sqrt q) * Real.sqrt (Fintype.card V * (q+1) : ℕ) := by
  obtain ⟨l, φ, he, hn, _, parseval, expand, hs⟩ := edge_basis_exists G q
  choose a b ha hb hm using fun i =>
    edge_modes G q hq reg conn ram t (l i) (φ i) (hn i) (he i)
  let N := (Fintype.card (Arc G):ℝ)
  let f := ind S - (fun _ : Arc G => (1:ℝ)/2)
  let c := fun i => coeff (φ i) f
  have hc : ∑ i, (c i)^2 ≤ N/4 := ((parseval f).trans (half_event_sq S)).le
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have h₁ := synthesis_bound φ hs c a N 1 hc (by simpa only [mul_one] using ha)
  have h₂ := synthesis_bound φ hs c b N (Real.sqrt q) hc hb
  have center : edgeDiff G q t e (ind S) = edgeDiff G q t e f := by
    unfold f
    rw [map_sub, edgeDiff_apply G q t e (fun _ => (1:ℝ)/2)]
    simp only [edgeLaw_const G q hq reg, edgeRef_const G q reg, sub_self, mul_zero, sub_zero]
  rw [← edgeDiff_apply, center, ← arc_card G q reg,
    edge_synthesis G q t e φ a b c f (expand f) (fun i => hm i e)]
  apply (abs_add_le _ _).trans
  rw [add_mul]
  exact add_le_add (point_bound _ e N 1 hN (by norm_num) h₁)
    (point_bound _ e N (Real.sqrt q) hN (by positivity)
      ((B_contract G q hq reg _).trans h₂))

/-- Both time parities, with the edge count as the size parameter. -/
theorem edge_upper (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (m : ℕ)
    (hm : m = Nat.clog q (Fintype.card V * (q+1)) ∨
      m = Nat.clog q (Fintype.card V * (q+1)) + 1) (k : ℕ) :
    edgeTV G q (m+2*k) ≤ (1 + (1 + Real.sqrt q)*k) / (q:ℝ)^k := by
  have : Nonempty (Arc G) := edge_arc_nonempty G q reg conn
  unfold edgeTV
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨⟨e,S⟩, rfl⟩
  apply from_increment q (Fintype.card V * (q+1)) m k hq (by omega)
    (1 + Real.sqrt q) (by positivity)
    (fun t => edgeLaw G q t e (ind S) - edgeRef G q t e (ind S))
  · obtain ⟨hp, hP⟩ := edgeLaw_prob G q hq reg m e S
    obtain ⟨hr, hR⟩ := edgeRef_prob G q reg m e S
    rw [abs_le]
    constructor <;> linarith
  · exact fun t => edge_increment G q hq reg conn ram t e S

end Window
