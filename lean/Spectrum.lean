module

public import Common
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

/-! The real adjacency eigenbasis and Parseval, in counting measure. -/
noncomputable section
namespace Window
open Finset WithLp

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem onb_identities (b : OrthonormalBasis V ℝ (EuclideanSpace ℝ V)) :
    (∀ v, ∑ i, (b i v)^2 = 1) ∧
    (∀ f : V → ℝ, (∑ i, (coeff (b i) f)^2) = ∑ v, (f v)^2) ∧
    (∀ f : V → ℝ, (∑ i, coeff (b i) f • (b i).ofLp) = f) ∧
    (∀ c : V → ℝ, (∑ v, (∑ i, c i * b i v)^2) = ∑ i, (c i)^2) := by
  have parseval (f : V → ℝ) : (∑ i, (coeff (b i) f)^2) = ∑ v, (f v)^2 := by
    simpa only [PiLp.inner_apply, Real.inner_apply, EuclideanSpace.real_norm_sq_eq,
      ofLp_toLp, coeff] using b.sum_sq_inner_right (toLp 2 f)
  refine ⟨?_, parseval, ?_, ?_⟩
  · intro v
    simpa [coeff, mul_ite, ite_pow] using parseval (fun w => if w = v then 1 else 0)
  · intro f
    have h := congrArg (fun x : EuclideanSpace ℝ V => x.ofLp) (b.sum_repr' (toLp 2 f))
    simpa only [ofLp_sum, ofLp_smul, PiLp.inner_apply, Real.inner_apply, ofLp_toLp,
      coeff] using h
  · intro c
    have h : ‖∑ i, c i • b i‖ ^ 2 = ‖toLp 2 c‖ ^ 2 := by
      rw [show (∑ i, c i • b i) = b.repr.symm (toLp 2 c) from b.sum_repr_symm _,
        LinearIsometryEquiv.norm_map]
    simpa only [EuclideanSpace.real_norm_sq_eq, ofLp_sum, ofLp_smul, ofLp_toLp,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h

/-- A real orthonormal eigenbasis with Parseval for analysis and synthesis. -/
theorem basis_exists_symm (M : Matrix V V ℝ) (hM : M.IsSymm) :
    ∃ (l : V → ℝ) (φ : V → V → ℝ),
      (∀ i e, ∑ w, M e w * φ i w = l i * φ i e) ∧
      (∀ i, φ i ≠ 0) ∧
      (∀ v, ∑ i, (φ i v)^2 = 1) ∧
      (∀ f : V → ℝ, (∑ i, (coeff (φ i) f)^2) = ∑ v, (f v)^2) ∧
      (∀ f : V → ℝ, (∑ i, coeff (φ i) f • φ i) = f) ∧
      (∀ c : V → ℝ, (∑ v, (∑ i, c i * φ i v)^2) = ∑ i, (c i)^2) := by
  have h : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  refine ⟨h.eigenvalues, fun i => (h.eigenvectorBasis i).ofLp, ?_, ?_,
    onb_identities h.eigenvectorBasis⟩
  · intro i v
    exact congrFun (h.mulVec_eigenvectorBasis i) v
  · intro i
    exact (ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Adjacency Ramanujan bound away from both trivial eigenvalues. -/
def Ramanujan (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ) : Prop :=
  ∀ l : ℝ, Module.End.HasEigenvalue (G.adjMatrix ℝ).toLin' l →
    l ≠ (q : ℝ)+1 → l ≠ -((q : ℝ)+1) → |l| ≤ 2 * Real.sqrt q

/-- The neighbour-sum equation for a nonzero vector gives an adjacency eigenvalue. -/
theorem eig_hasEigenvalue {l : ℝ} {f : V → ℝ} (he : Eig G l f) (hf : f ≠ 0) :
    Module.End.HasEigenvalue (G.adjMatrix ℝ).toLin' l := by
  refine Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr ?_, hf⟩
  ext v
  rw [Matrix.toLin'_apply', Matrix.mulVecLin_apply,
    SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  exact he v

/-- Diagonalization on vertices, with point-mass and general Parseval identities. -/
theorem basis_exists :
    ∃ (l : V → ℝ) (φ : V → V → ℝ),
      (∀ i, Eig G (l i) (φ i)) ∧
      (∀ i, φ i ≠ 0) ∧
      (∀ v, ∑ i, (φ i v)^2 = 1) ∧
      (∀ f : V → ℝ, (∑ i, (coeff (φ i) f)^2) = ∑ v, (f v)^2) ∧
      (∀ f : V → ℝ, (∑ i, coeff (φ i) f • φ i) = f) := by
  obtain ⟨l, φ, he, hn, hp, hc, hf, _⟩ := basis_exists_symm (G.adjMatrix ℝ) G.isSymm_adjMatrix
  refine ⟨l, φ, ?_, hn, hp, hc, hf⟩
  intro i v
  rw [← G.adjMatrix_mulVec_apply]
  exact he i v

end Window
