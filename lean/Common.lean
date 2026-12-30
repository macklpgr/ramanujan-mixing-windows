module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Counting measure conventions for functions on vertices. -/
noncomputable section
namespace Window
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def ind (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

def coeff (u f : V → ℝ) : ℝ := ∑ v, u v * f v

def Eig (G : SimpleGraph V) [DecidableRel G.Adj] (l : ℝ) (f : V → ℝ) : Prop :=
  ∀ v, ∑ w ∈ G.neighborFinset v, f w = l * f v

end Window
