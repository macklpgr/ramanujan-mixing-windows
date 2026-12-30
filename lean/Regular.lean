module

public import Mixing
public import Edge
public import Collision

@[expose] public section

/-! Theorem 1 of *Mixing windows on Ramanujan graphs and bigraphs*. -/
namespace Window

/-- Both walks, both launch times and the support lower bounds. -/
theorem regular_mixing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)
    (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) :
    let n := Fintype.card V
    let N := n*(q+1)
    (∀ t : ℕ, 1 ≤ t → 1 - 2*((q:ℝ)+1)*(q:ℝ)^(t-1) / n ≤ vertexTV G q t) ∧
    (∀ m, m = Nat.clog q n ∨ m = Nat.clog q n + 1 →
      ∀ h : ℕ, vertexTV G q (m+2*h) ≤ (1+h : ℝ) / (q:ℝ)^h) ∧
    (∀ t : ℕ, 1 ≤ t → 1 - 2*(q:ℝ)^t / N ≤ edgeTV G q t) ∧
    (∀ m, m = Nat.clog q N ∨ m = Nat.clog q N + 1 →
      ∀ h : ℕ, edgeTV G q (m+2*h) ≤ (1+(1+Real.sqrt q)*h) / (q:ℝ)^h) := by
  refine ⟨vertex_lower G q hq reg conn, vertex_upper G q hq reg conn ram,
    ?_, edge_upper G q hq reg conn ram⟩
  intro t _
  simpa using edge_lower G q hq reg conn t

universe u
theorem edge_window (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsRegularOfDegree (q+1) → G.Connected → Ramanujan G q →
      ∀ t, (t + L ≤ Nat.clog q (Fintype.card V * (q+1)) → 1 - ε ≤ edgeTV G q t) ∧
        (Nat.clog q (Fintype.card V * (q+1)) + L ≤ t → edgeTV G q t ≤ ε) := by
  obtain ⟨L,hL⟩ := width_exists q hq 2 (1+Real.sqrt q) ε hε
  refine ⟨L, ?_⟩
  intro V _ _ G _ reg conn ram
  apply hL _ _ _ (edge_upper G q hq reg conn ram)
  intro t
  simpa using edge_lower G q hq reg conn t

end Window
