module

public import Common
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-!
A trajectory records every choice, so two paths with the same endpoint still
contribute separately. The first vertex step uses all neighbours. Every step
from a directed edge erases the preceding vertex from the available choices.
-/
noncomputable section
namespace Window
open Finset
universe u
variable {V : Type u}

/-- A record of the choices still to be made, ending in the final edge.
For a length-zero vertex path we use the pair (v,v) as its record. -/
abbrev Route (V : Type u) : ℕ → Type u := Nat.rec (V × V) fun _ R => Σ _ : V, R

def finalPair : (t : ℕ) → Route V t → V × V
  | 0, p => p
  | t+1, p => finalPair t p.2

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All continuations by `t` transitions, starting at the edge from a to v. -/
def edgePaths : (t : ℕ) → V → V → Finset (Route V t)
  | 0, a, v => {(a,v)}
  | t+1, a, v => ((G.neighborFinset v).erase a).sigma (fun w => edgePaths t v w)

def vertexPaths : (t : ℕ) → V → Finset (Route V t)
  | 0, v => {(v,v)}
  | t+1, v => (G.neighborFinset v).sigma (fun w => edgePaths G t v w)

variable (q : ℕ)

theorem edgePaths_card (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (a v : V)
    (h : G.Adj a v) : (edgePaths G t a v).card = q^t := by
  induction t generalizing a v with
  | zero => simp [edgePaths]
  | succ t ih =>
    have ha : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr h.symm
    rw [edgePaths, card_sigma]
    calc
      _ = ∑ _w ∈ (G.neighborFinset v).erase a, q^t := by
        exact sum_congr rfl fun w hw =>
          ih v w ((G.mem_neighborFinset v w).mp (mem_erase.mp hw).2)
      _ = _ := by
        rw [sum_const, card_erase_of_mem ha, G.card_neighborFinset_eq_degree, reg v]
        simp [pow_succ, mul_comm]

def pathCount (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => (q+1)*q^t

theorem vertexPaths_card (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) :
    (vertexPaths G t v).card = pathCount q t := by
  cases t with
  | zero => simp [vertexPaths, pathCount]
  | succ t =>
    rw [vertexPaths, card_sigma]
    calc
      _ = ∑ _w ∈ G.neighborFinset v, q^t := by
        exact sum_congr rfl fun w hw =>
          edgePaths_card G q reg t v w ((G.mem_neighborFinset v w).mp hw)
      _ = _ := by
        rw [sum_const, G.card_neighborFinset_eq_degree, reg v, pathCount, smul_eq_mul]

def average {α β : Type*} (A : Finset α) (p : α → β) (d : ℝ) :
    (β → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x ∈ A, f (p x)) / d
  map_add' f g := by simp only [Pi.add_apply, sum_add_distrib, add_div]
  map_smul' r f := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    ← mul_sum, mul_div_assoc]

def edgeWalk (t : ℕ) (a v : V) : (V × V → ℝ) →ₗ[ℝ] ℝ :=
  average (edgePaths G t a v) (finalPair t) ((q:ℝ)^t)

def walk (t : ℕ) (v : V) : (V → ℝ) →ₗ[ℝ] ℝ :=
  average (vertexPaths G t v) (fun p => (finalPair t p).2) (pathCount q t)

theorem edgeWalk_uniform (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (a v : V)
    (h : G.Adj a v) (F : V × V → ℝ) :
    edgeWalk G q t a v F =
      (∑ p ∈ edgePaths G t a v, F (finalPair t p)) / (edgePaths G t a v).card := by
  rw [edgePaths_card G q reg t a v h, Nat.cast_pow]
  rfl

theorem walk_uniform (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) (f : V → ℝ) :
    walk G q t v f =
      (∑ p ∈ vertexPaths G t v, f (finalPair t p).2) / (vertexPaths G t v).card := by
  rw [vertexPaths_card G q reg]
  rfl

/-- Event probabilities count trajectories, with multiplicities at the endpoint. -/
theorem walk_event_count (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) (S : Finset V) :
    walk G q t v (ind S) =
      ((vertexPaths G t v).filter (fun p => (finalPair t p).2 ∈ S)).card /
        (pathCount q t : ℝ) := by
  rw [walk_uniform G q reg, vertexPaths_card G q reg]
  simp only [ind, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem walk_zero (v : V) (f : V → ℝ) : walk G q 0 v f = f v := by
  simp [walk, average, vertexPaths, finalPair, pathCount]

theorem edgeWalk_zero (a v : V) (F : V × V → ℝ) : edgeWalk G q 0 a v F = F (a, v) := by
  simp [edgeWalk, average, edgePaths, finalPair]

private theorem average_prob {α β : Type*} [DecidableEq β] (A : Finset α)
    (p : α → β) (d : ℝ) (h : (A.card : ℝ) = d) (hd : 0 < d) (S : Finset β) :
    average A p d (ind S) ∈ Set.Icc (0:ℝ) 1 := by
  change 0 ≤ (∑ x ∈ A, ind S (p x)) / d ∧ (∑ x ∈ A, ind S (p x)) / d ≤ 1
  constructor
  · exact div_nonneg (sum_nonneg fun x _ => by unfold ind; split <;> simp) hd.le
  · rw [div_le_one hd, ← h]
    calc
      _ ≤ ∑ _x ∈ A, (1:ℝ) := sum_le_sum fun x _ => by unfold ind; split <;> simp
      _ = _ := by simp

private theorem average_image {α β : Type*} [DecidableEq β] (A : Finset α)
    (p : α → β) (d : ℝ) (h : (A.card : ℝ) = d) (hd : 0 < d) :
    average A p d (ind (A.image p)) = 1 := by
  change (∑ x ∈ A, ind (A.image p) (p x)) / d = 1
  rw [div_eq_one_iff_eq hd.ne', ← h]
  calc
    _ = ∑ _x ∈ A, (1:ℝ) := sum_congr rfl fun x hx => ite_eq_left (mem_image_of_mem p hx)
    _ = _ := by simp

private theorem pathCount_pos (hq : 2 ≤ q) (t : ℕ) : 0 < (pathCount q t : ℝ) := by
  have : 0 < q := by omega
  cases t <;> rw [pathCount] <;> positivity

theorem walk_prob (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (t : ℕ)
    (v : V) (S : Finset V) : walk G q t v (ind S) ∈ Set.Icc (0:ℝ) 1 := by
  apply average_prob _ _ _ _ (pathCount_pos q hq t)
  rw [vertexPaths_card G q reg]

theorem walk_support (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (t : ℕ)
    (v : V) : ∃ S : Finset V, S.card ≤ (q+1)*q^t ∧ walk G q (t+1) v (ind S) = 1 := by
  refine ⟨(vertexPaths G (t+1) v).image (fun p => (finalPair (t+1) p).2), ?_, ?_⟩
  · exact card_image_le.trans (vertexPaths_card G q reg (t+1) v).le
  · apply average_image _ _ _ _ (pathCount_pos q hq (t+1))
    rw [vertexPaths_card G q reg]

theorem edgeWalk_prob (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (t : ℕ)
    (a v : V) (h : G.Adj a v) (S : Finset (V × V)) :
    edgeWalk G q t a v (ind S) ∈ Set.Icc (0:ℝ) 1 := by
  have : 0 < q := by omega
  apply average_prob
  · rw [edgePaths_card G q reg t a v h, Nat.cast_pow]
  · positivity

theorem finalPair_adj (t : ℕ) (a v : V) (h : G.Adj a v) (p : Route V t)
    (hp : p ∈ edgePaths G t a v) :
    G.Adj (finalPair t p).1 (finalPair t p).2 := by
  induction t generalizing a v with
  | zero =>
    rw [edgePaths, mem_singleton] at hp
    subst p
    exact h
  | succ t ih =>
    rw [edgePaths, mem_sigma] at hp
    exact ih v p.1 ((G.mem_neighborFinset v p.1).mp (mem_erase.mp hp.1).2) p.2 hp.2

theorem edgeWalk_support (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (t : ℕ)
    (a v : V) (h : G.Adj a v) :
    ∃ S : Finset (V × V), S.card ≤ q^t ∧
      (∀ e ∈ S, G.Adj e.1 e.2) ∧ edgeWalk G q t a v (ind S) = 1 := by
  refine ⟨(edgePaths G t a v).image (finalPair t), ?_, ?_, ?_⟩
  · exact card_image_le.trans (edgePaths_card G q reg t a v h).le
  · intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.mp he
    exact finalPair_adj G t a v h p hp
  · have : 0 < q := by omega
    apply average_image
    · rw [edgePaths_card G q reg t a v h, Nat.cast_pow]
    · positivity

/-- The transition from a specified edge is uniform over the legal continuations. -/
theorem edgeWalk_next (t : ℕ) (a v : V) (F : V × V → ℝ) :
    edgeWalk G q (t+1) a v F =
      (∑ w ∈ (G.neighborFinset v).erase a, edgeWalk G q t v w F) / q := by
  change (∑ p ∈ edgePaths G (t+1) a v, F (finalPair (t+1) p)) / (q:ℝ)^(t+1) =
    (∑ w ∈ (G.neighborFinset v).erase a,
      (∑ p ∈ edgePaths G t v w, F (finalPair t p)) / (q:ℝ)^t) / q
  rw [edgePaths, sum_sigma, pow_succ, ← div_div]
  simp only [finalPair, div_eq_mul_inv, ← sum_mul]

theorem walk_next (t : ℕ) (v : V) (f : V → ℝ) :
    walk G q (t+1) v f =
      (∑ w ∈ G.neighborFinset v, edgeWalk G q t v w (fun e => f e.2)) / ((q:ℝ)+1) := by
  change (∑ p ∈ vertexPaths G (t+1) v, f (finalPair (t+1) p).2) / (pathCount q (t+1):ℝ) =
    (∑ w ∈ G.neighborFinset v,
      (∑ p ∈ edgePaths G t v w, f (finalPair t p).2) / (q:ℝ)^t) / ((q:ℝ)+1)
  rw [vertexPaths, sum_sigma, pathCount, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow, mul_comm ((q:ℝ)+1), ← div_div]
  simp only [finalPair, div_eq_mul_inv, ← sum_mul]

theorem walk_one (v : V) (f : V → ℝ) :
    walk G q 1 v f = (∑ w ∈ G.neighborFinset v, f w) / ((q:ℝ)+1) := by
  rw [walk_next]
  simp only [edgeWalk_zero]

private theorem walk_out (t : ℕ) (v : V) (f : V → ℝ) :
    (∑ w ∈ G.neighborFinset v, edgeWalk G q t v w (fun e => f e.2)) =
      ((q:ℝ)+1) * walk G q (t+1) v f := by
  rw [walk_next, mul_div_cancel₀ _ (by positivity)]

/-- Restore the excluded reversal, then subtract exactly its contribution. -/
private theorem erase_reverse (hq : 2 ≤ q) (t : ℕ) (a v : V)
    (h : G.Adj a v) (f : V → ℝ) :
    (q:ℝ) * edgeWalk G q (t+1) a v (fun e => f e.2) =
      ((q:ℝ)+1) * walk G q (t+1) v f - edgeWalk G q t v a (fun e => f e.2) := by
  have : 0 < q := by omega
  rw [edgeWalk_next, mul_div_cancel₀ _ (by positivity),
    sum_erase_eq_sub ((G.mem_neighborFinset v a).mpr h.symm), walk_out]

/-- A uniform incoming edge leaves the first outgoing neighbour uniform.
At time zero this accounts for all q+1 possible initial reversals. -/
private theorem walk_in (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) (v : V) (f : V → ℝ) :
    (∑ w ∈ G.neighborFinset v, edgeWalk G q t w v (fun e => f e.2)) =
      ((q:ℝ)+1) * walk G q t v f := by
  cases t with
  | zero =>
    simp only [edgeWalk_zero, sum_const, G.card_neighborFinset_eq_degree, reg v,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, walk_zero]
  | succ t =>
    have : 0 < q := by omega
    apply mul_left_cancel₀ (by positivity : (q:ℝ) ≠ 0)
    rw [mul_sum]
    calc
      _ = ∑ w ∈ G.neighborFinset v, (((q:ℝ)+1) * walk G q (t+1) v f -
          edgeWalk G q t v w (fun e => f e.2)) :=
        sum_congr rfl fun w hw => erase_reverse G q hq t w v
          ((G.mem_neighborFinset v w).mp hw).symm f
      _ = _ := by
        rw [sum_sub_distrib, sum_const, G.card_neighborFinset_eq_degree, reg v,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_one, walk_out]
        ring

/-- The normalized transition recurrence, including the initial step. -/
theorem walk_step (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) (v : V) (f : V → ℝ) :
    (q:ℝ) * walk G q (t+2) v f =
      (∑ w ∈ G.neighborFinset v, walk G q (t+1) w f) - walk G q t v f := by
  apply mul_left_cancel₀ (by positivity : ((q:ℝ)+1) ≠ 0)
  rw [mul_left_comm, ← walk_out, mul_sum]
  calc
    _ = ∑ w ∈ G.neighborFinset v, (((q:ℝ)+1) * walk G q (t+1) w f -
        edgeWalk G q t w v (fun e => f e.2)) :=
      sum_congr rfl fun w hw =>
        erase_reverse G q hq t v w ((G.mem_neighborFinset v w).mp hw) f
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, walk_in G q hq reg, mul_sub]

end Window
