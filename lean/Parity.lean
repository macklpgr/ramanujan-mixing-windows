module

public import Common
public import Mathlib.Algebra.Module.LinearMap.Defs

@[expose] public section

/-!
The reference measure and the two exceptional eigenvalues.

A two-colouring takes values in {1, -1}. When it exists the two classes
are equal in size. The sign product of the start and the endpoint specifies
the class at each time. Without such a colouring the reference is uniform.
-/
noncomputable section
namespace Window
open Finset

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
  [DecidableRel G.Adj] (q : ℕ)

private theorem neighbor_swap (F : V → V → ℝ) :
    ∑ v, ∑ w ∈ G.neighborFinset v, F v w =
      ∑ w, ∑ v ∈ G.neighborFinset w, F v w := by
  simp only [SimpleGraph.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro v _
  by_cases h : G.Adj v w
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj w v from fun e => h e.symm]

private theorem neighbor_const (reg : G.IsRegularOfDegree (q+1)) (v : V) (a : ℝ) :
    ∑ _w ∈ G.neighborFinset v, a = ((q:ℝ)+1) * a := by
  simp [SimpleGraph.card_neighborFinset_eq_degree, reg.degree_eq]

private theorem eig_orthog {l m : ℝ} {g f : V → ℝ} (hg : Eig G l g)
    (hf : Eig G m f) (hne : m ≠ l) : ∑ v, g v * f v = 0 := by
  apply (mul_eq_zero.mp (show (m-l) * (∑ v, g v * f v) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hne)
  rw [sub_mul, sub_eq_zero, mul_sum, mul_sum]
  calc
    _ = ∑ v, ∑ w ∈ G.neighborFinset v, g v * f w := by
      apply sum_congr rfl
      intro v _
      rw [← mul_sum, hf]
      ring
    _ = _ := by
      rw [neighbor_swap]
      apply sum_congr rfl
      intro w _
      rw [← sum_mul, hg]
      ring

/-- At either extreme eigenvalue every single edge has zero squared defect. -/
theorem eig_edge (reg : G.IsRegularOfDegree (q+1)) {s : ℝ} (hs : s^2 = 1)
    {f : V → ℝ} (he : Eig G (s * ((q:ℝ)+1)) f) {v w : V}
    (hvw : G.Adj v w) : f w = s * f v := by
  have row (x : V) :
      ∑ y ∈ G.neighborFinset x, (f y - s * f x)^2 =
        (∑ y ∈ G.neighborFinset x, (f y)^2) -
        (∑ _y ∈ G.neighborFinset x, (f x)^2) := by
    have expand (y : V) : (f y - s * f x)^2 =
        (f y)^2 - 2 * s * f x * f y + (f x)^2 := by
      rw [sub_sq, mul_pow, hs]
      ring
    simp only [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      neighbor_const G q reg, he x]
    ring_nf
    rw [hs]
    ring
  have total : ∑ x, ∑ y ∈ G.neighborFinset x, (f y - s * f x)^2 = 0 := by
    simp_rw [row, sum_sub_distrib]
    rw [neighbor_swap G (fun _ y => (f y)^2), sub_self]
  have hz := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).mp total v (mem_univ v)
  have hw := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz w
    ((G.mem_neighborFinset v w).mpr hvw)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hw)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem propagate (conn : G.Connected) (f : V → ℝ)
    (h : ∀ v w, G.Adj v w → f v = f w) (x y : V) : f x = f y := by
  obtain ⟨p⟩ := conn x y
  induction p with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

/-- Proper two-colouring in sign coordinates. -/
def Signs (s : V → ℝ) : Prop :=
  (∀ v, s v ^ 2 = 1) ∧ (∀ v w, G.Adj v w → s w = -s v)

open Classical in
def color : V → ℝ := if h : ∃ s, Signs G s then h.choose else fun _ => 0

omit [Fintype V] [DecidableRel G.Adj] in
theorem color_signs (h : ∃ s, Signs G s) : Signs G (color G) := by
  unfold color
  rw [dite_eq_left h]
  exact h.choose_spec

omit [Fintype V] [DecidableRel G.Adj] in
theorem color_zero (h : ¬ ∃ s, Signs G s) : color G = fun _ => 0 := by
  unfold color
  rw [dite_eq_right h]

omit [Fintype V] [DecidableRel G.Adj] in
theorem color_adj {v w : V} (h : G.Adj v w) : color G w = -color G v := by
  by_cases hs : ∃ s, Signs G s
  · exact (color_signs G hs).2 v w h
  · simp [color_zero G hs]

theorem color_eig (reg : G.IsRegularOfDegree (q+1)) :
    Eig G (-((q:ℝ)+1)) (color G) := by
  intro v
  calc
    _ = ∑ _w ∈ G.neighborFinset v, -color G v := by
      exact sum_congr rfl fun w hw => color_adj G ((G.mem_neighborFinset v w).mp hw)
    _ = _ := by rw [neighbor_const G q reg]; ring

private theorem ones_eig (reg : G.IsRegularOfDegree (q+1)) :
    Eig G ((q:ℝ)+1) (fun _ => 1) := fun v => neighbor_const G q reg v 1

theorem color_sum (reg : G.IsRegularOfDegree (q+1)) : ∑ w, color G w = 0 := by
  simpa using eig_orthog G (ones_eig G q reg) (color_eig G q reg) (by linarith)

def weight (t : ℕ) (v w : V) : ℝ := 1 + (-1:ℝ)^t * color G v * color G w

/-- Reference expectation. The weights are 1 everywhere, or 2 on
the allowed class and 0 on the other one. -/
def ref (t : ℕ) (v : V) : (V → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ w, weight G t v w * f w) / (Fintype.card V:ℝ)
  map_add' f g := by simp [mul_add, sum_add_distrib, add_div]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_div_assoc, mul_sum]
    apply congrArg (· / (Fintype.card V:ℝ))
    exact sum_congr rfl fun _ _ => by ring

omit [DecidableRel G.Adj] in
theorem ref_apply (t : ℕ) (v : V) (f : V → ℝ) : ref G t v f =
    ((∑ w, f w) + (-1:ℝ)^t * color G v * (∑ w, color G w * f w)) /
      (Fintype.card V:ℝ) := by
  change (∑ w, weight G t v w * f w) / _ = _
  simp only [weight, add_mul, one_mul, mul_assoc, sum_add_distrib, mul_sum]

omit [DecidableRel G.Adj] in
/-- Equal weight on the whole graph when no proper two-colouring exists. -/
theorem ref_uniform (t : ℕ) (v : V) (h : ¬ ∃ s, Signs G s) (f : V → ℝ) :
    ref G t v f = (∑ w, f w) / (Fintype.card V:ℝ) := by
  simp [ref_apply, color_zero G h]

theorem weight_sum (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) :
    ∑ w, weight G t v w = (Fintype.card V:ℝ) := by
  simp [weight, sum_add_distrib, ← mul_sum, color_sum G q reg]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem weight_bip (t : ℕ) (v : V) (h : ∃ s, Signs G s) (w : V) :
    weight G t v w = if color G w = (-1:ℝ)^t * color G v then 2 else 0 := by
  have hv : ((-1:ℝ)^t * color G v)^2 = 1 := by
    rw [mul_pow, (color_signs G h).1, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hw := (color_signs G h).1 w
  by_cases he : color G w = (-1:ℝ)^t * color G v
  · rw [weight, ite_eq_left he, he, ← sq, hv]
    norm_num
  · have hne := (sq_eq_sq_iff_eq_or_eq_neg.mp (hw.trans hv.symm)).resolve_left he
    rw [weight, ite_eq_right he, hne, mul_neg, ← sq, hv]
    norm_num

/-- Allowed side of a two-coloured graph, switching at each step. -/
def side (t : ℕ) (v : V) : Finset V := univ.filter fun w => color G w = (-1:ℝ)^t * color G v

omit [DecidableRel G.Adj] in
/-- Every graph walk, including one with no immediate reversals, ends on
the side determined by its starting vertex and length. -/
theorem walk_mem_side {x y : V} (p : G.Walk x y) : y ∈ side G p.length x := by
  simp only [side, mem_filter, mem_univ, true_and]
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons, ih, color_adj G h, pow_succ]
    ring

theorem side_card (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) (h : ∃ s, Signs G s) :
    2 * ((side G t v).card : ℝ) = (Fintype.card V:ℝ) := by
  rw [← weight_sum G q reg t v]
  simp_rw [weight_bip G t v h, ← sum_filter]
  simp [side, mul_comm]

/-- In a bipartite graph the expectation is uniform on the allowed class. -/
theorem ref_side (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) (h : ∃ s, Signs G s)
    (f : V → ℝ) : ref G t v f = (∑ w ∈ side G t v, f w) / ((side G t v).card:ℝ) := by
  change (∑ w, weight G t v w * f w) / _ = _
  simp_rw [weight_bip G t v h, ite_mul, zero_mul, ← sum_filter, ← mul_sum]
  rw [← side_card G q reg t v h, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  rfl

omit [Fintype V] [DecidableRel G.Adj] in
theorem weight_bounds (t : ℕ) (v w : V) : weight G t v w ∈ Set.Icc (0:ℝ) 2 := by
  by_cases h : ∃ s, Signs G s
  · rw [weight_bip G t v h]
    split <;> norm_num
  · norm_num [weight, color_zero G h]

omit [DecidableRel G.Adj] in
theorem ref_ind [DecidableEq V] (t : ℕ) (v : V) (S : Finset V) :
    ref G t v (ind S) = (∑ w ∈ S, weight G t v w) / (Fintype.card V:ℝ) := by
  change (∑ w, weight G t v w * ind S w) / _ = _
  simp [ind]

theorem ref_prob [DecidableEq V] (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) (S : Finset V) :
    ref G t v (ind S) ∈ Set.Icc (0:ℝ) 1 := by
  have : Nonempty V := ⟨v⟩
  rw [ref_ind]
  constructor
  · exact div_nonneg (sum_nonneg fun w _ => (weight_bounds G t v w).1) (by positivity)
  · rw [div_le_one (by positivity : (0:ℝ) < Fintype.card V), ← weight_sum G q reg t v]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => (weight_bounds G t v w).1

omit [DecidableRel G.Adj] in
theorem ref_bound [DecidableEq V] (t : ℕ) (v : V) (S : Finset V) :
    ref G t v (ind S) ≤ 2 * S.card / (Fintype.card V:ℝ) := by
  rw [ref_ind]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sum_le_sum (s := S) fun w _ => (weight_bounds G t v w).2).trans
    (by simp [mul_comm])

theorem ref_plus (reg : G.IsRegularOfDegree (q+1)) (conn : G.Connected)
    (t : ℕ) (v : V) {f : V → ℝ} (he : Eig G ((q:ℝ)+1) f) : ref G t v f = f v := by
  have : Nonempty V := ⟨v⟩
  have eq : ∀ x y, G.Adj x y → f x = f y := by
    intro x y h
    simpa using eig_edge G q reg (s := 1) (by norm_num)
      (by simpa using he : Eig G (1 * ((q:ℝ)+1)) f) h.symm
  change (∑ w, weight G t v w * f w) / _ = _
  have hsum : (∑ w, weight G t v w * f w) = ∑ w, weight G t v w * f v :=
    sum_congr rfl fun w _ => by rw [propagate G conn f eq w v]
  rw [hsum, ← sum_mul, weight_sum G q reg t v, mul_div_cancel_left₀ _ (by positivity)]

private theorem opposite (reg : G.IsRegularOfDegree (q+1)) {f : V → ℝ}
    (he : Eig G (-((q:ℝ)+1)) f) {x y : V} (h : G.Adj x y) : f y = -f x := by
  simpa using eig_edge G q reg (s := -1) (by norm_num)
    (by simpa using he : Eig G (-1 * ((q:ℝ)+1)) f) h

/-- A nonzero bottom mode supplies a genuine two-colouring. -/
theorem signs_of_minus (reg : G.IsRegularOfDegree (q+1)) (conn : G.Connected)
    (v : V) {f : V → ℝ} (he : Eig G (-((q:ℝ)+1)) f) (hn : f v ≠ 0) : ∃ s, Signs G s := by
  refine ⟨fun w => f w / f v, ?_, ?_⟩
  · have same (x y : V) (h : G.Adj x y) : f x ^ 2 = f y ^ 2 := by
      rw [opposite G q reg he h, neg_sq]
    intro w
    rw [div_pow, show f w ^ 2 = f v ^ 2 from propagate G conn (fun x => f x ^ 2) same w v,
      div_self (pow_ne_zero _ hn)]
  · intro x y h
    simp only [opposite G q reg he h, neg_div]

theorem ref_minus (reg : G.IsRegularOfDegree (q+1)) (conn : G.Connected)
    (t : ℕ) (v : V) {f : V → ℝ} (he : Eig G (-((q:ℝ)+1)) f) :
    ref G t v f = (-1:ℝ)^t * f v := by
  have : Nonempty V := ⟨v⟩
  have hsum : ∑ w, f w = 0 := by
    simpa using eig_orthog G (ones_eig G q reg) he (by linarith)
  have constant (x y : V) (h : G.Adj x y) : color G x * f x = color G y * f y := by
    rw [color_adj G h, opposite G q reg he h, neg_mul_neg]
  have weighted : (∑ w, color G w * f w) = (Fintype.card V:ℝ) * (color G v * f v) := by
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun w _ => propagate G conn (fun x => color G x * f x) constant w v
  rw [ref_apply, hsum, weighted, zero_add]
  by_cases hn : f v = 0
  · simp [hn]
  have hv := (color_signs G (signs_of_minus G q reg conn v he hn)).1 v
  rw [div_eq_iff (by positivity : (Fintype.card V:ℝ) ≠ 0)]
  calc
    _ = (-1:ℝ)^t * f v * Fintype.card V * (color G v)^2 := by ring
    _ = _ := by rw [hv, mul_one]

theorem ref_other (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) (v : V) {l : ℝ} {f : V → ℝ}
    (he : Eig G l f) (hp : l ≠ (q:ℝ)+1) (hm : l ≠ -((q:ℝ)+1)) :
    ref G t v f = 0 := by
  have hsum : ∑ w, f w = 0 := by simpa using eig_orthog G (ones_eig G q reg) he hp
  simp [ref_apply, hsum, eig_orthog G (color_eig G q reg) he hm]

end Window
