module

public import Collision

@[expose] public section

/-!
A pair of distinct vertices with the same neighbours forces a lower bound
on endpoint collisions. This part of the example uses no spectral assumptions.
-/
noncomputable section
namespace Window
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

/-- Trajectories from u whose second step goes to neither u nor w. -/
def escapes (t : ℕ) (u w : V) : Finset (Route V (t+2)) :=
  (G.neighborFinset u).sigma fun i =>
    (((G.neighborFinset i).erase u).erase w).sigma fun j => edgePaths G t i j

private theorem twin_step {u w i : V} (hne : u ≠ w)
    (ht : G.neighborFinset u = G.neighborFinset w) (hi : i ∈ G.neighborFinset u) :
    w ∈ (G.neighborFinset i).erase u := by
  rw [ht] at hi
  exact mem_erase.mpr ⟨hne.symm, (G.mem_neighborFinset i w).mpr
    ((G.mem_neighborFinset w i).mp hi).symm⟩

theorem escapes_card (reg : G.IsRegularOfDegree (q+1)) (t : ℕ) {u w : V}
    (hne : u ≠ w) (ht : G.neighborFinset u = G.neighborFinset w) :
    (escapes G t u w).card = (q+1)*((q-1)*q^t) := by
  rw [escapes, card_sigma]
  calc
    _ = ∑ _i ∈ G.neighborFinset u, (q-1)*q^t := by
      apply sum_congr rfl
      intro i hi
      have hu := (G.mem_neighborFinset i u).mpr ((G.mem_neighborFinset u i).mp hi).symm
      rw [card_sigma]
      calc
        _ = ∑ _j ∈ ((G.neighborFinset i).erase u).erase w, q^t :=
          sum_congr rfl fun j hj => edgePaths_card G q reg t i j
            ((G.mem_neighborFinset i j).mp (mem_erase.mp (mem_erase.mp hj).2).2)
        _ = _ := by
          rw [sum_const, card_erase_of_mem (twin_step G hne ht hi),
            card_erase_of_mem hu, G.card_neighborFinset_eq_degree, reg i, smul_eq_mul]
          simp
    _ = _ := by rw [sum_const, G.card_neighborFinset_eq_degree, reg u, smul_eq_mul]

/-- On taking the second step to the twin, the incoming edge is uniform.
The remaining trajectories all enter the escape term with positive weight. -/
theorem twin_decomposition (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) {u w : V} (hne : u ≠ w) (ht : G.neighborFinset u = G.neighborFinset w)
    (f : V → ℝ) :
    (q:ℝ) * walk G q (t+2) u f - walk G q t w f =
      (∑ p ∈ escapes G t u w, f (finalPair (t+2) p).2) / (((q:ℝ)+1)*q^t) := by
  have hpos : 0 < q := by omega
  let F := fun (e : V × V) => f e.2
  have split (i : V) (hi : i ∈ G.neighborFinset u) :
      (q:ℝ) * edgeWalk G q (t+1) u i F - edgeWalk G q t i w F =
      ∑ j ∈ ((G.neighborFinset i).erase u).erase w, edgeWalk G q t i j F := by
    rw [edgeWalk_next, mul_div_cancel₀ _ (by positivity),
        sum_erase_eq_sub (twin_step G hne ht hi)]
  have hin := walk_in G q hq reg t w f
  rw [← ht] at hin
  apply mul_left_cancel₀ (by positivity : (q:ℝ)+1 ≠ 0)
  rw [mul_sub, mul_left_comm, walk_next, mul_div_cancel₀ _ (by positivity), ← hin,
    mul_sum, ← sum_sub_distrib, sum_congr rfl split, escapes, sum_sigma]
  simp only [sum_sigma, edgeWalk, average, LinearMap.coe_mk, AddHom.coe_mk,
    F, finalPair, ← sum_div]
  field_simp

/-- After scaling by q^t, each visit to the pair contributes a fixed amount. -/
theorem twin_collision_step (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) {u w : V} (hne : u ≠ w) (ht : G.neighborFinset u = G.neighborFinset w) :
    (q:ℝ)^t * collision G q t w + ((q:ℝ)-1)/(q+1) ≤
      (q:ℝ)^(t+2) * collision G q (t+2) u := by
  have hpos : 0 < q := by omega
  have h1 : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  let L := (q:ℝ) • walk G q (t+2) u - walk G q t w
  have hl (f : V → ℝ) : L f =
      (∑ p ∈ escapes G t u w, f (finalPair (t+2) p).2) / (((q:ℝ)+1)*q^t) :=
    twin_decomposition G q hq reg t hne ht f
  let S := (escapes G t u w).image fun p => (finalPair (t+2) p).2
  have hc : ((escapes G t u w).card:ℝ) = ((q:ℝ)+1)*((q-1)*q^t) := by
    rw [escapes_card G q reg t hne ht, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
    simp
  have hs : L (ind S) = (q:ℝ)-1 := by
    rw [hl, show (∑ p ∈ escapes G t u w, ind S (finalPair (t+2) p).2) =
      ∑ _p ∈ escapes G t u w, (1:ℝ) from
      sum_congr rfl fun p hp => ite_eq_left (mem_image_of_mem _ hp)]
    rw [sum_const, nsmul_eq_mul, mul_one, hc]
    field_simp
  have cs := sum_mul_sq_le_sq_mul_sq univ (mass L) (ind S)
  rw [mass_eval, hs, show (∑ x, (ind S x)^2) = (S.card:ℝ) by simp [ind, ite_pow]] at cs
  have hcard : (S.card:ℝ) ≤ ((q:ℝ)+1)*((q-1)*q^t) := by
    rw [← hc]
    exact_mod_cast (show S.card ≤ (escapes G t u w).card from card_image_le)
  have hb : ((q:ℝ)-1)/(q+1) ≤ (q:ℝ)^t * ∑ x, mass L x ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr h1)
    have h := cs.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
    linarith only [h]
  have hsum : collision G q t w + ∑ x, mass L x ^ 2 ≤
      (q:ℝ)^2 * collision G q (t+2) u := by
    rw [collision, collision, ← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro x _
    have hp : 0 ≤ mass L x := by
      rw [mass, hl]
      exact div_nonneg (sum_nonneg fun _ _ => by unfold ind; split <;> simp) (by positivity)
    have hn := (walk_prob G q hq reg t w {x}).1
    simp only [mass, L, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hp ⊢
    linarith only [mul_nonneg hp hn]
  rw [pow_add, mul_assoc]
  refine (add_le_add le_rfl hb).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The obstruction holds at both parities, on every finite regular graph
with a pair of distinct vertices having identical neighbourhoods. -/
theorem twin_collision (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) {u w : V} (hne : u ≠ w) (ht : G.neighborFinset u = G.neighborFinset w) :
    ((t/2:ℕ):ℝ) * (((q:ℝ)-1)/(q+1)) ≤ (q:ℝ)^t * collision G q t u := by
  induction t using Nat.twoStepInduction generalizing u w with
  | zero => simp [collision]; positivity
  | one => simp [collision]; positivity
  | more t ih _ =>
    refine le_trans ?_ (twin_collision_step G q hq reg t hne ht)
    rw [show (t+2)/2 = t/2 + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (ih hne.symm ht.symm) le_rfl

/-- At either launch time, and indeed every nonnegative offset, a twin
gives an explicit lower bound on the full-space squared density error. -/
theorem twin_delay (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    {u w : V} (hne : u ≠ w) (ht : G.neighborFinset u = G.neighborFinset w) (j : ℕ) :
    let t := Nat.clog q (Fintype.card V) + j
    ((t/2:ℕ):ℝ) * (((q:ℝ)-1)/(q+1)) / (q:ℝ)^(j+1) - parityFactor G ≤
      vertexL2 G q t u ^ 2 := by
  intro t
  have hpos : 0 < q := by omega
  have hn : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u,w,hne⟩
  have hm : 0 < Nat.clog q (Fintype.card V) :=
    (Nat.lt_clog_iff_pow_lt hq).mpr (by simpa using hn)
  have hpow : (q:ℝ)^(Nat.clog q (Fintype.card V)-1) ≤ (Fintype.card V:ℝ) := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self q hn).le
  rw [vertexL2_sq G q hq reg, sub_le_sub_iff_right, div_le_iff₀ (by positivity)]
  refine (twin_collision G q hq reg t hne ht).trans ?_
  have ht' : t = Nat.clog q (Fintype.card V)-1 + (j+1) := by unfold t; omega
  calc
    _ = (q:ℝ)^(Nat.clog q (Fintype.card V)-1) * collision G q t u * (q:ℝ)^(j+1) := by
      conv_lhs => lhs; rw [ht', pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (by unfold collision; positivity)) (by positivity)

end Window
