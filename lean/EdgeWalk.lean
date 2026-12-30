module

public import Walk
public import Parity
public import EdgeBasis
public import Window

@[expose] public section

/-!
The law of the directed-edge walk as a power of the transition operator.
The reference measure uses the parity of the tail.
-/
noncomputable section
namespace Window
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

/-- The tail flips colour at every transition of each individual trajectory. -/
theorem edgePaths_tail_color (t : ℕ) (a v : V) (h : G.Adj a v)
    (p : Route V t) (hp : p ∈ edgePaths G t a v) :
    color G (finalPair t p).1 = (-1:ℝ)^t * color G a := by
  induction t generalizing a v with
  | zero =>
    rw [edgePaths, mem_singleton] at hp
    subst p
    rw [pow_zero, one_mul]
    rfl
  | succ t ih =>
    rw [edgePaths, mem_sigma] at hp
    have hw := (G.mem_neighborFinset v p.1).mp (mem_erase.mp hp.1).2
    rw [finalPair, ih v p.1 hw p.2 hp.2, color_adj G h, pow_succ]
    ring

/-- The endpoint of each admissible vertex trajectory has the required parity. -/
theorem vertexPaths_color (t : ℕ) (v : V) (p : Route V t) (hp : p ∈ vertexPaths G t v) :
    color G (finalPair t p).2 = (-1:ℝ)^t * color G v := by
  cases t with
  | zero =>
    rw [vertexPaths, mem_singleton] at hp
    subst p
    rw [pow_zero, one_mul]
    rfl
  | succ t =>
    rw [vertexPaths, mem_sigma] at hp
    have h := (G.mem_neighborFinset v p.1).mp hp.1
    rw [finalPair, color_adj G (finalPair_adj G t v p.1 h p.2 hp.2),
      edgePaths_tail_color G t v p.1 h p.2 hp.2, pow_succ]
    ring

private def edgeTransition : (Arc G → ℝ) →ₗ[ℝ] (Arc G → ℝ) where
  toFun := B G q
  map_add' f g := by
    funext e
    simp only [B, outSum, Pi.add_apply, ite_add_zero, sum_add_distrib]
    ring
  map_smul' c f := by
    funext e
    simp only [B, outSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      ← mul_ite_zero, ← mul_sum]
    ring

/-- Iterate the non-backtracking transition on functions of directed edges. -/
def edgeLaw (t : ℕ) (e : Arc G) : (Arc G → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (B G q)^[t] f e
  map_add' f g := by
    induction t generalizing f g with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply]
      rw [show B G q (f + g) = B G q f + B G q g from (edgeTransition G q).map_add f g, ih]
  map_smul' c f := by
    induction t generalizing f with
    | zero => rfl
    | succ t ih =>
      simp only [Function.iterate_succ_apply]
      rw [show B G q (c • f) = c • B G q f from (edgeTransition G q).map_smul c f, ih]

theorem edgeLaw_zero (e : Arc G) (f : Arc G → ℝ) :
    edgeLaw G q 0 e f = f e := rfl

theorem edgeLaw_next (t : ℕ) (e : Arc G) (f : Arc G → ℝ) :
    edgeLaw G q (t+1) e f = edgeLaw G q t e (B G q f) := rfl

/-- Agreement with the law obtained by counting the explicit trajectories. -/
theorem edgeLaw_eq_edgeWalk (t : ℕ) (e : Arc G) (F : V × V → ℝ) :
    edgeLaw G q t e (fun d => F d.val) = edgeWalk G q t e.val.1 e.val.2 F := by
  induction t generalizing e with
  | zero => rw [edgeLaw_zero, edgeWalk_zero]
  | succ t ih =>
    change (B G q)^[t+1] (fun d => F d.val) e = _
    rw [Function.iterate_succ_apply', edgeWalk_next]
    change B G q (fun d => edgeLaw G q t d (fun x => F x.val)) e = _
    simp_rw [ih]
    rw [B, outSum_pair G (fun a v => edgeWalk G q t a v F),
      sum_erase_eq_sub ((G.mem_neighborFinset e.val.2 e.val.1).mpr e.property.symm)]
    rfl

theorem edgeLaw_const (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) (e : Arc G) (c : ℝ) : edgeLaw G q t e (fun _ => c) = c := by
  have : 0 < q := by omega
  rw [edgeLaw_eq_edgeWalk G q t e (fun _ => c), edgeWalk_uniform G q reg t _ _ e.property,
    sum_const, nsmul_eq_mul, edgePaths_card G q reg t _ _ e.property,
    mul_div_cancel_left₀ _ (by positivity)]

theorem edgeLaw_prob (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) (e : Arc G) (S : Finset (Arc G)) :
    edgeLaw G q t e (ind S) ∈ Set.Icc (0:ℝ) 1 := by
  have eq : ind S = fun d => ind (S.image Subtype.val) d.val := by
    funext d
    simp [ind, d.property]
  rw [eq, edgeLaw_eq_edgeWalk]
  exact edgeWalk_prob G q hq reg t _ _ e.property _

theorem edgeLaw_support (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) (e : Arc G) :
    ∃ S : Finset (Arc G), S.card ≤ q^t ∧ edgeLaw G q t e (ind S) = 1 := by
  obtain ⟨T, hc, _, hT⟩ := edgeWalk_support G q hq reg t _ _ e.property
  let S := univ.filter fun d : Arc G => d.val ∈ T
  refine ⟨S, ?_, ?_⟩
  · rw [← card_image_of_injective S Subtype.val_injective]
    exact (card_le_card (image_subset_iff.mpr fun _ hd => (mem_filter.mp hd).2)).trans hc
  · have eq : ind S = fun d => ind T d.val := by funext d; simp [ind, S]
    rw [eq, edgeLaw_eq_edgeWalk, hT]

private theorem by_tail (g : V → ℝ) (f : Arc G → ℝ) :
    (∑ v, g v * outSum G f v) = ∑ d : Arc G, g d.val.1 * f d := by
  simp only [outSum, mul_sum, mul_ite_zero]
  rw [sum_comm]
  simp

theorem arc_card (reg : G.IsRegularOfDegree (q+1)) :
    Fintype.card (Arc G) = Fintype.card V * (q+1) := by
  have h := by_tail G (fun _ => 1) (fun _ => 1)
  simp only [outSum_tail G q reg (fun _ => 1), one_mul, mul_one,
    sum_const, card_univ, nsmul_eq_mul] at h
  exact_mod_cast h.symm

/-- Tail distributed as in the vertex reference law, followed by a uniform edge. -/
def edgeRef (t : ℕ) (e : Arc G) : (Arc G → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ d : Arc G, weight G t e.val.1 d.val.1 * f d) /
    ((Fintype.card V:ℝ) * ((q:ℝ)+1))
  map_add' f g := by simp [mul_add, sum_add_distrib, add_div]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← mul_div_assoc, mul_sum]
    apply congrArg (· / ((Fintype.card V:ℝ) * ((q:ℝ)+1)))
    exact sum_congr rfl fun _ _ => by ring

theorem edgeRef_apply (t : ℕ) (e : Arc G) (f : Arc G → ℝ) :
    edgeRef G q t e f = ref G t e.val.1 (outSum G f) / ((q:ℝ)+1) := by
  change (∑ d : Arc G, weight G t e.val.1 d.val.1 * f d) / _ =
    ((∑ v, weight G t e.val.1 v * outSum G f v) / (Fintype.card V:ℝ)) / _
  rw [by_tail, div_div]

theorem edgeRef_const (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) (e : Arc G) (c : ℝ) : edgeRef G q t e (fun _ => c) = c := by
  have : Nonempty V := ⟨e.val.1⟩
  rw [edgeRef_apply]
  change ((∑ v, weight G t e.val.1 v * outSum G (fun _ => c) v) /
    (Fintype.card V:ℝ)) / ((q:ℝ)+1) = c
  simp only [outSum_tail G q reg (fun _ => c), ← sum_mul]
  rw [weight_sum G q reg, mul_div_cancel_left₀ _ (by positivity),
    mul_div_cancel_left₀ _ (by positivity)]

theorem edgeRef_ind (t : ℕ) (e : Arc G) (S : Finset (Arc G)) :
    edgeRef G q t e (ind S) =
      (∑ d ∈ S, weight G t e.val.1 d.val.1) / ((Fintype.card V:ℝ) * ((q:ℝ)+1)) := by
  change (∑ d : Arc G, weight G t e.val.1 d.val.1 * ind S d) / _ = _
  simp [ind]

theorem edgeRef_prob (reg : G.IsRegularOfDegree (q+1))
    (t : ℕ) (e : Arc G) (S : Finset (Arc G)) :
    edgeRef G q t e (ind S) ∈ Set.Icc (0:ℝ) 1 := by
  rw [edgeRef_ind]
  constructor
  · exact div_nonneg (sum_nonneg fun _ _ => (weight_bounds G t e.val.1 _).1) (by positivity)
  · calc
      _ ≤ edgeRef G q t e (ind univ) := by
        rw [edgeRef_ind]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
          (weight_bounds G t e.val.1 _).1
      _ = 1 := by
        rw [show ind (@univ (Arc G) _) = fun _ => 1 by funext d; simp [ind],
          edgeRef_const G q reg]

theorem edgeRef_bound (t : ℕ) (e : Arc G) (S : Finset (Arc G)) :
    edgeRef G q t e (ind S) ≤ 2 * S.card / ((Fintype.card V:ℝ)*((q:ℝ)+1)) := by
  rw [edgeRef_ind]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sum_le_sum (s := S) fun d _ => (weight_bounds G t e.val.1 d.val.1).2).trans
    (by simp [mul_comm])

end Window
