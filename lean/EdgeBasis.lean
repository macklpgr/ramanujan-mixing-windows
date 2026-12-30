module

public import Spectrum

@[expose] public section

/-! The directed-edge transition and its symmetric companion. -/
noncomputable section
namespace Window
open Finset

variable {V : Type*} (G : SimpleGraph V)

abbrev Arc := {p : V × V // G.Adj p.1 p.2}

def rev (e : Arc G) : Arc G := ⟨(e.val.2, e.val.1), e.property.symm⟩

@[simp] theorem rev_rev (e : Arc G) : rev G (rev G e) = e := rfl

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

def outSum (f : Arc G → ℝ) (v : V) : ℝ :=
  ∑ e : Arc G, if e.val.1 = v then f e else 0

def inSum (f : Arc G → ℝ) (v : V) : ℝ :=
  ∑ e : Arc G, if e.val.2 = v then f e else 0

variable (q : ℕ)

def B (f : Arc G → ℝ) (e : Arc G) : ℝ :=
  (outSum G f e.val.2 - f (rev G e)) / (q : ℝ)

def K (f : Arc G → ℝ) (e : Arc G) : ℝ :=
  outSum G f e.val.2 + inSum G f e.val.1 - ((q : ℝ)+1) * f (rev G e)

theorem outSum_pair (g : V → V → ℝ) (v : V) :
    outSum G (fun e => g e.val.1 e.val.2) v = ∑ w ∈ G.neighborFinset v, g v w := by
  rw [outSum, ← sum_filter]
  refine sum_bij (fun e _ => e.val.2) ?_ ?_ ?_ ?_
  · intro e he
    rw [G.mem_neighborFinset, ← (mem_filter.mp he).2]
    exact e.property
  · intro e he e' he' h
    exact Subtype.ext (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) h)
  · intro w hw
    exact ⟨⟨(v,w), (G.mem_neighborFinset v w).mp hw⟩, by simp, rfl⟩
  · intro e he
    rw [(mem_filter.mp he).2]

theorem outSum_tail (reg : G.IsRegularOfDegree (q+1)) (g : V → ℝ) (v : V) :
    outSum G (fun e => g e.val.1) v = ((q : ℝ)+1) * g v := by
  rw [outSum_pair G (fun a _ => g a), sum_const, G.card_neighborFinset_eq_degree, reg v]
  simp

theorem outSum_head (g : V → ℝ) (v : V) :
    outSum G (fun e => g e.val.2) v = ∑ w ∈ G.neighborFinset v, g w :=
  outSum_pair G (fun _ b => g b) v

omit [DecidableEq V] in
theorem sum_rev (f : Arc G → ℝ) :
    (∑ e, f (rev G e)) = ∑ e, f e :=
  Equiv.sum_comp (Equiv.mk (rev G) (rev G) (rev_rev G) (rev_rev G)) f

theorem inSum_rev (f : Arc G → ℝ) (v : V) :
    inSum G (fun e => f (rev G e)) v = outSum G f v :=
  sum_rev G (fun e => if e.val.1 = v then f e else 0)

theorem outSum_rev (f : Arc G → ℝ) (v : V) :
    outSum G (fun e => f (rev G e)) v = inSum G f v :=
  sum_rev G (fun e => if e.val.2 = v then f e else 0)

private def companionMatrix : Matrix (Arc G) (Arc G) ℝ :=
  Matrix.of fun e w =>
    (if w.val.1 = e.val.2 then 1 else 0) + (if w.val.2 = e.val.1 then 1 else 0)
    - (if w = rev G e then (q : ℝ)+1 else 0)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem companion_symm : (companionMatrix G q).IsSymm := by
  apply Matrix.IsSymm.ext
  intro e w
  have h : e = rev G w ↔ w = rev G e := by
    constructor <;> intro h <;> rw [h, rev_rev]
  simp only [companionMatrix, Matrix.of_apply, h]
  simp only [eq_comm (a := e.val.1), eq_comm (a := e.val.2), add_comm]

private theorem companion_apply (f : Arc G → ℝ) (e : Arc G) :
    (∑ w, companionMatrix G q e w * f w) = K G q f e := by
  simp [companionMatrix, K, outSum, inSum, sub_mul, add_mul, ite_mul,
    sum_add_distrib, sum_sub_distrib]

/-- Orthogonal decomposition for the symmetric companion of the edge transition. -/
theorem edge_basis_exists :
    ∃ (l : Arc G → ℝ) (φ : Arc G → Arc G → ℝ),
      (∀ i e, K G q (φ i) e = l i * φ i e) ∧
      (∀ i, φ i ≠ 0) ∧
      (∀ e, ∑ i, (φ i e)^2 = 1) ∧
      (∀ f : Arc G → ℝ, (∑ i, (coeff (φ i) f)^2) = ∑ e, (f e)^2) ∧
      (∀ f : Arc G → ℝ, (∑ i, coeff (φ i) f • φ i) = f) ∧
      (∀ c : Arc G → ℝ, (∑ e, (∑ i, c i * φ i e)^2) = ∑ i, (c i)^2) := by
  obtain ⟨l, φ, he, rest⟩ := basis_exists_symm _ (companion_symm G q)
  exact ⟨l, φ, fun i e => (companion_apply G q (φ i) e).symm.trans (he i e), rest⟩

theorem outSum_add (f g : Arc G → ℝ) (v : V) :
    outSum G (fun e => f e + g e) v = outSum G f v + outSum G g v := by
  simp only [outSum, ← sum_filter, sum_add_distrib]

theorem outSum_sub (f g : Arc G → ℝ) (v : V) :
    outSum G (fun e => f e - g e) v = outSum G f v - outSum G g v := by
  simp only [outSum, ← sum_filter, sum_sub_distrib]

theorem outSum_mul (c : ℝ) (f : Arc G → ℝ) (v : V) :
    outSum G (fun e => c * f e) v = c * outSum G f v := by
  simp only [outSum, ← sum_filter, mul_sum]

theorem outSum_K (reg : G.IsRegularOfDegree (q+1)) (f : Arc G → ℝ) (v : V) :
    outSum G (K G q f) v = ∑ w ∈ G.neighborFinset v, outSum G f w := by
  unfold K
  rw [outSum_sub, outSum_add, outSum_head, outSum_tail G q reg, outSum_mul, outSum_rev,
    add_sub_cancel_right]

theorem outSum_B (f : Arc G → ℝ) (v : V) :
    outSum G (B G q f) v =
      ((∑ w ∈ G.neighborFinset v, outSum G f w) - inSum G f v) / (q : ℝ) := by
  unfold B
  simp only [div_eq_inv_mul]
  rw [outSum_mul, outSum_sub, outSum_head, outSum_rev]

theorem B_quad (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (f : Arc G → ℝ) (e : Arc G) :
    (q : ℝ) * B G q (B G q f) e = B G q (K G q f) e - f e := by
  have hpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [B, outSum_B, B, B, outSum_K G q reg, K, rev_rev]
  simp only [rev]
  field_simp
  ring

theorem sum_outSum (f : Arc G → ℝ) :
    (∑ v, outSum G f v) = ∑ e, f e := by
  unfold outSum
  rw [sum_comm]
  simp

theorem sum_tail (reg : G.IsRegularOfDegree (q+1)) (g : V → ℝ) :
    (∑ e : Arc G, g e.val.1) = ((q : ℝ)+1) * ∑ v, g v := by
  rw [← sum_outSum, mul_sum]
  exact sum_congr rfl fun v _ => outSum_tail G q reg g v

theorem sum_head (reg : G.IsRegularOfDegree (q+1)) (g : V → ℝ) :
    (∑ e : Arc G, g e.val.2) = ((q : ℝ)+1) * ∑ v, g v := by
  rw [← sum_rev G (fun e => g e.val.2)]
  exact sum_tail G q reg g

theorem sum_B (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (f : Arc G → ℝ) :
    (∑ e, B G q f e) = ∑ e, f e := by
  have hpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  unfold B
  rw [← sum_div, sum_sub_distrib, sum_head G q reg, sum_outSum, sum_rev]
  field_simp
  ring

/-- Averaging over exactly the q allowed successors is an ℓ² contraction. -/
theorem B_contract (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1)) (f : Arc G → ℝ) :
    (∑ e, (B G q f e)^2) ≤ ∑ e, (f e)^2 := by
  have hpos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  rw [← sum_B G q hq reg (fun e => (f e)^2)]
  apply sum_le_sum
  intro e _
  let s : Finset (Arc G) := univ.filter fun w => w.val.1 = e.val.2
  have he : rev G e ∈ s := by simp [s, rev]
  have hc : ((s.erase (rev G e)).card : ℝ) = (q : ℝ) := by
    have hs : (s.card : ℝ) = (q : ℝ)+1 := by
      simpa only [outSum, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, s]
        using outSum_tail G q reg (fun _ => 1) e.val.2
    rw [card_erase_of_mem he, Nat.cast_sub (card_pos.mpr ⟨_, he⟩), hs]
    simp
  have hav (g : Arc G → ℝ) :
      B G q g e = (∑ w ∈ s.erase (rev G e), g w) / (q : ℝ) := by
    rw [B, outSum, ← sum_filter, sum_erase_eq_sub he]
  rw [hav, hav, div_pow, sq, div_le_div_iff₀ (by positivity) hpos]
  have hcs := sum_mul_sq_le_sq_mul_sq (s.erase (rev G e)) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hc] at hcs
  simpa only [sq, mul_assoc, mul_comm, mul_left_comm] using
    mul_le_mul_of_nonneg_right hcs hpos.le

end Window
