module

public import EdgeWalk
public import Window

@[expose] public section

/-! Rescaled two-step differences on a symmetric companion eigenmode.
The two extreme eigenvalues can include reversal modes as well as lifts.
-/
noncomputable section
namespace Window
open Finset

/- The Chebyshev recurrence and the conserved energy also cover x = ±1. -/
private def U (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => 2*x*U x (n+1) - U x n

private def T (x : ℝ) (n : ℕ) : ℝ := U x (n+1) - x * U x n

private theorem T_step (x : ℝ) (n : ℕ) :
    T x (n+2) = 2*x*T x (n+1) - T x n := by
  unfold T
  rw [U.eq_3 x (n+1), U.eq_3 x n]
  ring

private theorem T_bound (x : ℝ) (hx : x^2 ≤ 1) (n : ℕ) : |T x n| ≤ 1 := by
  have h := conserve x (U x) (U.eq_3 x) n
  simp only [energy, U] at h
  have hsq : (T x n)^2 ≤ 1 := by
    unfold T
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (U x n))]
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    (by rw [sq_abs, one_pow]; exact hsq)

private theorem mode_delta (x : ℝ) (z : ℕ → ℝ)
    (step : ∀ n, z (n+2) = 2*x*z (n+1) - z n) (t : ℕ) :
    z (t+2) - z t = -(2*T x t)*z 0 + 2*T x (t+1)*z 1 := by
  induction t generalizing z with
  | zero =>
    rw [step]
    simp only [T, U]
    ring
  | succ t ih =>
    have h := ih (fun n => z (n+1)) (fun n => step (n+1))
    change z (t+1+2) - z (t+1) = -(2*T x t)*z 1 + 2*T x (t+1)*z 2 at h
    rw [h, step 0, T_step]
    ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (q : ℕ)

private theorem out_mode (reg : G.IsRegularOfDegree (q+1)) {l : ℝ} {φ : Arc G → ℝ}
    (he : ∀ e, K G q φ e = l * φ e) :
    Eig G l (outSum G φ) := by
  intro v
  rw [← outSum_K G q reg, show K G q φ = fun e => l * φ e from funext he,
    outSum_mul]

private theorem in_mode (reg : G.IsRegularOfDegree (q+1)) {l : ℝ} {φ : Arc G → ℝ}
    (he : ∀ e, K G q φ e = l * φ e) :
    Eig G l (inSum G φ) := by
  rw [show inSum G φ = outSum G (fun e => φ (rev G e)) from
    (funext (outSum_rev G φ)).symm]
  apply out_mode G q reg
  intro e
  rw [← he, K, K, inSum_rev, outSum_rev, add_comm]
  rfl

private theorem mode_bound (reg : G.IsRegularOfDegree (q+1)) (ram : Ramanujan G q)
    {l : ℝ} {φ : Arc G → ℝ} (hne : φ ≠ 0) (he : ∀ e, K G q φ e = l * φ e)
    (hp : l ≠ (q:ℝ)+1) (hm : l ≠ -((q:ℝ)+1)) : |l| ≤ 2 * Real.sqrt q := by
  apply ram l _ hp hm
  by_cases ho : outSum G φ = 0
  · by_cases hi : inSum G φ = 0
    · exfalso
      apply hne
      funext e
      have h := he e
      have h' := he (rev G e)
      simp only [K, ho, hi, Pi.zero_apply, rev_rev, zero_add, zero_sub] at h h'
      have hz : (l^2 - ((q:ℝ)+1)^2) * φ e = 0 := by
        linear_combination -l * h + ((q:ℝ)+1) * h'
      exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr
        (fun hsq => (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).elim hp hm))
    · exact eig_hasEigenvalue G (in_mode G q reg he) hi
  · exact eig_hasEigenvalue G (out_mode G q reg he) ho

private theorem mode_recurrence (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    {l : ℝ} {φ : Arc G → ℝ} (he : ∀ e, K G q φ e = l * φ e)
    (e : Arc G) (t : ℕ) :
    (q:ℝ) * edgeLaw G q (t+2) e φ =
      l * edgeLaw G q (t+1) e φ - edgeLaw G q t e φ := by
  have h : (q:ℝ) • B G q (B G q φ) = l • B G q φ - φ := by
    funext d
    rw [Pi.smul_apply, smul_eq_mul, B_quad G q hq reg,
      show K G q φ = fun e => l * φ e from funext he,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, B, outSum_mul, B]
    ring
  have ht := congrArg (edgeLaw G q t e) h
  rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul] at ht
  exact ht

private theorem ordinary_mode (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (ram : Ramanujan G q) (t : ℕ) {l : ℝ} {φ : Arc G → ℝ} (hne : φ ≠ 0)
    (he : ∀ e, K G q φ e = l * φ e)
    (hp : l ≠ (q:ℝ)+1) (hm : l ≠ -((q:ℝ)+1)) :
    ∃ a b : ℝ, |a| ≤ 2 ∧ |b| ≤ 2 * Real.sqrt q ∧ ∀ e,
      (Real.sqrt q)^(t+2) * (edgeLaw G q (t+2) e φ - edgeRef G q (t+2) e φ) -
      (Real.sqrt q)^t * (edgeLaw G q t e φ - edgeRef G q t e φ) =
        a * φ e + b * B G q φ e := by
  let r := Real.sqrt q
  let x := l / (2*r)
  have hpos : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hrsq : r^2 = q := Real.sq_sqrt hpos.le
  have hx : x^2 ≤ 1 := by
    have h : |x| ≤ 1 := by
      unfold x
      rw [abs_div, abs_of_pos (by positivity : 0 < 2*r),
        div_le_one (by positivity)]
      exact mode_bound G q reg ram hne he hp hm
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg x) h 2
  have hl : 2*x*r = l := by unfold x; field_simp
  have href (n : ℕ) (e : Arc G) : edgeRef G q n e φ = 0 := by
    rw [edgeRef_apply, ref_other G q reg n _ (out_mode G q reg he) hp hm, zero_div]
  refine ⟨-(2*T x t), 2*r*T x (t+1), ?_, ?_, ?_⟩
  · rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [T_bound x hx t]
  · rw [abs_mul, abs_of_pos (by positivity : 0 < 2*r)]
    exact mul_le_of_le_one_right (by positivity) (T_bound x hx _)
  · intro e
    let z := fun n => r^n * edgeLaw G q n e φ
    have step (n : ℕ) : z (n+2) = 2*x*z (n+1) - z n := by
      unfold z
      rw [pow_add, hrsq, mul_assoc, mode_recurrence G q hq reg he, ← hl,
        pow_succ]
      ring
    have hz := mode_delta x z step t
    have h0 : z 0 = φ e := by simp [z, edgeLaw_zero]
    have h1 : z 1 = r * B G q φ e := by
      change r^1 * edgeLaw G q 0 e (B G q φ) = _
      rw [pow_one, edgeLaw_zero]
    rw [h0, h1] at hz
    rw [href, href, sub_zero, sub_zero]
    exact hz.trans (by unfold r; ring)

/- For an extreme companion eigenvalue, the incoming and outgoing sums
are extreme adjacency eigenfunctions. Testing their signed difference
against the edge function itself shows that this difference vanishes. -/
private theorem extreme_sums (reg : G.IsRegularOfDegree (q+1))
    {s : ℝ} (hs : s^2 = 1) {φ : Arc G → ℝ}
    (he : ∀ e, K G q φ e = s * ((q:ℝ)+1) * φ e) (v : V) :
    inSum G φ v = s * outSum G φ v := by
  let δ := fun w => inSum G φ w - s * outSum G φ w
  have hδ (e : Arc G) : δ e.val.2 = s * δ e.val.1 := by
    unfold δ
    rw [eig_edge G q reg hs (in_mode G q reg he) e.property,
      eig_edge G q reg hs (out_mode G q reg he) e.property]
    ring
  have h₁ : (∑ w, δ w * outSum G φ w) = ∑ e : Arc G, δ e.val.1 * φ e := by
    simp only [outSum, mul_sum, mul_ite_zero]
    rw [sum_comm]
    simp
  have h₂ : (∑ w, δ w * inSum G φ w) = ∑ e : Arc G, δ e.val.2 * φ e := by
    simp only [inSum, mul_sum, mul_ite_zero]
    rw [sum_comm]
    simp
  have h : ∑ w, (δ w)^2 = 0 := by
    calc
      _ = (∑ w, δ w * inSum G φ w) - s * ∑ w, δ w * outSum G φ w := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by unfold δ; ring
      _ = 0 := by
        rw [h₁, h₂, mul_sum, sub_eq_zero]
        exact sum_congr rfl fun e _ => by rw [hδ, mul_assoc]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun w _ => sq_nonneg (δ w))).mp h v (mem_univ v)))

private theorem edgeLaw_eigen {f : Arc G → ℝ} {c : ℝ}
    (hf : ∀ e, B G q f e = c * f e) (n : ℕ) (e : Arc G) :
    edgeLaw G q n e f = c^n * f e := by
  induction n with
  | zero => simp [edgeLaw_zero]
  | succ n ih =>
    rw [edgeLaw_next, show B G q f = c • f from funext hf, map_smul, smul_eq_mul,
      ih, pow_succ]
    ring

private theorem extreme_split (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    {s : ℝ} (hs : s^2 = 1) {φ : Arc G → ℝ}
    (he : ∀ e, K G q φ e = s * ((q:ℝ)+1) * φ e)
    (P : Arc G → ℝ) (hP : ∀ e, P e = outSum G φ e.val.1 / ((q:ℝ)+1)) :
    (∀ e, B G q P e = s * P e) ∧
    (∀ e, B G q (φ-P) e = (s / q) * (φ - P) e) := by
  have hpos : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hO (e : Arc G) := eig_edge G q reg hs (out_mode G q reg he) e.property
  have h₁ (e : Arc G) : B G q P e = s * P e := by
    rw [B, hP e, hP (rev G e), funext hP,
      outSum_tail G q reg (fun v => outSum G φ v / ((q:ℝ)+1))]
    simp only [rev, hO e]
    field_simp
    ring
  refine ⟨h₁, ?_⟩
  intro e
  have h₂ : B G q (φ-P) e = B G q φ e - B G q P e := by
    simp only [B, Pi.sub_def, outSum_sub]
    ring
  have hk := he e
  rw [K, hO, extreme_sums G q reg hs he] at hk
  rw [h₂, h₁, Pi.sub_apply, hP, B, hO]
  field_simp
  linear_combination hk

private theorem extreme_mode (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (t : ℕ) {s : ℝ} (hs : s^2 = 1) {φ : Arc G → ℝ}
    (he : ∀ e, K G q φ e = s * ((q:ℝ)+1) * φ e) :
    ∃ a b : ℝ, |a| ≤ 2 ∧ |b| ≤ 2 * Real.sqrt q ∧ ∀ e,
      (Real.sqrt q)^(t+2) * (edgeLaw G q (t+2) e φ - edgeRef G q (t+2) e φ) -
      (Real.sqrt q)^t * (edgeLaw G q t e φ - edgeRef G q t e φ) =
        a * φ e + b * B G q φ e := by
  let P : Arc G → ℝ := fun e => outSum G φ e.val.1 / ((q:ℝ)+1)
  obtain ⟨hp, hr⟩ := extreme_split G q hq reg hs he P (fun _ => rfl)
  have href (n : ℕ) (e : Arc G) : edgeRef G q n e φ = s^n * P e := by
    have ho := out_mode G q reg he
    unfold P
    rw [edgeRef_apply, ← mul_div_assoc]
    rcases sq_eq_one_iff.mp hs with h | h
    · subst s
      rw [one_mul] at ho
      rw [one_pow, one_mul, ref_plus G q reg conn n _ ho]
    · subst s
      rw [neg_one_mul] at ho
      rw [ref_minus G q reg conn n _ ho]
  have hlaw (n : ℕ) (e : Arc G) :
      edgeLaw G q n e φ - edgeRef G q n e φ = (s/q)^n * (φ-P) e := by
    rw [href, ← edgeLaw_eigen G q hp n e, ← map_sub]
    exact edgeLaw_eigen G q hr n e
  let c := Real.sqrt q * (s/q)
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < (q:ℝ) := by linarith
  have hc : c^2 = 1 / q := by
    unfold c
    rw [mul_pow, Real.sq_sqrt hpos.le, div_pow, hs]
    field_simp
  have hct : |c^t| ≤ 1 := by
    rw [abs_pow]
    apply pow_le_one₀ (abs_nonneg _)
    rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1), sq_abs, hc, one_pow,
      div_le_one hpos]
    linarith
  refine ⟨-(c^t), c^t*s, ?_, ?_, ?_⟩
  · rw [abs_neg]
    linarith
  · have hrq : 1 ≤ Real.sqrt q := by
      nlinarith only [Real.sq_sqrt hpos.le, Real.sqrt_nonneg (q:ℝ), hq']
    have habs : |s| = 1 := by rcases sq_eq_one_iff.mp hs with h | h <;> simp [h]
    rw [abs_mul, habs, mul_one]
    linarith
  · intro e
    have hB : s * B G q φ e = 1 / q * (φ - P) e + P e := by
      have h := hlaw 1 e
      rw [href, pow_one, pow_one, edgeLaw_next, edgeLaw_zero] at h
      rw [sub_eq_iff_eq_add.mp h]
      field_simp
      linear_combination ((φ - P) e + (q:ℝ)*P e) * hs
    rw [hlaw, hlaw, ← mul_assoc, ← mul_pow, ← mul_assoc, ← mul_pow,
      show Real.sqrt q * (s/q) = c from rfl, pow_add, hc, mul_assoc (c^t) s, hB, Pi.sub_apply]
    ring

/-- On each companion mode the centered two-step difference is a bounded
linear combination of the mode and its one-step transition. -/
theorem edge_modes (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (t : ℕ) (l : ℝ)
    (φ : Arc G → ℝ) (hne : φ ≠ 0) (he : ∀ e, K G q φ e = l * φ e) :
    ∃ a b : ℝ, |a| ≤ 2 ∧ |b| ≤ 2 * Real.sqrt q ∧ ∀ e,
      (Real.sqrt q)^(t+2) * (edgeLaw G q (t+2) e φ - edgeRef G q (t+2) e φ) -
      (Real.sqrt q)^t * (edgeLaw G q t e φ - edgeRef G q t e φ) =
        a * φ e + b * B G q φ e := by
  by_cases hp : l = (q:ℝ)+1
  · apply extreme_mode G q hq reg conn t (s := 1) (by norm_num)
    simpa only [hp, one_mul] using he
  by_cases hm : l = -((q:ℝ)+1)
  · apply extreme_mode G q hq reg conn t (s := -1) (by norm_num)
    simpa only [hm, neg_one_mul] using he
  exact ordinary_mode G q hq reg ram t hne he hp hm

end Window
