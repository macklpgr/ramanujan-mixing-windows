module

public import Vertex

@[expose] public section

/-! The regular vertex theorem, with worst-start event total variation. -/
noncomputable section
namespace Window
open Finset Filter Topology
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Center by the full-space mean, even when the reference law is on one side. -/
def centered (S : Finset V) : V → ℝ :=
  ind S - fun _ => (S.card : ℝ) / Fintype.card V

theorem centered_sq [Nonempty V] (S : Finset V) :
    (∑ v, centered S v ^ 2) ≤ (Fintype.card V : ℝ) / 4 := by
  have h1 : ∑ v, ind S v = (S.card : ℝ) := by
    simp only [ind, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  have h2 : ∑ v, ind S v ^ 2 = (S.card : ℝ) := by
    simpa only [ind, ite_pow, one_pow, zero_pow (by decide : 2 ≠ 0)] using h1
  simp only [centered, Pi.sub_apply, sub_sq, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, h1, h2, sum_const, card_univ, nsmul_eq_mul]
  have hn : (0:ℝ) < Fintype.card V := by positivity
  field_simp
  nlinarith only [sq_nonneg ((Fintype.card V:ℝ) - 2 * S.card)]

variable (G : SimpleGraph V) [DecidableRel G.Adj] (q : ℕ)

def vertexTV (t : ℕ) : ℝ :=
  sSup (Set.range fun p : V × Finset V =>
    |walk G q t p.1 (ind p.2) - ref G t p.1 (ind p.2)|)

theorem vertex_event (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (m : ℕ)
    (hm : Nat.clog q (Fintype.card V) ≤ m) (k : ℕ) (v : V) (S : Finset V) :
    |walk G q (m+2*k) v (ind S) - ref G (m+2*k) v (ind S)| ≤
      (1+k : ℝ)/(q:ℝ)^k := by
  have : Nonempty V := conn.nonempty
  obtain ⟨x, a, φ, z, hx, hz, ho, hs, ha, hc, hf⟩ :=
    vertex_expansion G q hq reg conn ram v
  have hb : ∑ i, coeff (φ i) (centered S) ^ 2 ≤ (Fintype.card V:ℝ) / 4 :=
    (hc _).le.trans (centered_sq S)
  let err := fun t => walk G q t v (ind S) - ref G t v (ind S)
  have hprob (t : ℕ) : |err t| ≤ 1 := by
    obtain ⟨a₁, a₂⟩ := walk_prob G q hq reg t v S
    obtain ⟨b₁, b₂⟩ := ref_prob G q reg t v S
    unfold err
    rw [abs_le]
    constructor <;> linarith
  have hex (t : ℕ) : (Real.sqrt q)^t * err t =
      ∑ i, a i * coeff (φ i) (centered S) * z i t := by
    let c : V → ℝ := fun _ => (S.card:ℝ) / Fintype.card V
    have he : Eig G ((q:ℝ)+1) c := by
      intro u
      simp [c, SimpleGraph.card_neighborFinset_eq_degree, reg.degree_eq]
    have hw := walk_trivial G q hq reg (f := c) 1 (by norm_num) (by simpa using he) t v
    rw [← hf, show centered S = ind S - c from rfl, map_sub, map_sub,
      ref_plus G q reg conn t v he, hw, one_pow, one_mul, sub_sub_sub_cancel_right]
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have u := window x a (fun i => coeff (φ i) (centered S)) z q (Real.sqrt q)
    (Fintype.card V) (by linarith) (Real.one_le_sqrt.mpr hq') (by positivity)
    hx hz ho hs ha hb err hprob hex m k (base_le _ _ _ hq hm)
  rwa [pow_mul, Real.sq_sqrt (by positivity : (0:ℝ) ≤ q)] at u

theorem vertex_upper (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (ram : Ramanujan G q) (m : ℕ)
    (hm : m = Nat.clog q (Fintype.card V) ∨ m = Nat.clog q (Fintype.card V)+1)
    (k : ℕ) : vertexTV G q (m+2*k) ≤ (1+k : ℝ)/(q:ℝ)^k := by
  have : Nonempty V := conn.nonempty
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨⟨v,S⟩, rfl⟩
  exact vertex_event G q hq reg conn ram m (by omega) k v S

theorem vertex_lower (hq : 2 ≤ q) (reg : G.IsRegularOfDegree (q+1))
    (conn : G.Connected) (t : ℕ) (ht : 1 ≤ t) :
    1 - 2*((q:ℝ)+1)*(q:ℝ)^(t-1) / Fintype.card V ≤ vertexTV G q t := by
  obtain ⟨v⟩ := conn.nonempty
  obtain _ | t := t
  · omega
  obtain ⟨S, hS, hw⟩ := walk_support G q hq reg t v
  refine le_trans ?_ (le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self (v,S)))
  change _ ≤ |walk G q (t+1) v (ind S) - ref G (t+1) v (ind S)|
  rw [hw, Nat.add_sub_cancel]
  apply le_trans _ (le_abs_self _)
  apply sub_le_sub_left
  apply (ref_bound G (t+1) v S).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (by norm_num)

/-- A numerical window lemma. The offset is chosen before the size,
distance function or observation time. No time monotonicity is used. -/
theorem width_exists (q : ℕ) (hq : 2 ≤ q) (A B ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ (N : ℕ) (D : ℕ → ℝ),
      (∀ t : ℕ, 1 - A*(q:ℝ)^t / N ≤ D t) →
      (∀ m, m = Nat.clog q N ∨ m = Nat.clog q N + 1 →
        ∀ k : ℕ, D (m+2*k) ≤ (1+B*k)/(q:ℝ)^k) →
      ∀ t, (t + L ≤ Nat.clog q N → 1 - ε ≤ D t) ∧
        (Nat.clog q N + L ≤ t → D t ≤ ε) := by
  have h : (1:ℝ) < q := by exact_mod_cast hq
  have hlim : Tendsto (fun k : ℕ => (1+B*k)/(q:ℝ)^k) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 0 h
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 h
    simpa only [pow_zero, pow_one, add_div, mul_div_assoc, mul_zero, add_zero]
      using h0.add (h1.const_mul B)
  obtain ⟨H,hH⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  obtain ⟨W,hW⟩ := (tendsto_pow_atTop_atTop_of_one_lt h).eventually
    (eventually_ge_atTop (A/ε)) |>.exists
  refine ⟨W+1+2*H, ?_⟩
  intro N D lo hi t
  constructor
  · intro ht
    have hn : (q:ℝ)^(t+W) < N := by
      exact_mod_cast (Nat.pow_lt_of_lt_clog (show t+W < Nat.clog q N by omega))
    have hp : 0 < (N:ℝ) := lt_trans (by positivity) hn
    apply le_trans _ (lo t)
    apply sub_le_sub_left
    rw [div_le_iff₀ hp, mul_comm A]
    rw [pow_add] at hn
    calc
      _ ≤ (q:ℝ)^t * ((q:ℝ)^W * ε) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).mp hW) (by positivity)
      _ ≤ _ := by rw [← mul_assoc, mul_comm ε]; exact mul_le_mul_of_nonneg_right hn.le hε.le
  · intro ht
    let k := (t - Nat.clog q N) / 2
    have hk : H ≤ k := by unfold k; omega
    let m := t - 2*k
    have hm : m = Nat.clog q N ∨ m = Nat.clog q N + 1 := by unfold m k; omega
    have he : t = m + 2*k := by unfold m k; omega
    rw [he]
    exact (hi m hm k).trans (hH k hk).le

universe u
theorem vertex_window (q : ℕ) (hq : 2 ≤ q) (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.IsRegularOfDegree (q+1) → G.Connected → Ramanujan G q →
      ∀ t, (t + L ≤ Nat.clog q (Fintype.card V) → 1 - ε ≤ vertexTV G q t) ∧
        (Nat.clog q (Fintype.card V) + L ≤ t → vertexTV G q t ≤ ε) := by
  obtain ⟨L,hL⟩ := width_exists q hq (2*((q:ℝ)+1)) 1 ε hε
  refine ⟨L, ?_⟩
  intro V _ _ G _ reg conn ram
  apply hL
  · intro t
    obtain ⟨v⟩ := conn.nonempty
    cases t with
    | zero =>
      refine le_trans ?_ (le_csSup (Set.finite_range _).bddAbove
        (Set.mem_range_self (v, ({v} : Finset V))))
      change _ ≤ |walk G q 0 v (ind {v}) - ref G 0 v (ind {v})|
      rw [walk_zero, show ind {v} v = 1 by simp [ind], pow_zero, mul_one]
      apply le_trans _ (le_abs_self _)
      apply sub_le_sub_left
      apply (ref_bound G 0 v {v}).trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      simp
    | succ t =>
      apply le_trans _ (vertex_lower G q hq reg conn _ (by omega))
      apply sub_le_sub_left
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q by omega)) (by omega)
  · intro m hm k
    simpa using vertex_upper G q hq reg conn ram m hm k

end Window
