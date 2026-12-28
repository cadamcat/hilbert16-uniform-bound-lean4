import Hilbert16.Preparation.Statements
import Hilbert16.SetCells.Reduced.AddStep
import Hilbert16.SetCells.Reduced.Defs
import Hilbert16.SetCells.Reduced.Level
import Hilbert16.SetCells.Reduced.Pullback
import Hilbert16.SetCells.Reduced.Writing
import Hilbert16.SetCells.Reduced.WritingOps
/-!
# Sums of prepared writings under dominance
-/

namespace Hilbert16.SetCells.Reduced

open Hilbert16.Preparation Set

variable {n : ℕ}

private def L₁ (M₁ M₂ : ℕ) : Space ((M₁ + M₂) + 1) →L[ℝ] Space M₁ :=
  (lbCLM M₁ M₂).comp (lbCLM (M₁ + M₂) 1)

private def L₂ (M₁ M₂ : ℕ) : Space ((M₁ + M₂) + 1) →L[ℝ] Space M₂ :=
  (rbCLM M₁ M₂).comp (lbCLM (M₁ + M₂) 1)

private def L₃ (M₁ M₂ : ℕ) : Space ((M₁ + M₂) + 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp (rbCLM (M₁ + M₂) 1)

@[simp] private theorem L₁_apply {M₁ M₂ : ℕ} (u₁ : Space M₁) (u₂ : Space M₂) (w : ℝ) :
    L₁ M₁ M₂ (Fin.append (Fin.append u₁ u₂) ![w]) = u₁ := by
  simp [L₁, lbCLM_apply]

@[simp] private theorem L₂_apply {M₁ M₂ : ℕ} (u₁ : Space M₁) (u₂ : Space M₂) (w : ℝ) :
    L₂ M₁ M₂ (Fin.append (Fin.append u₁ u₂) ![w]) = u₂ := by
  simp [L₂, lbCLM_apply, rbCLM_apply]

@[simp] private theorem L₃_apply {M₁ M₂ : ℕ} (u₁ : Space M₁) (u₂ : Space M₂) (w : ℝ) :
    L₃ M₁ M₂ (Fin.append (Fin.append u₁ u₂) ![w]) = w := by
  simp [L₃, rbCLM_apply]

private theorem monoArgs_append3 {n M₁ M₂ : ℕ} (θ : Space n → ℝ)
    (c₁ : Fin M₁ → Space n → ℝ) (c₂ : Fin M₂ → Space n → ℝ) (c₃ : Fin 1 → Space n → ℝ)
    (q₁ : Fin M₁ → ℚ) (q₂ : Fin M₂ → ℚ) (q₃ : Fin 1 → ℚ) (z : Space (n + 1)) :
    monoArgs θ (Fin.append (Fin.append c₁ c₂) c₃) (Fin.append (Fin.append q₁ q₂) q₃) z =
      Fin.append (Fin.append (monoArgs θ c₁ q₁ z) (monoArgs θ c₂ q₂ z)) (monoArgs θ c₃ q₃ z) := by
  rw [monoArgs_append, monoArgs_append]

private theorem monoArgs_single {n : ℕ} (θ : Space n → ℝ) (c : Space n → ℝ) (q : ℚ) (z : Space (n + 1)) :
    monoArgs θ ![c] ![q] z = ![c (Fin.init z) * dist₁ θ z ^ (q : ℝ)] := by
  ext i
  fin_cases i
  simp [monoArgs]

private def addUnit {M₁ M₂ : ℕ} (V₁ : Space M₁ → ℝ) (V₂ : Space M₂ → ℝ) (v : Space ((M₁ + M₂) + 1)) : ℝ :=
  V₁ (L₁ M₁ M₂ v) + L₃ M₁ M₂ v * V₂ (L₂ M₁ M₂ v)

private theorem analyticAt_addUnit {M₁ M₂ : ℕ} {V₁ : Space M₁ → ℝ} {V₂ : Space M₂ → ℝ}
    {O₁ : Set (Space M₁)} {O₂ : Set (Space M₂)}
    (hV₁ : AnalyticOnNhd ℝ V₁ O₁) (hV₂ : AnalyticOnNhd ℝ V₂ O₂)
    {v : Space ((M₁ + M₂) + 1)} (hv₁ : L₁ M₁ M₂ v ∈ O₁) (hv₂ : L₂ M₁ M₂ v ∈ O₂) :
    AnalyticAt ℝ (addUnit V₁ V₂) v := by
  refine AnalyticAt.add ?_ (AnalyticAt.mul ?_ ?_)
  · exact (hV₁ _ hv₁).comp ((L₁ M₁ M₂).analyticAt v)
  · exact (L₃ M₁ M₂).analyticAt v
  · exact (hV₂ _ hv₂).comp ((L₂ M₁ M₂).analyticAt v)

private def addO {M₁ M₂ : ℕ} (O₁ : Set (Space M₁)) (O₂ : Set (Space M₂)) (V₁ : Space M₁ → ℝ) (V₂ : Space M₂ → ℝ) :
    Set (Space ((M₁ + M₂) + 1)) :=
  {v | L₁ M₁ M₂ v ∈ O₁ ∧ L₂ M₁ M₂ v ∈ O₂ ∧ 0 < addUnit V₁ V₂ v}

private theorem isOpen_addO {M₁ M₂ : ℕ} {O₁ : Set (Space M₁)} {O₂ : Set (Space M₂)}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) {V₁ : Space M₁ → ℝ} {V₂ : Space M₂ → ℝ}
    (hV₁ : AnalyticOnNhd ℝ V₁ O₁) (hV₂ : AnalyticOnNhd ℝ V₂ O₂) :
    IsOpen (addO O₁ O₂ V₁ V₂) := by
  have hU : IsOpen {v : Space ((M₁ + M₂) + 1) | L₁ M₁ M₂ v ∈ O₁ ∧ L₂ M₁ M₂ v ∈ O₂} :=
    (hO₁.preimage (L₁ M₁ M₂).continuous).inter (hO₂.preimage (L₂ M₁ M₂).continuous)
  have hcont : ContinuousOn (addUnit V₁ V₂) {v | L₁ M₁ M₂ v ∈ O₁ ∧ L₂ M₁ M₂ v ∈ O₂} :=
    fun v hv => (analyticAt_addUnit hV₁ hV₂ hv.1 hv.2).continuousAt.continuousWithinAt
  have hopen := hcont.isOpen_inter_preimage hU (isOpen_Ioi (a := 0))
  have heq : {v | L₁ M₁ M₂ v ∈ O₁ ∧ L₂ M₁ M₂ v ∈ O₂} ∩ (addUnit V₁ V₂) ⁻¹' (Ioi 0) =
      addO O₁ O₂ V₁ V₂ := by
    ext v
    simp [addO, mem_Ioi, and_assoc]
  rwa [heq] at hopen

private theorem addUnit_pos {M₁ M₂ : ℕ} {O₁ : Set (Space M₁)} {O₂ : Set (Space M₂)}
    {V₁ : Space M₁ → ℝ} {V₂ : Space M₂ → ℝ} {v : Space ((M₁ + M₂) + 1)}
    (hv : v ∈ addO O₁ O₂ V₁ V₂) : 0 < addUnit V₁ V₂ v :=
  hv.2.2

private theorem analyticOnNhd_addUnit {M₁ M₂ : ℕ} {O₁ : Set (Space M₁)} {O₂ : Set (Space M₂)}
    {V₁ : Space M₁ → ℝ} {V₂ : Space M₂ → ℝ}
    (hV₁ : AnalyticOnNhd ℝ V₁ O₁) (hV₂ : AnalyticOnNhd ℝ V₂ O₂) :
    AnalyticOnNhd ℝ (addUnit V₁ V₂) (addO O₁ O₂ V₁ V₂) :=
  fun _ hv => analyticAt_addUnit hV₁ hV₂ hv.1 hv.2.1

private theorem dist_rpow_split {n : ℕ} {P : (Space n → ℝ) → Prop}
    {C : Set (Space (n + 1))} {f g : Space (n + 1) → ℝ} (W₁ : Writing P C f)
    (W₂ : Writing P C g) (hθ : W₂.θ = W₁.θ) {z : Space (n + 1)} (hz : z ∈ C) :
    dist₁ W₁.θ z ^ (W₂.r : ℝ) =
      dist₁ W₁.θ z ^ (W₁.r : ℝ) * dist₁ W₁.θ z ^ ((W₂.r : ℝ) - (W₁.r : ℝ)) := by
  by_cases hd : dist₁ W₁.θ z = 0
  · have hz_eq : z (Fin.last n) = W₁.θ (Fin.init z) := by
      rwa [dist₁, abs_eq_zero, sub_eq_zero] at hd
    have hr1 : W₁.r = 0 := by
      rcases W₁.hcenter with h1 | ⟨hr1, _⟩
      · exact False.elim (h1 z hz hz_eq)
      · exact hr1
    have hr2 : W₂.r = 0 := by
      rcases W₂.hcenter with h2 | ⟨hr2, _⟩
      · have : z (Fin.last n) = W₂.θ (Fin.init z) := by rw [hθ, hz_eq]
        exact False.elim (h2 z hz this)
      · exact hr2
    simp [hr1, hr2]
  · have hd_pos : 0 < dist₁ W₁.θ z := (dist₁_nonneg _ _).lt_of_ne' hd
    rw [← Real.rpow_add hd_pos]
    congr 1
    ring

private theorem dom_g_prod {n : ℕ} {P : (Space n → ℝ) → Prop}
    {C : Set (Space (n + 1))} {f g : Space (n + 1) → ℝ} (W₁ : Writing P C f)
    (W₂ : Writing P C g) (hθ : W₂.θ = W₁.θ) (hA : ∀ z ∈ C, W₁.A (Fin.init z) ≠ 0)
    {A₁' : Space n → ℝ} (hA₁'eq : ∀ x, W₁.A x ≠ 0 → A₁' x = W₁.A x)
    {z : Space (n + 1)} (hz : z ∈ C) :
    let c_new := fun x => W₂.A x * (A₁' x)⁻¹
    let w := c_new (Fin.init z) * dist₁ W₁.θ z ^ ((W₂.r : ℝ) - (W₁.r : ℝ))
    g z = (W₁.A (Fin.init z) * dist₁ W₁.θ z ^ (W₁.r : ℝ)) *
      (w * W₂.V (monoArgs W₂.θ W₂.c W₂.q z)) := by
  intro c_new w
  have hA₁_ne : W₁.A (Fin.init z) ≠ 0 := hA z hz
  have hA₁'_eq : A₁' (Fin.init z) = W₁.A (Fin.init z) := hA₁'eq _ hA₁_ne
  have hc_new : W₂.A (Fin.init z) = W₁.A (Fin.init z) * c_new (Fin.init z) := by
    dsimp [c_new]
    rw [hA₁'_eq, mul_comm (W₁.A _), mul_assoc, inv_mul_cancel₀ hA₁_ne, mul_one]
  have hsplit := dist_rpow_split W₁ W₂ hθ hz
  rw [W₂.heq z hz, show dist₁ W₂.θ z = dist₁ W₁.θ z by rw [hθ], hsplit, hc_new]
  dsimp [w]
  ring

private theorem dom_arg_le {n : ℕ} {P : (Space n → ℝ) → Prop}
    {C : Set (Space (n + 1))} {f g : Space (n + 1) → ℝ} (W₁ : Writing P C f)
    (W₂ : Writing P C g) (hθ : W₂.θ = W₁.θ) (hA : ∀ z ∈ C, W₁.A (Fin.init z) ≠ 0)
    (hdom : ∀ z ∈ C, |g z| ≤ |f z| / 2) {A₁' : Space n → ℝ}
    (hA₁'eq : ∀ x, W₁.A x ≠ 0 → A₁' x = W₁.A x)
    {z : Space (n + 1)} (hz : z ∈ C) :
    let c_new := fun x => W₂.A x * (A₁' x)⁻¹
    let w := c_new (Fin.init z) * dist₁ W₁.θ z ^ ((W₂.r : ℝ) - (W₁.r : ℝ))
    |w| * W₂.V (monoArgs W₂.θ W₂.c W₂.q z) ≤ W₁.V (monoArgs W₁.θ W₁.c W₁.q z) / 2 := by
  intro c_new w
  have hd₁_pos : 0 < dist₁ W₁.θ z ^ (W₁.r : ℝ) := W₁.dist_rpow_pos hz
  have hA₁_ne : W₁.A (Fin.init z) ≠ 0 := hA z hz
  have hA₁_pos : 0 < |W₁.A (Fin.init z)| := abs_pos.mpr hA₁_ne
  have hfac_pos : 0 < |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ) := mul_pos hA₁_pos hd₁_pos
  have hV₁_pos : 0 < W₁.V (monoArgs W₁.θ W₁.c W₁.q z) := W₁.V_pos hz
  have hV₂_pos : 0 < W₂.V (monoArgs W₂.θ W₂.c W₂.q z) := W₂.V_pos hz
  have hg_prod := dom_g_prod W₁ W₂ hθ hA hA₁'eq hz
  have hg_abs : |g z| = (|W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ)) *
      (|w| * W₂.V (monoArgs W₂.θ W₂.c W₂.q z)) := by
    rw [hg_prod, abs_mul, abs_mul, abs_mul, abs_of_pos hd₁_pos, abs_of_pos hV₂_pos]
  have hf_abs : |f z| = (|W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ)) *
      W₁.V (monoArgs W₁.θ W₁.c W₁.q z) := by
    rw [W₁.heq z hz]
    have hd₁_nonneg : 0 ≤ dist₁ W₁.θ z ^ (W₁.r : ℝ) := hd₁_pos.le
    have hV₁_nonneg : 0 ≤ W₁.V (monoArgs W₁.θ W₁.c W₁.q z) := hV₁_pos.le
    rw [abs_mul, abs_mul, abs_of_nonneg hd₁_nonneg, abs_of_nonneg hV₁_nonneg]
  have hdom_z := hdom z hz
  rw [hg_abs, hf_abs] at hdom_z
  have hpos : 0 < |W₁.A (Fin.init z)| * dist₁ W₁.θ z ^ (W₁.r : ℝ) := hfac_pos
  rw [mul_div_assoc] at hdom_z
  exact (mul_le_mul_iff_of_pos_left hpos).mp hdom_z

private theorem unit_ge_half {a b w : ℝ} (h : |w| * b ≤ a / 2) (hb : 0 ≤ b) :
    a / 2 ≤ a + w * b := by
  have h1 : -|w| ≤ w := neg_abs_le w
  have h2 : -|w| * b ≤ w * b := mul_le_mul_of_nonneg_right h1 hb
  rw [neg_mul] at h2
  linarith

private theorem w_le_bound {a b w k₂ K₁ : ℝ} (h : |w| * b ≤ a / 2) (hb : k₂ ≤ b) (hk₂ : 0 < k₂)
    (ha : a ≤ K₁) : |w| ≤ K₁ / (2 * k₂) := by
  have h1 : |w| * k₂ ≤ |w| * b := mul_le_mul_of_nonneg_left hb (abs_nonneg w)
  have h2 : |w| * k₂ ≤ K₁ / 2 := le_trans (le_trans h1 h) (by linarith)
  rw [le_div_iff₀ (mul_pos two_pos hk₂)]
  linarith

/-- Two writings with a common center, the second at most half the first in absolute
value: the sum has a writing with the coefficient and exponent of the first, the
arguments of both and the new bounded argument `w = (A₂ / A₁) d ^ (r₂ − r₁)`, and the
unit `V₁(v₁) + w V₂(v₂)`, which is at least `V₁ / 2` on the arguments.
Source: refs/lion-rolin-1997-aif-1583.txt:776–800 (§1.7, sums of reduced functions).

Sketch. Replace `W₁.A` by a nonvanishing reduced `A₁'` equal to it where it is nonzero
(`ReducedAlgebra.exists_ne_modify`), take arguments `Fin.append (Fin.append W₁.c W₂.c) ![c]`
with `c = W₂.A · (A₁')⁻¹`, exponent `W₂.r − W₁.r`, as in `Writing.mul`
(`Reduced/WritingOps.lean:149`). On `C`, `|w| V₂ ≤ V₁ / 2`; the unit bounds
`Writing.V_bounds` give boundedness of `w`, and continuity of `V₁ + w V₂ − V₁ / 2` on
`lb ⁻¹' W₁.O ∩ …` gives positivity on the closure of the arguments; take
`O = {v | v₁ ∈ W₁.O ∧ v₂ ∈ W₂.O ∧ 0 < V₁ v₁ + w V₂ v₂}`. The identity uses
`d ^ r₂ = d ^ r₁ · d ^ (r₂ − r₁)` (`d > 0` unless both writings have zero exponents). -/
theorem Writing.exists_add_of_dom {P : (Space n → ℝ) → Prop} (hP : ReducedAlgebra P)
    {C : Set (Space (n + 1))} {f g : Space (n + 1) → ℝ} (W₁ : Writing P C f)
    (W₂ : Writing P C g) (hθ : W₂.θ = W₁.θ) (hA : ∀ z ∈ C, W₁.A (Fin.init z) ≠ 0)
    (hdom : ∀ z ∈ C, |g z| ≤ |f z| / 2) :
    ∃ W : Writing P C (fun z => f z + g z), W.θ = W₁.θ ∧ W.r = W₁.r := by
  let hm := hP.exists_ne_modify W₁.hA
  let A₁' := hm.choose
  let c_new : Space n → ℝ := fun x => W₂.A x * (A₁' x)⁻¹
  have hc_new_P : P c_new :=
    hP.mul _ _ W₂.hA (hP.inv _ hm.choose_spec.1 hm.choose_spec.2.1)
  let c_all : Fin ((W₁.M + W₂.M) + 1) → Space n → ℝ :=
    Fin.append (Fin.append W₁.c W₂.c) ![c_new]
  let q_all : Fin ((W₁.M + W₂.M) + 1) → ℚ :=
    Fin.append (Fin.append W₁.q W₂.q) ![W₂.r - W₁.r]
  have hV_an : AnalyticOnNhd ℝ (addUnit W₁.V W₂.V) (addO W₁.O W₂.O W₁.V W₂.V) :=
    analyticOnNhd_addUnit W₁.hV W₂.hV
  have hO_open : IsOpen (addO W₁.O W₂.O W₁.V W₂.V) :=
    isOpen_addO W₁.hO W₂.hO W₁.hV W₂.hV
  obtain ⟨k₁, K₁, hk₁, hb₁⟩ := W₁.V_bounds
  obtain ⟨k₂, K₂, hk₂, hb₂⟩ := W₂.V_bounds
  let hW : Writing P C (fun z => f z + g z) :=
    { θ := W₁.θ
      A := W₁.A
      r := W₁.r
      M := (W₁.M + W₂.M) + 1
      c := c_all
      q := q_all
      V := addUnit W₁.V W₂.V
      O := addO W₁.O W₂.O W₁.V W₂.V
      hθ := W₁.hθ
      hA := W₁.hA
      hc := fun j => by
        dsimp [c_all]
        refine Fin.addCases (fun i => ?_) (fun k => ?_) j
        · refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) i
          · simpa using W₁.hc k₁
          · simpa using W₂.hc k₂
        · fin_cases k
          simpa using hc_new_P
      hO := hO_open
      hV := hV_an
      hVpos := fun v hv => addUnit_pos hv
      hbdd := by
        obtain ⟨B₁, hB₁⟩ := coord_bound W₁.hbdd
        obtain ⟨B₂, hB₂⟩ := coord_bound W₂.hbdd
        let B₃ := K₁ / (2 * k₂)
        let B := max (max B₁ B₂) B₃
        refine isBounded_of_coord B ?_
        rintro _ ⟨z, hz, rfl⟩ j
        rw [monoArgs_append3, monoArgs_single]
        refine Fin.addCases (fun i => ?_) (fun i₃ => ?_) j
        · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
          · simp only [Fin.append_left]
            have h := hB₁ _ (mem_image_of_mem _ hz) i₁
            exact le_trans h (le_trans (le_max_left B₁ B₂) (le_max_left _ B₃))
          · simp only [Fin.append_left, Fin.append_right]
            have h := hB₂ _ (mem_image_of_mem _ hz) i₂
            rw [hθ] at h
            exact le_trans h (le_trans (le_max_right B₁ B₂) (le_max_left _ B₃))
        · fin_cases i₃
          simp only [Fin.append_right]
          have hq_cast : ((W₂.r - W₁.r : ℚ) : ℝ) = (W₂.r : ℝ) - (W₁.r : ℝ) := Rat.cast_sub W₂.r W₁.r
          rw [hq_cast]
          have harg := dom_arg_le W₁ W₂ hθ hA hdom hm.choose_spec.2.2 hz
          have hw := w_le_bound harg (hb₂ z hz).1 hk₂ (hb₁ z hz).2
          exact le_trans hw (le_max_right _ B₃)
      hclosure := by
        intro v hv
        have h1 : L₁ W₁.M W₂.M v ∈ closure (monoArgs W₁.θ W₁.c W₁.q '' C) := by
          refine map_mem_closure (L₁ W₁.M W₂.M).continuous hv ?_
          rintro _ ⟨z, hz, rfl⟩
          rw [monoArgs_append3, monoArgs_single, L₁_apply]
          exact mem_image_of_mem _ hz
        have hv₁ : L₁ W₁.M W₂.M v ∈ W₁.O := W₁.hclosure h1
        have h2 : L₂ W₁.M W₂.M v ∈ closure (monoArgs W₂.θ W₂.c W₂.q '' C) := by
          refine map_mem_closure (L₂ W₁.M W₂.M).continuous hv ?_
          rintro _ ⟨z, hz, rfl⟩
          rw [monoArgs_append3, monoArgs_single, L₂_apply, hθ]
          exact mem_image_of_mem _ hz
        have hv₂ : L₂ W₁.M W₂.M v ∈ W₂.O := W₂.hclosure h2
        refine ⟨hv₁, hv₂, ?_⟩
        have han : AnalyticAt ℝ (addUnit W₁.V W₂.V) v :=
          analyticAt_addUnit W₁.hV W₂.hV hv₁ hv₂
        have hcont : ContinuousAt (addUnit W₁.V W₂.V) v := han.continuousAt
        have hmem : addUnit W₁.V W₂.V v ∈
            closure (addUnit W₁.V W₂.V '' (monoArgs W₁.θ c_all q_all '' C)) :=
          hcont.continuousWithinAt.mem_closure_image hv
        have hsub : addUnit W₁.V W₂.V '' (monoArgs W₁.θ c_all q_all '' C) ⊆
            Ici (k₁ / 2) := by
          rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          rw [monoArgs_append3, monoArgs_single]
          dsimp [addUnit]
          rw [L₁_apply, L₂_apply, L₃_apply]
          have hq_cast : ((W₂.r - W₁.r : ℚ) : ℝ) = (W₂.r : ℝ) - (W₁.r : ℝ) := Rat.cast_sub W₂.r W₁.r
          rw [hq_cast]
          rw [show monoArgs W₁.θ W₂.c W₂.q z = monoArgs W₂.θ W₂.c W₂.q z by rw [hθ]]
          have harg := dom_arg_le W₁ W₂ hθ hA hdom hm.choose_spec.2.2 hz
          have hge := unit_ge_half harg (W₂.V_pos hz).le
          have hk₁le := (hb₁ z hz).1
          have : k₁ / 2 ≤ W₁.V (monoArgs W₁.θ W₁.c W₁.q z) / 2 := by linarith
          exact le_trans this hge
        have hcl_sub : closure (addUnit W₁.V W₂.V '' (monoArgs W₁.θ c_all q_all '' C)) ⊆
            Ici (k₁ / 2) :=
          closure_minimal hsub isClosed_Ici
        have hle : k₁ / 2 ≤ addUnit W₁.V W₂.V v := hcl_sub hmem
        linarith
      hcenter := by
        rcases W₁.hcenter with h1 | ⟨hr1, hq1⟩
        · exact Or.inl h1
        rcases W₂.hcenter with h2 | ⟨hr2, hq2⟩
        · exact Or.inl (fun z hz => by rw [← hθ]; exact h2 z hz)
        · refine Or.inr ⟨hr1, fun j => ?_⟩
          dsimp [q_all]
          refine Fin.addCases (fun i => ?_) (fun k => ?_) j
          · refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) i
            · simpa using hq1 k₁
            · simpa using hq2 k₂
          · fin_cases k
            simp [hr1, hr2]
      heq := fun z hz => by
        have hg_prod := dom_g_prod W₁ W₂ hθ hA hm.choose_spec.2.2 hz
        rw [monoArgs_append3, monoArgs_single]
        dsimp [addUnit]
        rw [L₁_apply, L₂_apply, L₃_apply]
        have hq_cast : ((W₂.r - W₁.r : ℚ) : ℝ) = (W₂.r : ℝ) - (W₁.r : ℝ) := Rat.cast_sub W₂.r W₁.r
        rw [hq_cast]
        rw [show monoArgs W₁.θ W₂.c W₂.q z = monoArgs W₂.θ W₂.c W₂.q z by rw [hθ]]
        rw [W₁.heq z hz, hg_prod]
        ring }
  exact ⟨hW, ⟨rfl, rfl⟩⟩

end Hilbert16.SetCells.Reduced
