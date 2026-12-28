import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.ODEDependence
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.TerminalAnnuli.MixedUnique
import Hilbert16.TerminalAnnuli.ScalarExistence
/-!
# Normalized passages of small scalar fields

A real-analytic scalar field on a state tube, bounded by `M` and Lipschitz
in the state, moves an input state by at most `M` over the normalized
interval. Inputs at distance more than `M` from the edge of the tube have a
unique passage inside the tube, and its transfer is real analytic in the
parameter and the input.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology NNReal

/-- A bounded, state-Lipschitz, real-analytic scalar field on a tube of
parameters, normalized times near `[0, 1]` and states. -/
structure SmallFieldFlow (a : ℕ) where
  params : Set (Space a)
  params_open : IsOpen params
  center : ℝ
  radius : ℝ
  slack : ℝ
  slack_pos : 0 < slack
  field : Space a × ℝ × ℝ → ℝ
  bound : ℝ≥0
  lip : ℝ≥0
  analytic : AnalyticOnNhd ℝ field
    {w | w.1 ∈ params ∧ w.2.1 ∈ Ioo (-slack) (1 + slack) ∧ |w.2.2 - center| < radius}
  bounded : ∀ p ∈ params, ∀ t ∈ Ioo (-slack) (1 + slack), ∀ z, |z - center| < radius →
    |field (p, t, z)| ≤ bound
  lipschitz : ∀ p ∈ params, ∀ t ∈ Ioo (-slack) (1 + slack), ∀ z₁ z₂,
    |z₁ - center| < radius → |z₂ - center| < radius →
    |field (p, t, z₁) - field (p, t, z₂)| ≤ lip * |z₁ - z₂|

namespace SmallFieldFlow

variable {a : ℕ} (S : SmallFieldFlow a)

/-- The state tube. -/
def tube : Set (Space a × ℝ × ℝ) :=
  {w | w.1 ∈ S.params ∧ w.2.1 ∈ Ioo (-S.slack) (1 + S.slack) ∧ |w.2.2 - S.center| < S.radius}

theorem tube_open : IsOpen S.tube := by
  have h1 : IsOpen {w : Space a × ℝ × ℝ | w.1 ∈ S.params} := S.params_open.preimage continuous_fst
  have h2 : IsOpen {w : Space a × ℝ × ℝ | w.2.1 ∈ Ioo (-S.slack) (1 + S.slack)} :=
    isOpen_Ioo.preimage (continuous_fst.comp continuous_snd)
  have h3 : IsOpen {w : Space a × ℝ × ℝ | |w.2.2 - S.center| < S.radius} :=
    isOpen_lt ((continuous_snd.comp continuous_snd).sub continuous_const).abs continuous_const
  exact h1.inter (h2.inter h3)

/-- Admitted inputs: a parameter of the tube and an input state farther than
the field bound from the edge of the tube. -/
def inputs : Set (Space a × ℝ) :=
  {w | w.1 ∈ S.params ∧ |w.2 - S.center| + S.bound < S.radius}

theorem inputs_open : IsOpen S.inputs := by
  have h1 : IsOpen {w : Space a × ℝ | w.1 ∈ S.params} := S.params_open.preimage continuous_fst
  have h2 : IsOpen {w : Space a × ℝ | |w.2 - S.center| + S.bound < S.radius} :=
    isOpen_lt (((continuous_snd.sub continuous_const).abs).add continuous_const) continuous_const
  exact h1.inter h2

theorem unit_mem_slack {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ Ioo (-S.slack) (1 + S.slack) :=
  ⟨by linarith [ht.1, S.slack_pos], by linarith [ht.2, S.slack_pos]⟩

/-- A passage whose speed is bounded by `M` moves by at most `M` times the
elapsed time. -/
theorem displacement_le {y y' : ℝ → ℝ} {M b : ℝ}
    (hy : ∀ t ∈ Icc (0 : ℝ) b, HasDerivAt y (y' t) t) (hM : ∀ t ∈ Icc (0 : ℝ) b, |y' t| ≤ M) :
    ∀ t ∈ Icc (0 : ℝ) b, |y t - y 0| ≤ M * t := by
  intro t ht
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (f := y) (f' := y') (C := M)
    (fun x hx => (hy x hx).hasDerivWithinAt) (fun x hx => hM x (Ico_subset_Icc_self hx)) t ht
  simpa [Real.norm_eq_abs] using h

/-- Existence of the passage of an admitted input, with displacement at most
the field bound. -/
theorem exists_passage {p : Space a} {z₀ : ℝ} (h : (p, z₀) ∈ S.inputs) :
    ∃ y : ℝ → ℝ, y 0 = z₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (S.field (p, t, y t)) t ∧ |y t - z₀| ≤ S.bound := by
  obtain ⟨hp, hz⟩ := h
  set c := S.center with hc
  set R' := (|z₀ - c| + S.bound + S.radius) / 2 with hR'
  have hR'R : R' < S.radius := by rw [hR']; linarith
  have hR'z : |z₀ - c| + S.bound < R' := by rw [hR']; linarith
  have hM0 : (0 : ℝ) ≤ S.bound := S.bound.2
  have hab : c - R' ≤ c + R' := by
    have : 0 ≤ R' := by rw [hR']; linarith [abs_nonneg (z₀ - c)]
    linarith
  set cl : ℝ → ℝ := scalarClamp (c - R') (c + R') hab with hcl
  set tc : ℝ → ℝ := scalarClamp 0 1 zero_le_one with htc
  have hcl_mem : ∀ v, |cl v - c| ≤ R' := by
    intro v
    have h := scalarClamp_mem (c - R') (c + R') hab v
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hcl_lt : ∀ v, |cl v - c| < S.radius := fun v => (hcl_mem v).trans_lt hR'R
  have htc_mem : ∀ t, tc t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem 0 1 zero_le_one
  set g : ℝ → ℝ → ℝ := fun t v => S.field (p, tc t, cl v) with hg
  have hLip : ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzWith S.lip (g t) := by
    intro t _
    apply LipschitzWith.of_dist_le_mul
    intro v₁ v₂
    have h1 := S.lipschitz p hp (tc t) (S.unit_mem_slack (htc_mem t)) (cl v₁) (cl v₂)
      (hcl_lt v₁) (hcl_lt v₂)
    have hclip : |cl v₁ - cl v₂| ≤ |v₁ - v₂| := by
      have := (scalarClamp_lipschitz (c - R') (c + R') hab).dist_le_mul v₁ v₂
      simpa [Real.dist_eq] using this
    rw [Real.dist_eq, Real.dist_eq]
    exact h1.trans (mul_le_mul_of_nonneg_left hclip S.lip.2)
  have htcc : Continuous tc := (scalarClamp_lipschitz 0 1 zero_le_one).continuous
  have hcont : ∀ v, ContinuousOn (fun t => g t v) (Icc (-1 : ℝ) 2) := by
    intro v t _
    have hmem : (p, tc t, cl v) ∈ S.tube := ⟨hp, S.unit_mem_slack (htc_mem t), hcl_lt v⟩
    have han := (S.analytic _ hmem).continuousAt
    have hpath : ContinuousAt (fun s : ℝ => (p, tc s, cl v)) t :=
      (continuousAt_const.prodMk (htcc.continuousAt.prodMk continuousAt_const))
    exact (ContinuousAt.comp (f := fun s : ℝ => (p, tc s, cl v)) (x := t) han hpath).continuousWithinAt
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |g t v| ≤ S.bound := fun t _ v =>
    S.bounded p hp (tc t) (S.unit_mem_slack (htc_mem t)) (cl v) (hcl_lt v)
  obtain ⟨y, hy0, hy⟩ := exists_scalar_solution_on_unit_interval g S.bound S.lip hLip hcont
    hbound z₀
  have hdisp : ∀ t ∈ Icc (0 : ℝ) 1, |y t - z₀| ≤ S.bound := by
    intro t ht
    have h1 := displacement_le (y := y) (y' := fun t => g t (y t)) (M := S.bound) (b := 1)
      hy (fun s hs => hbound s ⟨by linarith [hs.1], by linarith [hs.2]⟩ (y s)) t ht
    rw [hy0] at h1
    exact h1.trans (by nlinarith [ht.1, ht.2])
  have htc_id : ∀ t ∈ Icc (0 : ℝ) 1, tc t = t := fun t ht => scalarClamp_eq_self 0 1 _ ht
  refine ⟨y, hy0, fun t ht => ⟨?_, hdisp t ht⟩⟩
  have hin : y t ∈ Icc (c - R') (c + R') := by
    have h2 := abs_le.mp (hdisp t ht)
    have h3 := abs_le.mp (le_refl |z₀ - c|)
    have h4 : |z₀ - c| + S.bound < R' := hR'z
    have h5 := abs_le.mp (show |z₀ - c| ≤ |z₀ - c| from le_rfl)
    constructor
    · have := neg_abs_le (z₀ - c); linarith [h2.1]
    · have := le_abs_self (z₀ - c); linarith [h2.2]
  have hgy : g t (y t) = S.field (p, t, y t) := by
    simp only [hg, htc_id t ht, hcl, scalarClamp_eq_self _ _ hab hin]
  rw [← hgy]
  exact hy t ht

/-- The chosen passage of an input (constant outside the admitted inputs). -/
def passage (p : Space a) (z₀ : ℝ) : ℝ → ℝ := by
  classical
  exact if h : (p, z₀) ∈ S.inputs then Classical.choose (S.exists_passage h) else fun _ => z₀

theorem passage_spec {p : Space a} {z₀ : ℝ} (h : (p, z₀) ∈ S.inputs) :
    S.passage p z₀ 0 = z₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (S.passage p z₀) (S.field (p, t, S.passage p z₀ t)) t ∧
        |S.passage p z₀ t - z₀| ≤ S.bound := by
  have e : S.passage p z₀ = Classical.choose (S.exists_passage h) := by
    simp only [passage, dif_pos h]
  rw [e]
  exact Classical.choose_spec (S.exists_passage h)

theorem passage_in_tube {p : Space a} {z₀ : ℝ} (h : (p, z₀) ∈ S.inputs) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : |S.passage p z₀ t - S.center| < S.radius := by
  have h1 := ((S.passage_spec h).2 t ht).2
  have h2 := h.2
  calc |S.passage p z₀ t - S.center|
      ≤ |S.passage p z₀ t - z₀| + |z₀ - S.center| := abs_sub_le _ _ _
    _ < S.radius := by linarith

/-- Uniqueness among passages inside the tube. -/
theorem passage_unique {p : Space a} {z₀ : ℝ} (h : (p, z₀) ∈ S.inputs) (y : ℝ → ℝ)
    (hy0 : y 0 = z₀)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.center| < S.radius)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (S.field (p, t, y t)) t) :
    EqOn y (S.passage p z₀) (Icc 0 1) := by
  obtain ⟨hs0, hs⟩ := S.passage_spec h
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith S.lip (fun z => S.field (p, t, z))
      {z | |z - S.center| < S.radius} := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z₁ h₁ z₂ h₂
    rw [Real.dist_eq, Real.dist_eq]
    exact S.lipschitz p h.1 t (S.unit_mem_slack (Ico_subset_Icc_self ht)) z₁ z₂ h₁ h₂
  have hyc : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hsc : ContinuousOn (S.passage p z₀) (Icc 0 1) :=
    fun t ht => (hs t ht).1.continuousAt.continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => {z | |z - S.center| < S.radius})
    hLip hyc (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hroom t (Ico_subset_Icc_self ht))
    hsc (fun t ht => (hs t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => S.passage_in_tube h (Ico_subset_Icc_self ht)) (by rw [hy0, hs0])

/-- Every solution with an admitted input stays in the tube and is the chosen
passage. -/
theorem actual_unique {p : Space a} {z₀ : ℝ} (h : (p, z₀) ∈ S.inputs) (y : ℝ → ℝ)
    (hy0 : y 0 = z₀)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.center| < S.radius →
      HasDerivAt y (S.field (p, t, y t)) t)
    (hyc : ContinuousOn y (Icc 0 1)) :
    EqOn y (S.passage p z₀) (Icc 0 1) := by
  have hgap : |z₀ - S.center| + S.bound < S.radius := h.2
  have hgc : ContinuousOn (fun t => |y t - S.center|) (Icc 0 1) :=
    (hyc.sub continuousOn_const).abs
  have hroom := stays_below hgap hgc
    (by show |y 0 - S.center| < S.radius; rw [hy0]; linarith [NNReal.coe_nonneg S.bound])
    (fun b hb hin t ht => by
      have hd := displacement_le (y := y) (y' := fun s => S.field (p, s, y s)) (M := S.bound)
        (b := b) (fun s hs => hy s ⟨hs.1, hs.2.trans hb.2⟩ (hin s hs))
        (fun s hs => S.bounded p h.1 s (S.unit_mem_slack ⟨hs.1, hs.2.trans hb.2⟩) (y s)
          (hin s hs)) t ht
      rw [hy0] at hd
      have hdt : (S.bound : ℝ) * t ≤ S.bound := by
        have := NNReal.coe_nonneg S.bound
        nlinarith [ht.1, ht.2.trans hb.2]
      calc |y t - S.center| ≤ |y t - z₀| + |z₀ - S.center| := abs_sub_le _ _ _
        _ ≤ |z₀ - S.center| + S.bound := by linarith)
  exact S.passage_unique h y hy0 hroom (fun t ht => hy t ht (hroom t ht))

/-- The transfer: the passage at the end of the normalized interval. -/
def transfer (w : Space a × ℝ) : ℝ := S.passage w.1 w.2 1

/-- The vector-state lift of the tube. -/
def vecTube : Set (Space a × ℝ × Space 1) := {w | (w.1, w.2.1, w.2.2 0) ∈ S.tube}

theorem vecProj_analytic (w : Space a × ℝ × Space 1) :
    AnalyticAt ℝ (fun w : Space a × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0)) w := by
  apply analyticAt_fst.prod
  apply (analyticAt_fst.comp analyticAt_snd).prod
  exact ((ContinuousLinearMap.proj 0 : Space 1 →L[ℝ] ℝ).analyticAt _).comp
    (analyticAt_snd.comp analyticAt_snd)

theorem vecTube_open : IsOpen S.vecTube :=
  S.tube_open.preimage (continuous_iff_continuousAt.mpr fun w => (vecProj_analytic w).continuousAt)

/-- The transfer is real analytic on the admitted inputs. Uses the analytic
ODE dependence package as a named input. -/
theorem transfer_analytic : AnalyticOnNhd ℝ S.transfer S.inputs := by
  intro w₀ hw₀
  obtain ⟨p₀, z₀⟩ := w₀
  obtain ⟨hs0, hs⟩ := S.passage_spec hw₀
  set f : Space a × ℝ × Space 1 → Space 1 := fun w _ => S.field (w.1, w.2.1, w.2.2 0) with hf
  have hfan : AnalyticOnNhd ℝ f S.vecTube := by
    intro w hw
    apply AnalyticAt.pi
    intro _
    exact AnalyticAt.comp (g := S.field) (f := fun w : Space a × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0))
      (S.analytic _ hw) (vecProj_analytic w)
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1, (p₀, t, fun _ : Fin 1 => S.passage p₀ z₀ t) ∈ S.vecTube :=
    fun t ht => ⟨hw₀.1, S.unit_mem_slack ht, S.passage_in_tube hw₀ ht⟩
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s (_ : Fin 1) => S.passage p₀ z₀ s)
      (f (p₀, t, fun _ : Fin 1 => S.passage p₀ z₀ t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro _
    exact (hs t ht).1
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof _ 1 S.vecTube S.vecTube_open f hfan
      p₀ (fun s _ => S.passage p₀ z₀ s) hroom hderiv
  set inp : Space a × ℝ → Space a × Space 1 := fun w => (w.1, fun _ => w.2) with hinp
  have hinp_an : ∀ w, AnalyticAt ℝ inp w := by
    intro w
    apply analyticAt_fst.prod
    apply AnalyticAt.pi
    intro _
    exact analyticAt_snd
  have hinp_c : Continuous inp := continuous_iff_continuousAt.mpr fun w => (hinp_an w).continuousAt
  set W : Set (Space a × ℝ) := S.inputs ∩ inp ⁻¹' U with hW
  have hWopen : IsOpen W := S.inputs_open.inter (hU.preimage hinp_c)
  have hw₀W : (p₀, z₀) ∈ W := by
    refine ⟨hw₀, ?_⟩
    show (p₀, fun _ : Fin 1 => z₀) ∈ U
    have : (fun _ : Fin 1 => z₀) = fun _ : Fin 1 => S.passage p₀ z₀ 0 := by
      funext _; rw [hs0]
    rw [this]
    exact hbase
  have hloc : (fun w => Φ (inp w, 1) 0) =ᶠ[𝓝 (p₀, z₀)] S.transfer := by
    filter_upwards [hWopen.mem_nhds hw₀W] with w hw
    obtain ⟨hwD, hwU⟩ := hw
    have hwU' : (w.1, fun _ : Fin 1 => w.2) ∈ U := hwU
    have huniq := S.passage_unique hwD (fun s => Φ ((w.1, fun _ : Fin 1 => w.2), s) 0)
      (by rw [hinit w.1 _ hwU'])
      (fun t ht => ((hode w.1 _ hwU' t ht).1).2.2)
      (fun t ht => hasDerivAt_pi.mp (hode w.1 _ hwU' t ht).2 0)
    exact huniq (right_mem_Icc.mpr zero_le_one)
  have han : AnalyticAt ℝ (fun w => Φ (inp w, 1) 0) (p₀, z₀) := by
    have hpair : AnalyticAt ℝ (fun w : Space a × ℝ => (inp w, (1 : ℝ))) (p₀, z₀) :=
      (hinp_an _).prod analyticAt_const
    have hcomp := AnalyticAt.comp (g := Φ) (f := fun w : Space a × ℝ => (inp w, (1 : ℝ)))
      (hΦ _ ⟨hw₀W.2, right_mem_Icc.mpr zero_le_one⟩) hpair
    exact analyticAt_pi_iff.mp hcomp 0
  exact han.congr hloc

end SmallFieldFlow

#print axioms SmallFieldFlow.exists_passage
#print axioms SmallFieldFlow.actual_unique
#print axioms SmallFieldFlow.transfer_analytic

end Hilbert16.BoxKernels
