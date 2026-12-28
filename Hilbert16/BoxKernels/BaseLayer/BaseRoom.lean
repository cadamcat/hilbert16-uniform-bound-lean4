import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.BaseLayer.BaseBounds
import Hilbert16.Flows.ODEDependence
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerDomain
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerSolution
import Hilbert16.TerminalAnnuli.MixedUnique
import Hilbert16.TerminalAnnuli.ScalarExistence
/-!
# One-rate passages with a small base flow: existence, uniqueness, transfer

A numerical room for a one-rate spec whose base field is small keeps the
base bound plus the total layer variation below a quarter of the gap between
the input radius and the state bound. A clamped Picard solution then solves
the actual equation (base plus rate times layer field), every solution with
the same input agrees with it, and its transfer is analytic on the admitted
domain by the analytic ODE dependence package.
Source: 07-regular.tex:24-40; 10-terminal.tex:159-178.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology NNReal

/-- Numerical room for a small-base one-rate kernel of a fixed spec. -/
structure BaseRoom (S : LayerSpec) where
  thr : ℝ
  amp : ℝ
  inRad : ℝ
  pSlack : ℝ
  thr_nonneg : 0 ≤ thr
  amp_pos : 0 < amp
  amp_small : amp < S.profileRadius / 2
  inRad_pos : 0 < inRad
  inRad_small : inRad < S.base.stateRadius
  pSlack_pos : 0 < pSlack
  pSlack_small : pSlack < S.base.parameterRadius
  variation : S.base.field.bound + (2 * S.field.bound / S.profileRadius) *
    ((S.left.count + S.right.count) * (2 * amp / 1)) ≤ (S.base.stateBound - inRad) / 4

namespace BaseRoom

variable {S : LayerSpec} (M : BaseRoom S)

def domain : Set (LayerPoint S) := layerAdmitted S M.thr M.amp M.inRad M.pSlack

theorem amp_lt_profile : M.amp < S.profileRadius := by
  linarith [M.amp_small, S.profileRadius_positive]

theorem inRad_lt_bound : M.inRad < S.base.stateBound :=
  lt_of_lt_of_le M.inRad_small (base_stateRadius_le_bound S.base)

theorem domain_open : IsOpen M.domain := layerDomain_open _ _ _ _ _ _ _ _ _

/-- Existence of the actual passage, with its displacement bound. -/
theorem exists_solution (x : LayerPoint S) (hx : x ∈ M.domain) :
    ∃ y : ℝ → ℝ, y 0 = layerInput _ _ _ x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (layerField S x t (y t)) t ∧
        |y t - y 0| ≤ (S.base.stateBound - M.inRad) / 4 := by
  have hampS := M.amp_lt_profile
  have hthr := M.thr_nonneg
  obtain ⟨hq, hE, hD, hz0, hη⟩ := hx
  replace hz0 : |layerInput _ _ _ x - S.base.stateCenter| < M.inRad := hz0
  have hq0 : 0 ≤ layerRate _ _ _ x := le_trans hthr hq.le
  have hbnd := M.inRad_lt_bound
  set c := S.base.stateCenter with hc
  set R' := (S.base.stateBound + M.inRad) / 2 with hR'
  have hR'R : R' < S.base.stateBound := by rw [hR']; linarith
  have hab : c - R' ≤ c + R' := by rw [hR']; linarith [M.inRad_pos, S.base.stateBound_positive]
  set cl : ℝ → ℝ := scalarClamp (c - R') (c + R') hab with hcl
  set tc : ℝ → ℝ := scalarClamp 0 1 zero_le_one with htc
  have hcl_mem : ∀ v, |cl v - c| ≤ R' := by
    intro v
    have h := scalarClamp_mem (c - R') (c + R') hab v
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hcl_lt : ∀ v, |cl v - c| < S.base.stateBound := fun v => (hcl_mem v).trans_lt hR'R
  have htc_mem : ∀ t, tc t ∈ Icc (0 : ℝ) 1 := scalarClamp_mem 0 1 zero_le_one
  set g : ℝ → ℝ → ℝ := fun t v => layerField S x (tc t) (cl v) with hg
  set q := layerRate _ _ _ x with hqdef
  have hB := S.field.bound_positive
  have hδ : 0 < S.base.stateBound - R' := by linarith
  have hs := S.base.stateSlack_positive
  have hBb := S.base.field.bound_positive
  set K : ℝ≥0 := ⟨q * (2 * S.field.bound / (S.base.stateBound - R')) +
    2 * S.base.field.bound / (S.base.stateBound - R'), by positivity⟩ with hK
  have hLip : ∀ t ∈ Icc (-1 : ℝ) 2, LipschitzWith K (g t) := by
    intro t _
    apply LipschitzWith.of_dist_le_mul
    intro v₁ v₂
    have h := layerField_lipschitz_base S M.thr M.amp M.inRad M.pSlack hthr hampS M.pSlack_small
      x ⟨hq, hE, hD, hz0, hη⟩ (tc t) (htc_mem t) R' hR'R (cl v₁) (cl v₂) (hcl_mem v₁) (hcl_mem v₂)
    have hclip : |cl v₁ - cl v₂| ≤ |v₁ - v₂| := by
      have := (scalarClamp_lipschitz (c - R') (c + R') hab).dist_le_mul v₁ v₂
      simpa [Real.dist_eq] using this
    show |g t v₁ - g t v₂| ≤ (q * (2 * S.field.bound / (S.base.stateBound - R')) +
      2 * S.base.field.bound / (S.base.stateBound - R')) * |v₁ - v₂|
    have hK0 : 0 ≤ q * (2 * S.field.bound / (S.base.stateBound - R')) +
        2 * S.base.field.bound / (S.base.stateBound - R') := by positivity
    exact h.trans (mul_le_mul_of_nonneg_left hclip hK0)
  have hcont : ∀ v, ContinuousOn (fun t => g t v) (Icc (-1 : ℝ) 2) := by
    intro v
    have hF : ContinuousOn (fun s => layerField S x s (cl v)) (Icc (0 : ℝ) 1) := by
      intro s hs'
      have hmem := layerStateDomain_mem S M.thr M.amp M.inRad M.pSlack hthr hampS x
        ⟨hq, hE, hD, hz0, hη⟩ s hs' (cl v) (hcl_lt v)
      have han := layerField_analytic S M.thr M.amp M.inRad M.pSlack M.pSlack_small _ hmem
      have hpath : AnalyticAt ℝ (fun s : ℝ => (x, s, cl v)) s :=
        analyticAt_const.prod (analyticAt_id.prod analyticAt_const)
      exact (AnalyticAt.comp (g := fun w : LayerPoint S × ℝ × ℝ => layerField S w.1 w.2.1 w.2.2)
        (f := fun s : ℝ => (x, s, cl v)) han hpath).continuousAt.continuousWithinAt
    have htcc : Continuous tc := (scalarClamp_lipschitz 0 1 zero_le_one).continuous
    exact (hF.comp_continuous htcc htc_mem).continuousOn
  set Lb : ℝ≥0 := ⟨S.base.field.bound + q * S.field.bound, by positivity⟩ with hLb
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 2, ∀ v, |g t v| ≤ Lb := by
    intro t _ v
    show |g t v| ≤ S.base.field.bound + q * S.field.bound
    exact layerField_abs_le_bound_base S M.thr M.amp M.inRad M.pSlack hthr hampS
      M.pSlack_small x ⟨hq, hE, hD, hz0, hη⟩ (tc t) (htc_mem t) (cl v) (hcl_lt v)
  obtain ⟨y, hy0, hy⟩ := exists_scalar_solution_on_unit_interval g Lb K hLip hcont hbound
    (layerInput _ _ _ x)
  have htc_id : ∀ t ∈ Icc (0 : ℝ) 1, tc t = t := fun t ht => scalarClamp_eq_self 0 1 _ ht
  have hvar := layer_solution_variation_base S M.thr M.amp M.inRad M.pSlack hthr
    M.amp_small M.pSlack_small x ⟨hq, hE, hD, hz0, hη⟩ 1 le_rfl y (fun t => g t (y t)) hy
    (fun t ht => ⟨cl (y t), hcl_lt (y t), by simp only [hg, htc_id t ht]; exact le_rfl⟩)
  have hdisp : ∀ t ∈ Icc (0 : ℝ) 1, |y t - y 0| ≤ (S.base.stateBound - M.inRad) / 4 :=
    fun t ht => (hvar t ht).trans M.variation
  refine ⟨y, hy0, fun t ht => ⟨?_, hdisp t ht⟩⟩
  have hin : y t ∈ Icc (c - R') (c + R') := by
    have h1 := hdisp t ht
    rw [hy0] at h1
    have h2 := abs_le.mp h1
    have h3 := abs_lt.mp hz0
    rw [hR']
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have hgy : g t (y t) = layerField S x t (y t) := by
    simp only [hg, htc_id t ht, hcl, scalarClamp_eq_self _ _ hab hin]
  rw [← hgy]
  exact hy t ht

/-- The chosen passage (zero outside the admitted domain). -/
def solution (x : LayerPoint S) : ℝ → ℝ := by
  classical
  exact if hx : x ∈ M.domain then Classical.choose (M.exists_solution x hx) else fun _ => 0

theorem solution_spec (x : LayerPoint S) (hx : x ∈ M.domain) :
    M.solution x 0 = layerInput _ _ _ x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (M.solution x) (layerField S x t (M.solution x t)) t ∧
        |M.solution x t - M.solution x 0| ≤ (S.base.stateBound - M.inRad) / 4 := by
  classical
  have h := Classical.choose_spec (M.exists_solution x hx)
  simp only [solution, hx, dite_true]
  exact h

theorem solution_center (x : LayerPoint S) (hx : x ∈ M.domain) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |M.solution x t - S.base.stateCenter| < M.inRad + (S.base.stateBound - M.inRad) / 4 := by
  obtain ⟨h0, h⟩ := M.solution_spec x hx
  have hz0 : |layerInput _ _ _ x - S.base.stateCenter| < M.inRad := hx.2.2.2.1
  have h1 := (h t ht).2
  rw [h0] at h1
  calc |M.solution x t - S.base.stateCenter|
      ≤ |M.solution x t - layerInput _ _ _ x| + |layerInput _ _ _ x - S.base.stateCenter| :=
        abs_sub_le _ _ _
    _ < (S.base.stateBound - M.inRad) / 4 + M.inRad := by linarith
    _ = M.inRad + (S.base.stateBound - M.inRad) / 4 := by ring

/-- Uniqueness among solutions in the state disk. -/
theorem solution_unique (x : LayerPoint S) (hx : x ∈ M.domain) (y : ℝ → ℝ)
    (hy0 : y 0 = layerInput _ _ _ x)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.base.stateCenter| < S.base.stateBound)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (layerField S x t (y t)) t) :
    EqOn y (M.solution x) (Icc 0 1) := by
  have hampS := M.amp_lt_profile
  have hthr := M.thr_nonneg
  obtain ⟨hs0, hs⟩ := M.solution_spec x hx
  have hz0 : |layerInput _ _ _ x - S.base.stateCenter| < M.inRad := hx.2.2.2.1
  have hη : ‖layerParam _ _ _ x - S.base.parameterCenter‖ < M.pSlack := hx.2.2.2.2
  have hq0 : 0 ≤ layerRate _ _ _ x := le_trans hthr hx.1.le
  have hbnd := M.inRad_lt_bound
  set R' := (S.base.stateBound + M.inRad) / 2 with hR'
  have hR'R : R' < S.base.stateBound := by rw [hR']; linarith
  have hδ : 0 < S.base.stateBound - R' := by linarith
  have hvar := layer_solution_variation_base S M.thr M.amp M.inRad M.pSlack hthr
    M.amp_small M.pSlack_small x hx 1 le_rfl y (fun t => layerField S x t (y t)) hy
    (fun t ht => ⟨y t, hroom t ht, le_rfl⟩)
  have htube : ∀ (z : ℝ → ℝ), z 0 = layerInput _ _ _ x →
      (∀ t ∈ Icc (0 : ℝ) 1, |z t - z 0| ≤ (S.base.stateBound - M.inRad) / 4) →
      ∀ t ∈ Icc (0 : ℝ) 1, |z t - S.base.stateCenter| ≤ R' := by
    intro z hz0' hzv t ht
    have h1 := hzv t ht
    rw [hz0'] at h1
    have h2 := abs_le.mp h1
    have h3 := abs_lt.mp hz0
    rw [abs_le, hR']
    constructor <;> linarith
  have hyt := htube y hy0 (fun t ht => (hvar t ht).trans M.variation)
  have hst := htube (M.solution x) hs0 (fun t ht => (hs t ht).2)
  have hB := S.field.bound_positive
  have hBb := S.base.field.bound_positive
  set K : ℝ≥0 := ⟨layerRate _ _ _ x * (2 * S.field.bound / (S.base.stateBound - R')) +
      2 * S.base.field.bound / (S.base.stateBound - R'), by positivity⟩ with hK
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (fun z => layerField S x t z)
      {z | |z - S.base.stateCenter| ≤ R'} := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z₁ h₁ z₂ h₂
    obtain ⟨hP1, hP2⟩ := layerProfiles_admitted S M.thr M.amp M.inRad M.pSlack hthr x hx t
      (Ico_subset_Icc_self ht)
    have hs' := S.base.stateSlack_positive
    have h := layerField_state_lipschitz S t ⟨by linarith [ht.1], by linarith [ht.2]⟩ _ _ _
      (lt_of_le_of_lt hP1 hampS) (lt_of_le_of_lt hP2 hampS) (hη.trans M.pSlack_small) R' hR'R
      z₁ z₂ h₁ h₂
    show |layerField S x t z₁ - layerField S x t z₂| ≤
      (layerRate _ _ _ x * (2 * S.field.bound / (S.base.stateBound - R')) +
        2 * S.base.field.bound / (S.base.stateBound - R')) * |z₁ - z₂|
    exact layerField_lipschitz_base S M.thr M.amp M.inRad M.pSlack hthr hampS M.pSlack_small
      x hx t (Ico_subset_Icc_self ht) R' hR'R z₁ z₂ h₁ h₂
  have hyc : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hsc : ContinuousOn (M.solution x) (Icc 0 1) :=
    fun t ht => (hs t ht).1.continuousAt.continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => {z | |z - S.base.stateCenter| ≤ R'})
    hLip hyc (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hyt t (Ico_subset_Icc_self ht))
    hsc (fun t ht => (hs t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => hst t (Ico_subset_Icc_self ht)) (by rw [hy0, hs0])

/-- Every solution with the admitted input is the chosen passage. -/
theorem actual_unique (x : LayerPoint S) (hx : x ∈ M.domain) (y : ℝ → ℝ)
    (hy0 : y 0 = layerInput _ _ _ x)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (layerField S x t (y t)) t) :
    EqOn y (M.solution x) (Icc 0 1) := by
  have hz0 : |layerInput _ _ _ x - S.base.stateCenter| < M.inRad := hx.2.2.2.1
  have hbnd := M.inRad_lt_bound
  have hgc : ContinuousOn (fun t => |y t - S.base.stateCenter|) (Icc 0 1) := fun t ht =>
    ((hy t ht).continuousAt.sub continuousAt_const).abs.continuousWithinAt
  have hR' : M.inRad + (S.base.stateBound - M.inRad) / 4 < S.base.stateBound := by linarith
  have hroom := stays_below hR' hgc
    (by show |y 0 - S.base.stateCenter| < S.base.stateBound; rw [hy0]; linarith)
    (fun b hb hin t ht => by
      have hvar := layer_solution_variation_base S M.thr M.amp M.inRad M.pSlack
        M.thr_nonneg M.amp_small M.pSlack_small x hx b hb.2 y (fun t => layerField S x t (y t))
        (fun t ht => hy t ⟨ht.1, ht.2.trans hb.2⟩) (fun t ht => ⟨y t, hin t ht, le_rfl⟩) t ht
      have h1 := hvar.trans M.variation
      rw [hy0] at h1
      calc |y t - S.base.stateCenter|
          ≤ |y t - layerInput _ _ _ x| + |layerInput _ _ _ x - S.base.stateCenter| :=
            abs_sub_le _ _ _
        _ ≤ (S.base.stateBound - M.inRad) / 4 + M.inRad := add_le_add h1 hz0.le
        _ = M.inRad + (S.base.stateBound - M.inRad) / 4 := by ring)
  exact M.solution_unique x hx y hy0 hroom hy

/-- The state-domain lift to vector states of dimension one. -/
def vecDomain : Set (LayerPoint S × ℝ × Space 1) :=
  {w | (w.1, w.2.1, w.2.2 0) ∈ layerStateDomain S M.thr M.amp M.inRad M.pSlack}

theorem vecProj_analytic (w : LayerPoint S × ℝ × Space 1) :
    AnalyticAt ℝ (fun w : LayerPoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0)) w := by
  apply analyticAt_fst.prod
  apply (analyticAt_fst.comp analyticAt_snd).prod
  exact ((ContinuousLinearMap.proj 0 : Space 1 →L[ℝ] ℝ).analyticAt _).comp
    (analyticAt_snd.comp analyticAt_snd)

theorem vecDomain_open : IsOpen M.vecDomain :=
  (layerStateDomain_open S M.thr M.amp M.inRad M.pSlack).preimage
    (continuous_iff_continuousAt.mpr fun w => (vecProj_analytic w).continuousAt)

/-- The transfer of the chosen passage is analytic on the admitted domain.
Uses the analytic ODE dependence package as a named input. -/
theorem transfer_analytic : AnalyticOnNhd ℝ (fun x => M.solution x 1) M.domain := by
  intro x₀ hx₀
  have hampS := M.amp_lt_profile
  have hthr := M.thr_nonneg
  obtain ⟨hs0, hs⟩ := M.solution_spec x₀ hx₀
  set f : LayerPoint S × ℝ × Space 1 → Space 1 :=
    fun w _ => layerField S w.1 w.2.1 (w.2.2 0) with hf
  have hfan : AnalyticOnNhd ℝ f M.vecDomain := by
    intro w hw
    apply AnalyticAt.pi
    intro _
    exact AnalyticAt.comp (g := fun w : LayerPoint S × ℝ × ℝ => layerField S w.1 w.2.1 w.2.2)
      (f := fun w : LayerPoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0))
      (layerField_analytic S M.thr M.amp M.inRad M.pSlack M.pSlack_small _ hw)
      (vecProj_analytic w)
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      (x₀, t, fun _ : Fin 1 => M.solution x₀ t) ∈ M.vecDomain := by
    intro t ht
    show (x₀, t, M.solution x₀ t) ∈ layerStateDomain S M.thr M.amp M.inRad M.pSlack
    refine layerStateDomain_mem S M.thr M.amp M.inRad M.pSlack hthr hampS x₀ hx₀ t ht _ ?_
    have := M.solution_center x₀ hx₀ t ht
    linarith [M.inRad_lt_bound]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s (_ : Fin 1) => M.solution x₀ s)
      (f (x₀, t, fun _ : Fin 1 => M.solution x₀ t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro _
    exact (hs t ht).1
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof _ 1 M.vecDomain M.vecDomain_open f hfan
      x₀ (fun s _ => M.solution x₀ s) hroom hderiv
  set inp : LayerPoint S → Space 1 := fun x _ => layerInput _ _ _ x with hinp
  have hinp_an : ∀ x, AnalyticAt ℝ (fun x : LayerPoint S => (x, inp x)) x := by
    intro x
    apply analyticAt_id.prod
    apply AnalyticAt.pi
    intro _
    exact layerInput_analytic _ _ _ x (Set.mem_univ _)
  have hinp_c : Continuous (fun x : LayerPoint S => (x, inp x)) :=
    continuous_iff_continuousAt.mpr fun x => (hinp_an x).continuousAt
  set V : Set (LayerPoint S) := M.domain ∩ (fun x => (x, inp x)) ⁻¹' U with hV
  have hVopen : IsOpen V := M.domain_open.inter (hU.preimage hinp_c)
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀, ?_⟩
    show (x₀, inp x₀) ∈ U
    have : inp x₀ = fun _ : Fin 1 => M.solution x₀ 0 := by
      funext _; rw [hs0]
    rw [this]
    exact hbase
  have hloc : (fun x => Φ ((x, inp x), 1) 0) =ᶠ[𝓝 x₀] fun x => M.solution x 1 := by
    filter_upwards [hVopen.mem_nhds hx₀V] with x hx
    obtain ⟨hxD, hxU⟩ := hx
    have hxU' : (x, inp x) ∈ U := hxU
    have huniq := M.solution_unique x hxD (fun s => Φ ((x, inp x), s) 0)
      (by rw [hinit x (inp x) hxU'])
      (fun t ht => by
        have h1 := ((hode x (inp x) hxU' t ht).1).2.2.1
        exact h1)
      (fun t ht => hasDerivAt_pi.mp (hode x (inp x) hxU' t ht).2 0)
    exact huniq (right_mem_Icc.mpr zero_le_one)
  have han : AnalyticAt ℝ (fun x => Φ ((x, inp x), 1) 0) x₀ := by
    have hpair : AnalyticAt ℝ (fun x : LayerPoint S => ((x, inp x), (1 : ℝ))) x₀ :=
      (hinp_an x₀).prod analyticAt_const
    have hcomp := AnalyticAt.comp (g := Φ) (f := fun x : LayerPoint S => ((x, inp x), (1 : ℝ)))
      (hΦ _ ⟨hx₀V.2, right_mem_Icc.mpr zero_le_one⟩) hpair
    exact analyticAt_pi_iff.mp hcomp 0
  exact han.congr hloc

end BaseRoom

#print axioms BaseRoom.exists_solution
#print axioms BaseRoom.actual_unique
#print axioms BaseRoom.transfer_analytic

end Hilbert16.BoxKernels
