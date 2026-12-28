import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Flows.ODEDependence
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLipschitz
import Hilbert16.TerminalAnnuli.MixedProjections
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Uniqueness and analytic transfer of undamped mixed passages

Every solution in the state disk stays in the closed tube where the field is
Lipschitz, so it agrees with the chosen passage. Analytic dependence of the
nearby family then gives analyticity of the transfer on the whole admitted
domain.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology NNReal

variable {S : MixedSpec} (M : MixedRoom S)

namespace MixedRoom

/-- The chosen mixed passage (zero outside the admitted domain). -/
def solution (x : MixedPoint S) : ℝ → ℝ := by
  classical
  exact if hx : x ∈ M.domain then Classical.choose (mixed_exists_solution M x hx)
    else fun _ => 0

theorem solution_spec (x : MixedPoint S) (hx : x ∈ M.domain) :
    M.solution x 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (M.solution x) (mixedField S x t (M.solution x t)) t ∧
        |M.solution x t - M.solution x 0| ≤ (S.stateRadius - M.inRad) / 4 := by
  classical
  have h := Classical.choose_spec (mixed_exists_solution M x hx)
  simp only [solution, hx, dite_true]
  exact h

/-- The chosen passage stays at distance at most a quarter-gap plus the input
radius from the state center. -/
theorem solution_center (x : MixedPoint S) (hx : x ∈ M.domain) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    |M.solution x t - S.stateCenter| < M.inRad + (S.stateRadius - M.inRad) / 4 := by
  obtain ⟨h0, h⟩ := M.solution_spec x hx
  have hz0 := (undampedMixedDomain_facts S M.amp M.inRad M.pSlack M.maxSlope x hx).2.2.2.2.2.2.2.1
  have h1 := (h t ht).2
  rw [h0] at h1
  calc |M.solution x t - S.stateCenter|
      ≤ |M.solution x t - mixedInput S.left.count S.right.count S.ordinaryDimension x| +
        |mixedInput S.left.count S.right.count S.ordinaryDimension x - S.stateCenter| :=
        abs_sub_le _ _ _
    _ < (S.stateRadius - M.inRad) / 4 + M.inRad := by linarith
    _ = M.inRad + (S.stateRadius - M.inRad) / 4 := by ring

/-- Uniqueness: every solution in the state disk with the same input is the
chosen passage on the normalized interval. -/
theorem solution_unique (x : MixedPoint S) (hx : x ∈ M.domain) (y : ℝ → ℝ)
    (hy0 : y 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x)
    (hroom : ∀ t ∈ Icc (0 : ℝ) 1, |y t - S.stateCenter| < S.stateRadius)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt y (mixedField S x t (y t)) t) :
    EqOn y (M.solution x) (Icc 0 1) := by
  have hampS := M.amp_lt_profile
  obtain ⟨hs0, hs⟩ := M.solution_spec x hx
  obtain ⟨hL, _, _, _, _, _, _, hz0, hη⟩ :=
    undampedMixedDomain_facts S M.amp M.inRad M.pSlack M.maxSlope x hx
  set R' := (S.stateRadius + M.inRad) / 2 with hR'
  have hR'R : R' < S.stateRadius := by rw [hR']; linarith [M.inRad_small]
  have hδ : 0 < S.stateRadius - R' := by linarith
  have hvar := mixed_solution_variation S M.amp M.inRad M.pSlack M.maxSlope M.amp_pos
    M.amp_small M.pSlack_small x hx 1 le_rfl y (fun t => mixedField S x t (y t)) hy
    (fun t ht => ⟨y t, hroom t ht, le_rfl⟩)
  have htube : ∀ (z : ℝ → ℝ), z 0 = mixedInput S.left.count S.right.count S.ordinaryDimension x →
      (∀ t ∈ Icc (0 : ℝ) 1, |z t - z 0| ≤ (S.stateRadius - M.inRad) / 4) →
      ∀ t ∈ Icc (0 : ℝ) 1, |z t - S.stateCenter| ≤ R' := by
    intro z hz0' hzv t ht
    have h1 := hzv t ht
    rw [hz0'] at h1
    have h2 := abs_le.mp h1
    have h3 := abs_lt.mp hz0
    rw [abs_le, hR']
    constructor <;> linarith [M.inRad_small]
  have hyt := htube y hy0 (fun t ht => (hvar t ht).trans M.variation)
  have hst := htube (M.solution x) hs0 (fun t ht => (hs t ht).2)
  set K : ℝ≥0 := ⟨mixedLength S.left.count S.right.count S.ordinaryDimension x *
    (2 * S.field.bound / (S.stateRadius - R')), by
      have := S.field.bound_positive; positivity⟩ with hK
  have hLip : ∀ t ∈ Ico (0 : ℝ) 1, LipschitzOnWith K (fun z => mixedField S x t z)
      {z | |z - S.stateCenter| ≤ R'} := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro z₁ h₁ z₂ h₂
    obtain ⟨hP1, hP2⟩ := mixedProfiles_mem S M.amp M.inRad M.pSlack M.maxSlope hampS x hx t
      (Ico_subset_Icc_self ht)
    have h := mixedField_state_lipschitz S _ _ _ hP1 hP2 (hη.trans M.pSlack_small) R' hR'R
      z₁ z₂ h₁ h₂
    show |mixedField S x t z₁ - mixedField S x t z₂| ≤
      mixedLength S.left.count S.right.count S.ordinaryDimension x *
        (2 * S.field.bound / (S.stateRadius - R')) * |z₁ - z₂|
    simp only [mixedField]
    rw [← mul_sub, abs_mul, abs_of_pos hL, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hL.le
  have hyc : ContinuousOn y (Icc 0 1) := fun t ht => (hy t ht).continuousAt.continuousWithinAt
  have hsc : ContinuousOn (M.solution x) (Icc 0 1) :=
    fun t ht => (hs t ht).1.continuousAt.continuousWithinAt
  exact ODE_solution_unique_of_mem_Icc_right (s := fun _ => {z | |z - S.stateCenter| ≤ R'})
    hLip hyc (fun t ht => (hy t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t ht => hyt t (Ico_subset_Icc_self ht))
    hsc (fun t ht => (hs t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt)
    (fun t ht => hst t (Ico_subset_Icc_self ht)) (by rw [hy0, hs0])

end MixedRoom

/-- The state-domain lift to vector states of dimension one. -/
def mixedVecDomain (M : MixedRoom S) : Set (MixedPoint S × ℝ × Space 1) :=
  {w | (w.1, w.2.1, w.2.2 0) ∈ mixedStateDomain S M.amp M.inRad M.pSlack M.maxSlope}

theorem mixedVecProj_analytic (w : MixedPoint S × ℝ × Space 1) :
    AnalyticAt ℝ (fun w : MixedPoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0)) w := by
  apply analyticAt_fst.prod
  apply (analyticAt_fst.comp analyticAt_snd).prod
  exact ((ContinuousLinearMap.proj 0 : Space 1 →L[ℝ] ℝ).analyticAt _).comp
    (analyticAt_snd.comp analyticAt_snd)

theorem mixedVecDomain_open : IsOpen (mixedVecDomain M) :=
  (mixedStateDomain_open S M.amp M.inRad M.pSlack M.maxSlope).preimage
    (continuous_iff_continuousAt.mpr fun w => (mixedVecProj_analytic w).continuousAt)

/-- The transfer of the chosen passage is analytic on the admitted domain.
Uses the analytic ODE dependence package as a named input. -/
theorem MixedRoom.transfer_analytic :
    AnalyticOnNhd ℝ (fun x => M.solution x 1) M.domain := by
  intro x₀ hx₀
  have hampS := M.amp_lt_profile
  obtain ⟨hs0, hs⟩ := M.solution_spec x₀ hx₀
  set f : MixedPoint S × ℝ × Space 1 → Space 1 :=
    fun w _ => mixedField S w.1 w.2.1 (w.2.2 0) with hf
  have hfan : AnalyticOnNhd ℝ f (mixedVecDomain M) := by
    intro w hw
    apply AnalyticAt.pi
    intro _
    exact AnalyticAt.comp (g := fun w : MixedPoint S × ℝ × ℝ => mixedField S w.1 w.2.1 w.2.2)
      (f := fun w : MixedPoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0))
      (mixedField_analytic S M.amp M.inRad M.pSlack M.maxSlope hampS M.pSlack_small _ hw)
      (mixedVecProj_analytic w)
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      (x₀, t, fun _ : Fin 1 => M.solution x₀ t) ∈ mixedVecDomain M := by
    intro t ht
    show (x₀, t, M.solution x₀ t) ∈ mixedStateDomain S M.amp M.inRad M.pSlack M.maxSlope
    refine mixedStateDomain_mem S M.amp M.inRad M.pSlack M.maxSlope hampS x₀ hx₀ t ht _ ?_
    have := M.solution_center x₀ hx₀ t ht
    linarith [M.inRad_small]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s (_ : Fin 1) => M.solution x₀ s)
      (f (x₀, t, fun _ : Fin 1 => M.solution x₀ t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro _
    exact (hs t ht).1
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof _ 1 (mixedVecDomain M) (mixedVecDomain_open M) f hfan
      x₀ (fun s _ => M.solution x₀ s) hroom hderiv
  set inp : MixedPoint S → Space 1 :=
    fun x _ => mixedInput S.left.count S.right.count S.ordinaryDimension x with hinp
  have hinp_an : ∀ x, AnalyticAt ℝ (fun x : MixedPoint S => (x, inp x)) x := by
    intro x
    apply analyticAt_id.prod
    apply AnalyticAt.pi
    intro _
    exact mixedInput_analytic _ _ _ x (Set.mem_univ _)
  have hinp_c : Continuous (fun x : MixedPoint S => (x, inp x)) :=
    continuous_iff_continuousAt.mpr fun x => (hinp_an x).continuousAt
  set V : Set (MixedPoint S) := M.domain ∩ (fun x => (x, inp x)) ⁻¹' U with hV
  have hVopen : IsOpen V :=
    (undampedMixedDomain_open S M.amp M.inRad M.pSlack M.maxSlope).inter (hU.preimage hinp_c)
  have hx₀V : x₀ ∈ V := by
    refine ⟨hx₀, ?_⟩
    show (x₀, inp x₀) ∈ U
    have : inp x₀ = fun _ : Fin 1 => M.solution x₀ 0 := by
      funext _
      rw [hs0]
    rw [this]
    exact hbase
  have hloc : (fun x => Φ ((x, inp x), 1) 0) =ᶠ[𝓝 x₀] fun x => M.solution x 1 := by
    filter_upwards [hVopen.mem_nhds hx₀V] with x hx
    obtain ⟨hxD, hxU⟩ := hx
    have hxU' : (x, inp x) ∈ U := hxU
    have huniq := M.solution_unique x hxD (fun s => Φ ((x, inp x), s) 0)
      (by rw [hinit x (inp x) hxU'])
      (fun t ht => ((hode x (inp x) hxU' t ht).1).2.1)
      (fun t ht => hasDerivAt_pi.mp (hode x (inp x) hxU' t ht).2 0)
    exact huniq (right_mem_Icc.mpr zero_le_one)
  have han : AnalyticAt ℝ (fun x => Φ ((x, inp x), 1) 0) x₀ := by
    have hpair : AnalyticAt ℝ (fun x : MixedPoint S => ((x, inp x), (1 : ℝ))) x₀ :=
      (hinp_an x₀).prod analyticAt_const
    have hcomp := AnalyticAt.comp (g := Φ) (f := fun x : MixedPoint S => ((x, inp x), (1 : ℝ)))
      (hΦ _ ⟨hx₀V.2, right_mem_Icc.mpr zero_le_one⟩) hpair
    exact analyticAt_pi_iff.mp hcomp 0
  exact han.congr hloc

#print axioms MixedRoom.solution_unique
#print axioms MixedRoom.transfer_analytic

end Hilbert16.TerminalAnnuli
