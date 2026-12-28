import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.Domain
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.DampedMixed.Pending.FlowDeriv
import Hilbert16.BoxKernels.DampedMixed.Room
import Hilbert16.Flows.ODEDependence
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
/-!
# The damped mixed transfer has nonzero derivative in its input state

The damped field does not read the input slot. Moving only the input state,
the local analytic flow along the chosen passage is the chosen passage of the
moved point, so the transfer is the time-one map of an analytic scalar flow
and its input derivative is nonzero.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {S : MixedSpec}

/-- Replace the input state of a mixed point. -/
def withInput (x : MixedPoint S) (y : ℝ) : MixedPoint S :=
  (mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm
    (mixedLength _ _ _ x, mixedSlope _ _ _ x, mixedLeft _ _ _ x, mixedRight _ _ _ x, y,
      mixedParam _ _ _ x)

theorem withInput_apply (x : MixedPoint S) (y : ℝ) :
    mixedEquiv _ _ _ (withInput x y) =
      (mixedLength _ _ _ x, mixedSlope _ _ _ x, mixedLeft _ _ _ x, mixedRight _ _ _ x, y,
        mixedParam _ _ _ x) :=
  (mixedEquiv _ _ _).apply_symm_apply _

@[simp] theorem withInput_input (x : MixedPoint S) (y : ℝ) :
    mixedInput _ _ _ (withInput x y) = y :=
  congrArg (fun w => w.2.2.2.2.1) (withInput_apply x y)

theorem withInput_self (x : MixedPoint S) :
    withInput x (mixedInput _ _ _ x) = x := by
  apply (mixedEquiv S.left.count S.right.count S.ordinaryDimension).injective
  rw [withInput_apply]
  rfl

theorem withInput_field (x : MixedPoint S) (y t z : ℝ) :
    dampedField S (withInput x y) t z = dampedField S x t z := by
  have h := withInput_apply x y
  have hL : mixedLength _ _ _ (withInput x y) = mixedLength _ _ _ x := congrArg (fun w => w.1) h
  have hW : mixedSlope _ _ _ (withInput x y) = mixedSlope _ _ _ x :=
    congrArg (fun w => w.2.1) h
  have hE : mixedLeft _ _ _ (withInput x y) = mixedLeft _ _ _ x :=
    congrArg (fun w => w.2.2.1) h
  have hH : mixedRight _ _ _ (withInput x y) = mixedRight _ _ _ x :=
    congrArg (fun w => w.2.2.2.1) h
  have hη : mixedParam _ _ _ (withInput x y) = mixedParam _ _ _ x :=
    congrArg (fun w => w.2.2.2.2.2) h
  simp only [dampedField, mixedField, hL, hW, hE, hH, hη]

theorem withInput_continuous (x : MixedPoint S) : Continuous (withInput x) := by
  unfold withInput
  exact (mixedEquiv _ _ _).symm.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))))

namespace DampedRoom

variable (M : DampedRoom S)

/-- The input derivative of the damped transfer is nonzero. -/
theorem transfer_input_deriv_ne (x₀ : MixedPoint S) (hx₀ : x₀ ∈ M.domain) :
    deriv (fun y => M.solution (withInput x₀ y) 1) (mixedInput _ _ _ x₀) ≠ 0 := by
  have hampS := M.amp_lt_profile
  obtain ⟨hs0, hs⟩ := M.solution_spec x₀ hx₀
  set f : MixedPoint S × ℝ × Space 1 → Space 1 :=
    fun w _ => dampedField S w.1 w.2.1 (w.2.2 0) with hf
  have hfan : AnalyticOnNhd ℝ f M.vecDomain := by
    intro w hw
    apply AnalyticAt.pi
    intro _
    exact AnalyticAt.comp (g := fun w : MixedPoint S × ℝ × ℝ => dampedField S w.1 w.2.1 w.2.2)
      (f := fun w : MixedPoint S × ℝ × Space 1 => (w.1, w.2.1, w.2.2 0))
      (dampedField_analytic S M.amp M.inRad M.pSlack hampS M.pSlack_small _ hw)
      (mixedVecProj_analytic w)
  have hroom : ∀ t ∈ Icc (0 : ℝ) 1,
      (x₀, t, fun _ : Fin 1 => M.solution x₀ t) ∈ M.vecDomain := by
    intro t ht
    show (x₀, t, M.solution x₀ t) ∈ dampedStateDomain S M.amp M.inRad M.pSlack
    refine dampedStateDomain_mem S M.amp M.inRad M.pSlack hampS x₀ hx₀ t ht _ ?_
    have := M.solution_center x₀ hx₀ t ht
    linarith [M.inRad_small]
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s (_ : Fin 1) => M.solution x₀ s)
      (f (x₀, t, fun _ : Fin 1 => M.solution x₀ t)) t := by
    intro t ht
    apply hasDerivAt_pi.mpr
    intro _
    exact (hs t ht).1
  obtain ⟨U, Φ, hU, hbase, hΦ, hinit, hode⟩ :=
    Packages.analytic_ode_dependence_proof _ 1 M.vecDomain M.vecDomain_open f hfan
      x₀ (fun s _ => M.solution x₀ s) hroom hderiv
  set y₀ := mixedInput _ _ _ x₀ with hy₀
  have hbase' : (x₀, fun _ : Fin 1 => y₀) ∈ U := by
    have : (fun _ : Fin 1 => M.solution x₀ 0) = fun _ : Fin 1 => y₀ := by
      funext _; rw [hs0]
    rw [← this]; exact hbase
  have hne := flow_state_deriv_ne M.vecDomain f hfan U Φ hU hΦ hinit hode x₀ y₀ hbase'
  -- the flow is the chosen passage of the moved point
  have hcU : Continuous fun y : ℝ => (x₀, fun _ : Fin 1 => y) :=
    continuous_const.prodMk (continuous_pi fun _ => continuous_id)
  have hcD : Continuous fun y : ℝ => withInput x₀ y := withInput_continuous x₀
  have hev : ∀ᶠ y in 𝓝 y₀, (x₀, fun _ : Fin 1 => y) ∈ U ∧ withInput x₀ y ∈ M.domain := by
    have h0 : withInput x₀ y₀ ∈ M.domain := by rw [hy₀, withInput_self]; exact hx₀
    have h1 : ∀ᶠ y in 𝓝 y₀, (x₀, fun _ : Fin 1 => y) ∈ U :=
      hcU.continuousAt.preimage_mem_nhds (hU.mem_nhds hbase')
    have h2 : ∀ᶠ y in 𝓝 y₀, withInput x₀ y ∈ M.domain :=
      hcD.continuousAt.preimage_mem_nhds
        ((dampedMixedDomain_open S M.amp M.inRad M.pSlack).mem_nhds h0)
    exact h1.and h2
  have hloc : (fun y => Φ ((x₀, fun _ : Fin 1 => y), 1) 0) =ᶠ[𝓝 y₀]
      fun y => M.solution (withInput x₀ y) 1 := by
    filter_upwards [hev] with y hy
    obtain ⟨hyU, hyD⟩ := hy
    have huniq := M.solution_unique (withInput x₀ y) hyD (fun s => Φ ((x₀, fun _ => y), s) 0)
      (by rw [hinit x₀ _ hyU, withInput_input])
      (fun t ht => by
        obtain ⟨m', hm'⟩ := mem_iUnion.mp (hode x₀ _ hyU t ht).1
        exact hm'.2.1)
      (fun t ht => by
        rw [withInput_field]
        exact hasDerivAt_pi.mp (hode x₀ _ hyU t ht).2 0)
    exact huniq (right_mem_Icc.mpr zero_le_one)
  rw [← hloc.deriv_eq]
  exact hne

end DampedRoom

end Hilbert16.BoxKernels
