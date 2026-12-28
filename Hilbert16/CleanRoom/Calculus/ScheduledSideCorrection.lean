import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledLocalCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledSideDomain
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeFunctions
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeOrder
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-! # Cauchy correction up to the lateral sides

At a point on a side the glued function agrees locally with
the outer piece. The interior source estimate and continuity
of this last piece suffice for correction on the closed cut.
Source: `03-separation.tex:270–294,315–411,435–481`,
`04-calculus.tex:34–77,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}
  {a x K η : ℝ} {s : Bool} {z : ℂ} {H : RateThreshold m}

theorem sideSign_local (up : 0 < signedHeight s z) :
    ∀ᶠ v in 𝓝 z, wedgeSign v = s := by
  have cont : Continuous (signedHeight s) := continuous_const.mul Complex.continuous_im
  exact (cont.continuousAt.eventually (lt_mem_nhds up)).mono (fun v hv => wedgeSign_of_pos hv)

theorem sideCorrection (price : 0 ≤ K) (tol : 0 < η) :
    ∃ start, ∀ {T : PacketTest F n b R} {p : Fin m} {a : ℝ} {H : RateThreshold m}
      (σ : StateSeams T H p) (f : Bool → Fin m → ℂ → ℂ),
      T.geometry.commonStart < a → start < a →
      let g := fun z => σ.glue (wedgeSign z) (f (wedgeSign z)) z
      (∀ z, z ∈ coupledDomain T.geometry (wedgeSign z) p → a ≤ z.re →
        ContDiffAt ℝ 1 g z ∧ ‖pathDefect g z‖ ≤ K * Real.exp (-z.re) ∧ |z.im| ≤ 1) →
      (∀ s z, z ∈ (T.geometry.room s p).belowSide → a ≤ z.re → ContinuousAt (f s p) z) →
      ∃ h : ℂ → ℂ, DiffContOnCl ℂ h (sideCut T p a) ∧ ∀ z, ‖h z - g z‖ ≤ η := by
  obtain ⟨start, correct⟩ := localCorrection price tol
  refine ⟨start, ?_⟩
  intro T p a H σ f past late g smooth outer
  have inside (v) (hv : v ∈ sideCut T p a) := smooth v (sideCut_coupled hv) (le_of_lt hv.2)
  apply correct (sideCut_open T p a)
  · exact fun v hv => (inside v hv).1.contDiffWithinAt
  · intro v hv
    obtain ⟨after, below⟩ := sideCut_closed hv
    have started := past.trans_le after
    let s := wedgeSign v
    rcases (below s).lt_or_eq with low|edge
    · have mem := mem_coupledDomain_of_nonneg_below_outer_side _ _ _ started (wedgeSign_height v) low
      exact (smooth v mem after).1.continuousAt.continuousWithinAt
    have good := (wedgeSign_on_side (T := T) started edge).2
    have room := sideAboveGood (T := T) started good.le edge.le
    have high := ((T.geometry.room s p).collar_small _ room.1.1).1.trans good
    have localValue : g =ᶠ[𝓝 v] f s p := by
      refine Filter.EventuallyEq.trans ?_ (sideOuterPiece σ (f s) started good.le edge.le)
      filter_upwards [sideSign_local high] with w eq
      unfold g
      rw [eq]
    exact ((outer s v ⟨room.1, edge.le⟩ after).congr localValue.symm).continuousWithinAt
  · exact fun v hv => ⟨late.trans hv.2, (inside v hv).2.2⟩
  · exact fun v hv => (inside v hv).2.1

#print axioms sideCorrection

end Hilbert16.CleanRoom.Route
