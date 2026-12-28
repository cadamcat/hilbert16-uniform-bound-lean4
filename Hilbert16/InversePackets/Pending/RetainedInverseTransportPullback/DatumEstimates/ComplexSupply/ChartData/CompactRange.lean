import Mathlib.Topology.MetricSpace.Thickening
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.InterpolantRange
/-! # A common compact chart range for small-amplitude interpolants -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Set Filter Metric Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)}

/-- Compactness is supplied by the real part of the smaller ordinary room,
whose closure lies inside the larger room. A fixed compact thickening of
that real set lies in the chart's analytic domain. The same finite-bump
functions stay in this compact set on the entire strip once their amplitude
is sufficiently small, uniformly before selecting the complex samples.
Source: 04-calculus.tex:46–52,711–727,751–786. -/
theorem chartInterpolation_compact_region (P : ChartFramePacket A word E V)
    (T : PacketRequest m n k b) :
    ∃ compactRange : Set (ComplexSpace n), IsCompact compactRange ∧
      compactRange ⊆ E.domain ∧
      compactRange ⊆ (P.data.plan T).working.ordinary.larger ∧
      ∃ tolerance : ℝ, 0 < tolerance ∧
      ∀ (Q : OrdinaryInterpolationRequest n b), Q.room = (P.data.plan T).working.ordinary →
        ∀ (S : OrdinaryInterpolationScheme Q) (D : OrdinaryInterpolationDatum Q)
          (bump : ℝ), 0 < bump → bump ≤ S.scale →
          ∀ I : LowerJetInterpolant Q D S.scale bump S.constant,
            ((Q.matchOrder + 3 : ℕ) : ℝ) * S.constant * interpolationAmplitude D bump < tolerance →
            ∀ z ∈ interpolationStrip Q.width, |z.im| ≤ 1 → I.test.value z ∈ compactRange := by
  let O := (P.data.plan T).working.ordinary
  let realSet : Set (ComplexSpace n) := {w | ∀ j, (w j).im = 0}
  have hreal : IsClosed realSet := by
    have heq : realSet = ⋂ j, {w : ComplexSpace n | (w j).im = 0} := by
      ext w
      simp [realSet]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_eq
      (Complex.continuous_im.comp (continuous_apply j)) continuous_const
  let realRoom := closure O.smaller ∩ realSet
  have hcompact : IsCompact realRoom := O.compact_closure.inter_right hreal
  have hroom : realRoom ⊆ O.larger := fun _ hw => O.closure_inside hw.1
  have hchart : realRoom ⊆ E.domain := by
    intro w hw
    let t : Space n := fun j => (w j).re
    have hwreal : (fun j => (t j : ℂ)) = w := by
      funext j
      apply Complex.ext
      · rfl
      · exact (hw.2 j).symm
    have ht := P.data.ordinary_room T t (by rw [hwreal]; exact hroom hw)
    rw [P.ordinaryDomain_frame] at ht
    have hE := E.ball_domain t ht
    change (fun j => (t j : ℂ)) ∈ E.domain at hE
    rwa [hwreal] at hE
  obtain ⟨δ, hδ, hinside⟩ := hcompact.exists_cthickening_subset_open
    (E.domain_open.inter O.larger_open) (fun w hw => ⟨hchart hw, hroom hw⟩)
  refine ⟨cthickening δ realRoom, hcompact.cthickening,
    fun w hw => (hinside hw).1, fun w hw => (hinside hw).2, δ, hδ, ?_⟩
  intro Q hQ S D bump hbump hbounded I hamp z hz hheight
  obtain ⟨t, ht, hsegment⟩ := selectedInterpolant_strip_segment S D bump hbump hbounded I z hz hheight
  let s : ComplexSpace n := fun j => ((b j + t * (D.jet 0 j - b j) : ℝ) : ℂ)
  have hsroom : s ∈ Q.room.smaller := by
    convert Q.room.smaller_convex.add_smul_sub_mem Q.room.contains_germ D.value_room ht using 1
    ext j
    simp [s]
  have hs : s ∈ realRoom := by
    refine ⟨subset_closure ?_, ?_⟩
    · rw [hQ] at hsroom
      exact hsroom
    · intro j
      exact Complex.ofReal_im _
  apply thickening_subset_cthickening δ realRoom
  apply mem_thickening_iff.mpr
  refine ⟨s, hs, ?_⟩
  rw [dist_eq_norm]
  exact hsegment.trans_lt hamp

end Hilbert16.InversePackets.DatumEstimates
