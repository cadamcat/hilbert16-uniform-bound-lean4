import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RetestRooms
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerLeafBridge
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerRawValue
import Hilbert16.OneRateLayers.Pending.LayerTerminalCoefficient
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.Pending.PrefixDomainOpen
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerPrefixUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.LayerRawLatePrefix
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateLeading
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateTerminalLimit
/-! # The unused zero child at the final layer cut

The zero-child extraction uses the same prefix value as the parent.
At the last cut that value is the ordinary leaf value, identified with
its terminal coefficient on the room fitted to the request.
Source: `04-calculus.tex:1107–1137`, `07-regular.tex:478–509`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Refinement
open scoped Topology

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a} {S : LayerSpec} {C : LayerCertificate K S}
  {rect : LayerRectification S} {norm : LayerFormalNormalization rect}
  {B : LayerLibrarySize norm} {Φ : LayerComplexPassage B}
  {A : PrimitiveFlagMap (.layer S C) D} {A' : PrimitiveFlagMap (.layer S C) D'}

/-- At the final unused cut, the actual parent and its terminal zero
child have the same germ on the ordinary plan room. -/
theorem layerCore_unused_terminal_germ (X : LayerChargeDescription Φ) (fit : B.Compatible C)
    (R : PrimitiveRetest A A') (word : List (Fin a)) (sign : Bool)
    (j : Fin M) (outside : j ∉ range R.oldNode) (depth : j.val + 1 = M) (α : Space j.val)
    (absent : labelAbsent (layerTree X C A' word) sign (PacketLabel.child j α 0) ↔
      labelAbsent (layerTree X C A' word) sign ⟨j.castSucc, α⟩)
    {u v : FlagLift F'} {x : ComplexSpace (N + L)}
    (left : RepresentativeAt ((layerCore X C fit A' word).raw sign ⟨j.castSucc, α⟩) u x)
    (right : RepresentativeAt ((layerCore X C fit A' word).raw sign (PacketLabel.child j α 0)) v x)
    (W : PacketRequest M N L b')
    (requested : ¬ labelAbsent (layerTree X C A' word) sign ⟨j.castSucc, α⟩ →
      W.RequestedMainLabel sign (PacketLabel.child j α 0))
    (inPlan : complexOrdinaryPart x ∈ layerPlanRoom X C fit A' word W) :
    UnusedSeam (layerCore X C fit A' word).toPacketAtlas j α sign x u v := by
  classical
  let parent : PacketLabel M := ⟨j.castSucc, α⟩
  let child := PacketLabel.child j α 0
  let core := layerCore X C fit A' word
  have childLast : child.1 = Fin.last M := Fin.ext depth
  let ν := child.terminalExponent childLast
  have noLead : (layerLeadNode A').val ≠ j.val := fun same =>
    outside ⟨layerLeadNode A, (layerLeading_retest R).1.symm.trans (Fin.ext same)⟩
  have afterLead : (layerLeadNode A').val < j.val := by
    have bound := (layerLeadNode A').isLt
    omega
  have parentRoot : parent.1 ≠ 0 := fun eq =>
    ((Nat.zero_le (layerLeadNode A').val).trans_lt afterLead).ne' (congrArg Fin.val eq)
  have childRoot : child.1 ≠ 0 := fun eq => Nat.succ_ne_zero j.val (congrArg Fin.val eq)
  have parentLast : parent.1 ≠ Fin.last M := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have lateGuard : ¬ parent.1.val ≤ (layerLeadNode A').val := not_le_of_gt afterLead
  have equal : layerRawFun X C A' word sign child =ᶠ[𝓝 x] layerRawFun X C A' word sign parent := by
    by_cases missing : labelAbsent (layerTree X C A' word) sign parent
    · unfold layerRawFun
      rw [ite_eq_right childRoot, ite_eq_right parentRoot, ite_eq_left (absent.mpr missing), ite_eq_left missing]
    · have childPresent : ¬ labelAbsent (layerTree X C A' word) sign child := fun h => missing (absent.mp h)
      have parentRaw := layerCore_raw_late_prefix X fit A' word sign j α afterLead
      unfold layerPrefixRaw at parentRaw
      rw [ite_eq_right missing, dite_eq_right lateGuard] at parentRaw
      have rep := parentRaw ▸ left
      have parentInside : x ∈ layerPrefixDomain X C word (layerChartData A') j.val := rep.contains
      obtain ⟨domain, values⟩ := layerPrefix_snoc_zero_of_unused X word R (layerChartData A') j outside α
      have childInside : x ∈ layerPrefixDomain X C word (layerChartData A') (j.val + 1) := domain.symm ▸ parentInside
      have lastValue (d : ℕ) (bound : d ≤ M) (last : d = M) (γ : Space d) (y : ComplexSpace (N + L))
          (hy : y ∈ layerPrefixDomain X C word (layerChartData A') d) :
          layerPrefixValue X C word (layerChartData A') d bound γ y =
            layerLeafValue X C word A' (fun l => γ (Fin.cast last.symm l)) (complexOrdinaryPart y) := by
        subst d
        exact layerPrefixValue_last_eq_leafValue X C word A' γ y hy
      have valueAtLeaf (y : ComplexSpace (N + L)) (hy : y ∈ layerPrefixDomain X C word (layerChartData A') (j.val + 1)) :
          layerPrefixValue X C word (layerChartData A') (j.val + 1) j.isLt (Fin.snoc α 0) y =
            layerLeafValue X C word A' ν (complexOrdinaryPart y) :=
        lastValue _ j.isLt depth (Fin.snoc α 0) y hy
      have planNear := (isOpen_complexOrdinaryPreimage (isOpen_layerPlanRoom X C fit A' word W)).eventually_mem inPlan
      have prefixNear := (isOpen_layerPrefixDomain X C word (layerChartData A') (j.val + 1)).eventually_mem childInside
      filter_upwards [planNear, prefixNear] with y hy hp
      have coefficient := layerRequestedCoefficient_eq_leafValue X C fit A' word W sign child childLast (requested missing) hy
      unfold layerRawFun
      rw [ite_eq_right childRoot, ite_eq_right parentRoot, ite_eq_right childPresent, ite_eq_right missing,
        dite_eq_left childLast, dite_eq_right parentLast, ite_eq_right lateGuard]
      exact coefficient.2.trans ((valueAtLeaf y hp).symm.trans (congrFun values y))
  refine ⟨left, right, equal.mono fun y eq => ?_⟩
  change (core.raw sign child).value right.representative y = (core.raw sign parent).value left.representative y
  rw [layerCore_raw_value, layerCore_raw_value]
  exact eq

#print axioms layerCore_unused_terminal_germ

end Hilbert16.OneRateLayers
