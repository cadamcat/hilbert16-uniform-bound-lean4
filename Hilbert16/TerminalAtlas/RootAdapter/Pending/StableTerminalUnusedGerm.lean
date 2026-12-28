import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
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
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.OrdinaryPreimageOpen
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableRawValue
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableTerminalCoefficient
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableLeafBridge
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.StableTransitionDefs
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateLeading
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateTerminalLimit
import Hilbert16.TerminalAtlas.RootAdapter.Pending.StablePrefixUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.StableRawLatePrefix
/-! # The unused zero child at the final stable cut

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
  {K : ScalarKernel a} {S : StableSpec} {C : StableCertificate K S}
  {norm : StableFormalNormalization S}
  {B : StableLibrarySize norm} {Φ : StableComplexPassage B}
  {A : PrimitiveFlagMap (.stable S C) D} {A' : PrimitiveFlagMap (.stable S C) D'}

/-- At the final unused cut, the actual parent and its terminal zero
child have the same germ on the ordinary plan room. -/
theorem stableCore_unused_terminal_germ (X : StableChargeDescription Φ) (fit : B.Compatible C)
    (R : PrimitiveRetest A A') (word : List (Fin a)) (sign : Bool)
    (j : Fin M) (outside : j ∉ range R.oldNode) (depth : j.val + 1 = M) (α : Space j.val)
    (absent : labelAbsent (stableTree X C A' word) sign (PacketLabel.child j α 0) ↔
      labelAbsent (stableTree X C A' word) sign ⟨j.castSucc, α⟩)
    {u v : FlagLift F'} {x : ComplexSpace (N + L)}
    (left : RepresentativeAt ((stableCore X C fit A' word).raw sign ⟨j.castSucc, α⟩) u x)
    (right : RepresentativeAt ((stableCore X C fit A' word).raw sign (PacketLabel.child j α 0)) v x)
    (W : PacketRequest M N L b')
    (requested : ¬ labelAbsent (stableTree X C A' word) sign ⟨j.castSucc, α⟩ →
      W.RequestedMainLabel sign (PacketLabel.child j α 0))
    (inPlan : complexOrdinaryPart x ∈ stablePlanRoom X C fit A' word W) :
    UnusedSeam (stableCore X C fit A' word).toPacketAtlas j α sign x u v := by
  classical
  let parent : PacketLabel M := ⟨j.castSucc, α⟩
  let child := PacketLabel.child j α 0
  let core := stableCore X C fit A' word
  have childLast : child.1 = Fin.last M := Fin.ext depth
  let ν := child.terminalExponent childLast
  have noLead : (stableLeadNode A').val ≠ j.val := fun same =>
    outside ⟨stableLeadNode A, (stableLeading_retest R).1.symm.trans (Fin.ext same)⟩
  have afterLead : (stableLeadNode A').val < j.val := by
    have bound := (stableLeadNode A').isLt
    omega
  have parentRoot : parent.1 ≠ 0 := fun eq =>
    ((Nat.zero_le (stableLeadNode A').val).trans_lt afterLead).ne' (congrArg Fin.val eq)
  have childRoot : child.1 ≠ 0 := fun eq => Nat.succ_ne_zero j.val (congrArg Fin.val eq)
  have parentLast : parent.1 ≠ Fin.last M := fun eq => j.isLt.ne (congrArg Fin.val eq)
  have lateGuard : ¬ parent.1.val ≤ (stableLeadNode A').val := not_le_of_gt afterLead
  have equal : stableRawFun X C A' word sign child =ᶠ[𝓝 x] stableRawFun X C A' word sign parent := by
    by_cases missing : labelAbsent (stableTree X C A' word) sign parent
    · unfold stableRawFun
      rw [ite_eq_right childRoot, ite_eq_right parentRoot, ite_eq_left (absent.mpr missing), ite_eq_left missing]
    · have childPresent : ¬ labelAbsent (stableTree X C A' word) sign child := fun h => missing (absent.mp h)
      have parentRaw := stableCore_raw_late_prefix X fit A' word sign j α afterLead
      unfold stablePrefixRaw at parentRaw
      rw [ite_eq_right missing, dite_eq_right lateGuard] at parentRaw
      have rep := parentRaw ▸ left
      have parentInside : x ∈ stablePrefixDomain X C word (stableChartData A') j.val := rep.contains
      obtain ⟨domain, values⟩ := stablePrefix_snoc_zero_of_unused X word R (stableChartData A') j outside α
      have childInside : x ∈ stablePrefixDomain X C word (stableChartData A') (j.val + 1) := domain.symm ▸ parentInside
      have lastValue (d : ℕ) (bound : d ≤ M) (last : d = M) (γ : Space d) (y : ComplexSpace (N + L))
          (hy : y ∈ stablePrefixDomain X C word (stableChartData A') d) :
          stablePrefixValue X C word (stableChartData A') d bound γ y =
            stableLeafValue X C word A' (fun l => γ (Fin.cast last.symm l)) (complexOrdinaryPart y) := by
        subst d
        exact stablePrefixValue_last_eq_leafValue X C word A' γ y hy
      have valueAtLeaf (y : ComplexSpace (N + L)) (hy : y ∈ stablePrefixDomain X C word (stableChartData A') (j.val + 1)) :
          stablePrefixValue X C word (stableChartData A') (j.val + 1) j.isLt (Fin.snoc α 0) y =
            stableLeafValue X C word A' ν (complexOrdinaryPart y) :=
        lastValue _ j.isLt depth (Fin.snoc α 0) y hy
      have planNear := (isOpen_complexOrdinaryPreimage (isOpen_stablePlanRoom X C fit A' word W)).eventually_mem inPlan
      have prefixNear := (isOpen_stablePrefixDomain X C word (stableChartData A') (j.val + 1)).eventually_mem childInside
      filter_upwards [planNear, prefixNear] with y hy hp
      have coefficient := stableRequestedCoefficient_eq_leafValue X C fit A' word W sign child childLast (requested missing) hy
      unfold stableRawFun
      rw [ite_eq_right childRoot, ite_eq_right parentRoot, ite_eq_right childPresent, ite_eq_right missing,
        dite_eq_left childLast, dite_eq_right parentLast, ite_eq_right lateGuard]
      exact coefficient.2.trans ((valueAtLeaf y hp).symm.trans (congrFun values y))
  refine ⟨left, right, equal.mono fun y eq => ?_⟩
  change (core.raw sign child).value right.representative y = (core.raw sign parent).value left.representative y
  rw [stableCore_raw_value, stableCore_raw_value]
  exact eq

#print axioms stableCore_unused_terminal_germ

end Hilbert16.OneRateLayers
