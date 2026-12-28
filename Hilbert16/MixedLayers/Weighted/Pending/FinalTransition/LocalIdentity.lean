import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.BallBound
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.RawIdentity
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.RawParent
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.TransitionDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Local equality with a final holomorphic remainder -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

def remainder (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (hν : 0 ≤ X.charge t.prefixValues)
    (x : ComplexSpace (n + k)) : ℂ :=
  let P := widePres X (X.charge t.prefixValues) hν (X.finalBin t.prefixValues)
  P.extract t.band.val t.band.isLt.le t.prefixValues x -
    ∑ c ∈ ((X.plan array R').truncation t ht).terms,
      Complex.exp (-(c : ℂ) * flagScales X.baseExtension x t.band) *
        P.extract (t.band.val + 1) t.band.isLt (Fin.snoc t.prefixValues c) x

/-- The raw transition agrees locally with a single final-bin remainder, including terminal children. -/
theorem transition_eqOn (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) (t : TransitionRequest m)
    (ht : t ∈ (X.plan array R').working.transitions) (harray : array = X.array)
    (hpres : ¬ labelAbsent (X.jet array).tree t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : X.lead < t.band) (hb : X.binLimit ≤ t.band.val)
    (hν : 0 ≤ X.charge t.prefixValues) :
    EqOn (X.transitionFun array t ((X.plan array R').truncation t ht).terms)
      (remainder X array R' t ht hν)
      {x | complexOrdinaryPart x ∈ X.planRoom array
        (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working} := by
  intro x hx
  unfold MixedWeightedChart.transitionFun remainder
  rw [X.final_rawFun_parent array t hpres hj hν hb]
  change (X.pres _ hν true (X.finalBin t.prefixValues)).extract
    t.band.val t.band.isLt.le t.prefixValues x - _ = _
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  have hchild := finalTransition_child_eq X array harray R' t ht hj hν hb c hc x hx
  rw [hchild, X.finalBin_snoc t.band.val t.prefixValues c hb]
  rfl

theorem agreement_open (X : MixedWeightedChart word A) (array : PairedArray m n b)
    (R' : PacketRequest m n k b) :
    IsOpen {x : ComplexSpace (n + k) | complexOrdinaryPart x ∈ X.planRoom array
      (buildInitialSourcePlan ((X.jet array).toCore X.nodes_pos) R').toPlannedPacketRequest.working} :=
  (X.isOpen_planRoom array _).preimage (continuous_pi fun j => continuous_apply (Fin.castAdd k j))

end Hilbert16.MixedLayers.FinalTransitionProof
