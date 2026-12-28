import Hilbert16.Blueprint.ComplexGerms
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
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagAtlas
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPrefixRaw
import Hilbert16.OneRateLayers.LayerPrefixSmooth
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LayerRawIndependent
import Hilbert16.OneRateLayers.Pending.LayerSourcesAssembly
import Hilbert16.OneRateLayers.Pending.LeadTransitionValue
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix
/-! # The raw functions up to the leading layer band

All formal exponents and all presentation exponents vanish before
the leading node. The zero prefix is present because the presentation
monoid contains zero. Its raw function is the central passage, and
every other prefix in these bands has the zero raw function.
Source: `07-regular.tex:433–459`, `03-separation.tex:62–76`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open private layerCore_raw_eq from Hilbert16.OneRateLayers.Pending.LayerSourcesAssembly
open private layer_support_zero_before from Hilbert16.OneRateLayers.Pending.LeadTransitionValue
open private supportTree_prefix_present from Hilbert16.TerminalAtlas.RootAdapter.Pending.SupportTreeUnusedPrefix

variable {m n k a : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {S : LayerSpec} {R : LayerRectification S}
  {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
  {C : LayerCertificate K S}

open Classical in
/-- Before any leading-node extraction, the raw function depends only on
whether the prescribed prefix is zero. -/
theorem layerCore_raw_before_leading (X : LayerChargeDescription Φ) (fit : B.Compatible C)
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (sign : Bool) (α : PacketLabel m) (early : α.1.val ≤ (layerLeadNode A).val) :
    (layerCore X C fit A word).raw sign α =
      if α.2 = 0 then layerCentral Φ (layerChartData A) word else zeroLifted (FlagLift F) (n + k) := by
  by_cases root : α.1 = 0
  · have zero : α.2 = 0 := by
      have depth : α.1.val = 0 := congrArg Fin.val root
      funext i
      exact Fin.elim0 (depth ▸ i)
    rw [layerCore_raw_eq, layerRaw, ite_eq_left root, ite_eq_left zero]
  have positive : 0 < α.1.val := Nat.pos_of_ne_zero fun h => root (Fin.ext h)
  have notTerminal : α.1 ≠ Fin.last m := by
    intro terminal
    have depth := congrArg Fin.val terminal
    simp only [Fin.val_last] at depth
    have leadBound := (layerLeadNode A).isLt
    omega
  have present : (¬ labelAbsent (layerTree X C A word) sign α) ↔ α.2 = 0 := by
    unfold layerTree
    rw [supportTree_prefix_present _ _ _ sign α positive]
    constructor
    · rintro ⟨ν, active, same⟩
      funext l
      have before : l.val < (layerLeadNode A).val := l.isLt.trans_le early
      let i : Fin m := ⟨l.val, before.trans (layerLeadNode A).isLt⟩
      exact (same l).symm.trans (layer_support_zero_before X A word sign ν active i before)
    · intro zero
      have zeroMonoid : exponentOfCoordinates m (0 : Space m) ∈ layerExponentMonoid A := by
        rw [exponentOfCoordinates_zero]
        exact AddSubmonoid.zero_mem _
      exact ⟨0, Or.inr zeroMonoid, fun _ => by simp only [zero, Pi.zero_apply]⟩
  rw [layerCore_raw_eq]
  unfold layerRaw layerPrefixRaw
  rw [ite_eq_right root]
  by_cases zero : α.2 = 0
  · rw [ite_eq_right (present.mpr zero), dite_eq_right notTerminal, dite_eq_left early, ite_eq_left zero]
  · have absent : labelAbsent (layerTree X C A word) sign α := by
      by_contra active
      exact zero (present.mp active)
    rw [ite_eq_left absent, ite_eq_right zero]

#print axioms layerCore_raw_before_leading

end Hilbert16.OneRateLayers
