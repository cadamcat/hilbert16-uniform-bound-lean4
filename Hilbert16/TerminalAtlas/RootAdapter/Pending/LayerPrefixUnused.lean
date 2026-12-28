import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.LaterArgumentBounds
import Hilbert16.OneRateLayers.Pending.LayerExponentPos
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FlagPresentationUnusedExtraction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateLeading
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateUnusedExponents
/-! # The layer prefix at an unused coordinate

Appending a zero entry at an unused node gives the same prefix domain
and the same weighted prefix function on the fine chart.
Source: `03-separation.tex:132–147`, `04-calculus.tex:1107–1137`,
`07-regular.tex:449–509`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k M N L a : ℕ} {F : FlagSignature m k} {F' : FlagSignature M L}
  {b : Space n} {b' : Space N} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' N b'}
  {K : ScalarKernel a} {S : LayerSpec} {C : LayerCertificate K S}
  {rect : LayerRectification S} {norm : LayerFormalNormalization rect}
  {B : LayerLibrarySize norm} {Φ : LayerComplexPassage B}
  {A : PrimitiveFlagMap (.layer S C) D} {A' : PrimitiveFlagMap (.layer S C) D'}
  {E' : FlagChartExtension D'}

/-- The selected layer prefix is unchanged across an inserted zero child. -/
theorem layerPrefix_snoc_zero_of_unused (X : LayerChargeDescription Φ) (word : List (Fin a))
    (R : PrimitiveRetest A A') (Y : LayerChartData A' E')
    (j : Fin M) (outside : j ∉ range R.oldNode) (α : Space j.val) :
    layerPrefixDomain X C word Y (j.val + 1) = layerPrefixDomain X C word Y j.val ∧
      layerPrefixValue X C word Y (j.val + 1) j.isLt (Fin.snoc α 0) =
        layerPrefixValue X C word Y j.val j.isLt.le α := by
  have unused := layerExponent_retest_unused R j outside
  have noLead : (layerLeadNode A').val ≠ j.val := by
    intro eq
    exact outside ⟨layerLeadNode A, (layerLeading_retest R).1.symm.trans (Fin.ext eq)⟩
  have charge : layerCharge A' (Fin.snoc α 0) = layerCharge A' α := by
    by_cases earlier : (layerLeadNode A').val < j.val
    · have earlier' : (layerLeadNode A').val < j.val + 1 := by omega
      let i : Fin j.val := ⟨(layerLeadNode A').val, earlier⟩
      have entry : (Fin.snoc (α := fun _ => ℝ) α 0) i.castSucc = α i := by
        simp only [Fin.snoc_castSucc]
      unfold layerCharge
      rw [dite_eq_left earlier', dite_eq_left earlier]
      exact congrArg (fun value : ℝ => ⌊value / layerLeadCoeff A'⌋₊) entry
    · have earlier' : ¬ (layerLeadNode A').val < j.val + 1 := by omega
      unfold layerCharge
      rw [dite_eq_right earlier', dite_eq_right earlier]
  have inverseRow : layerExponent A' 2 = F'.coefficient (layerLeadNode A') := by
    have slot : (2 : Fin (M + 3)).val = 2 := by simp
    have notZero : (2 : Fin (M + 3)).val ≠ 0 := by rw [slot]; norm_num
    have notOne : (2 : Fin (M + 3)).val ≠ 1 := by rw [slot]; norm_num
    unfold layerExponent
    rw [ite_eq_right notZero, ite_eq_right notOne, ite_eq_left slot]
  have noInverse : layerInverseIndex A' ≠ j.val := by
    intro eq
    have first : flagFirstIndex (layerExponent A' 2) = j.val := by
      rw [inverseRow]
      exact eq
    have index : (⟨flagFirstIndex (layerExponent A' 2),
        flagFirstIndex_lt_of_pos (layerExponent_positive A' 2)⟩ : Fin M) = j := Fin.ext first
    have positive := exponent_pos_at_flagFirstIndex (layerExponent_positive A' 2)
    rw [index, unused 2] at positive
    exact (lt_irrefl (0 : ℝ)) positive
  let P (κ d : ℕ) := layerPresentation X C word Y κ d
  have extraction (κ d : ℕ) := (P κ d).extract_snoc_zero_of_unused j unused α
  constructor
  · unfold layerPrefixDomain
    rw [(extraction 0 0).1]
  · funext x
    unfold layerPrefixValue
    rw [charge]
    apply tsum_congr
    intro d
    have cut : j.val + 1 ≤ layerInverseIndex A' ↔ j.val ≤ layerInverseIndex A' := by omega
    have weight : layerBandWeight X C word A' E' (j.val + 1) (layerCharge A' α) d x =
        layerBandWeight X C word A' E' j.val (layerCharge A' α) d x := by
      simp only [layerBandWeight, cut]
    rw [weight, congrFun (extraction (layerCharge A' α) d).2 x]

#print axioms layerPrefix_snoc_zero_of_unused

end Hilbert16.OneRateLayers
