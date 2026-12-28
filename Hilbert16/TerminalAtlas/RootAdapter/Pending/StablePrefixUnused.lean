import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.LaterArgumentBounds
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableExponentPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FlagPresentationUnusedExtraction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateLeading
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedOneRateUnusedExponents
/-! # The stable prefix at an unused coordinate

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
  {K : ScalarKernel a} {S : StableSpec} {C : StableCertificate K S}
  {norm : StableFormalNormalization S}
  {B : StableLibrarySize norm} {Φ : StableComplexPassage B}
  {A : PrimitiveFlagMap (.stable S C) D} {A' : PrimitiveFlagMap (.stable S C) D'}
  {E' : FlagChartExtension D'}

/-- The selected stable prefix is unchanged across an inserted zero child. -/
theorem stablePrefix_snoc_zero_of_unused (X : StableChargeDescription Φ) (word : List (Fin a))
    (R : PrimitiveRetest A A') (Y : StableChartData A' E')
    (j : Fin M) (outside : j ∉ range R.oldNode) (α : Space j.val) :
    stablePrefixDomain X C word Y (j.val + 1) = stablePrefixDomain X C word Y j.val ∧
      stablePrefixValue X C word Y (j.val + 1) j.isLt (Fin.snoc α 0) =
        stablePrefixValue X C word Y j.val j.isLt.le α := by
  have unused := stableExponent_retest_unused R j outside
  have noLead : (stableLeadNode A').val ≠ j.val := by
    intro eq
    exact outside ⟨stableLeadNode A, (stableLeading_retest R).1.symm.trans (Fin.ext eq)⟩
  have charge : stableCharge A' (Fin.snoc α 0) = stableCharge A' α := by
    by_cases earlier : (stableLeadNode A').val < j.val
    · have earlier' : (stableLeadNode A').val < j.val + 1 := by omega
      let i : Fin j.val := ⟨(stableLeadNode A').val, earlier⟩
      have entry : (Fin.snoc (α := fun _ => ℝ) α 0) i.castSucc = α i := by
        simp only [Fin.snoc_castSucc]
      unfold stableCharge
      rw [dite_eq_left earlier', dite_eq_left earlier]
      exact congrArg (fun value : ℝ => ⌊value / stableLeadCoeff A'⌋₊) entry
    · have earlier' : ¬ (stableLeadNode A').val < j.val + 1 := by omega
      unfold stableCharge
      rw [dite_eq_right earlier', dite_eq_right earlier]
  have inverseRow : stableExponent A' 2 = F'.coefficient (stableLeadNode A') := by
    have slot : (2 : Fin (M + 3)).val = 2 := by simp
    have notZero : (2 : Fin (M + 3)).val ≠ 0 := by rw [slot]; norm_num
    have notOne : (2 : Fin (M + 3)).val ≠ 1 := by rw [slot]; norm_num
    unfold stableExponent
    rw [ite_eq_right notZero, ite_eq_right notOne, ite_eq_left slot]
  have noInverse : stableInverseIndex A' ≠ j.val := by
    intro eq
    have first : flagFirstIndex (stableExponent A' 2) = j.val := by
      rw [inverseRow]
      exact eq
    have index : (⟨flagFirstIndex (stableExponent A' 2),
        flagFirstIndex_lt_of_pos (stableExponent_positive A' 2)⟩ : Fin M) = j := Fin.ext first
    have positive := exponent_pos_at_flagFirstIndex (stableExponent_positive A' 2)
    rw [index, unused 2] at positive
    exact (lt_irrefl (0 : ℝ)) positive
  let P (κ d : ℕ) := stablePresentation X C word Y κ d
  have extraction (κ d : ℕ) := (P κ d).extract_snoc_zero_of_unused j unused α
  constructor
  · unfold stablePrefixDomain
    rw [(extraction 0 0).1]
  · funext x
    unfold stablePrefixValue
    rw [charge]
    apply tsum_congr
    intro d
    have cut : j.val + 1 ≤ stableInverseIndex A' ↔ j.val ≤ stableInverseIndex A' := by omega
    have weight : stableBandWeight X C word A' E' (j.val + 1) (stableCharge A' α) d x =
        stableBandWeight X C word A' E' j.val (stableCharge A' α) d x := by
      simp only [stableBandWeight, cut]
    rw [weight, congrFun (extraction (stableCharge A' α) d).2 x]

#print axioms stablePrefix_snoc_zero_of_unused

end Hilbert16.OneRateLayers
