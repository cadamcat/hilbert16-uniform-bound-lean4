import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Division
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.VisibleNormalization
import Hilbert16.CleanRoom.Tools.VisibleOrderOne
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The negligible normalized scalar at order one -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- A non-negligible leading factor is visible on a cofinal selection.
Division by it consumes only one fixed floor power, so the normalized
scalar remains negligible on that same selection. This also covers
identically zero samples of the scalar.
Source: `05-elimination.tex:691–705,725–729`. -/
theorem coarse_normalization_selection (calculus : Packages.FormulaPacketClosure source)
    (X : Endpoint source) (i : Fin (X.d+1)) (δ : NumericalWidth)
    (nz : ¬ (X.slots i).core.tree.array.IsZero)
    (live : ¬ FloorNegligible δ (X.leadingSize i nz))
    (tiny : FloorNegligible δ (X.samples i)) :
    ∃ (s : ℕ → ℕ) (hs : StrictMono s),
      Visible (alongFloor δ s hs) (X.leadingSize i nz ∘ s) ∧
      FloorNegligible (alongFloor δ s hs) (normalizedSamples X i nz ∘ s) := by
  rcases floor_alternative δ (X.leadingSize i nz) with small | ⟨s,hs,vis⟩
  · exact (live small).elim
  obtain ⟨ok,pos,can,lim,coefficient,actual⟩ := X.leading_normalization calculus i nz
  have res := X.history.packet_result _ (Option.some_get ok).symm
  have fact : ∀ᶠ a in atTop, X.samples i a = X.leadingSize i nz a * normalizedSamples X i nz a := by
    filter_upwards [PacketFormula.result_tail X.slots X.anchors res] with a ha
    exact (actual _ ha).trans (congrArg (X.leadingSize i nz a * ·) (res.2.2.1 ha))
  have bound : ∀ᶠ a in atTop, |X.leadingSize i nz a| ≤ 1 :=
    monomial_eventually_le X.field X.anchors (X.first_nonnegative i nz)
  have same := floor_product (alongFloor δ s hs)
    (hs.tendsto_atTop.eventually fact) (hs.tendsto_atTop.eventually bound) vis
  exact ⟨s,hs,vis,same.2.mp (negligible_reindex tiny s hs)⟩

#print axioms coarse_normalization_selection

end Hilbert16.CleanRoom.InductionCases
