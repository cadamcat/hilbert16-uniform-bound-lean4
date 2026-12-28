import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoreSegment
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.AdmittedWidthStore
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.LaterWidthComparison
import Hilbert16.CleanRoom.Tools.QuietPreludeWidth
import Hilbert16.CleanRoom.Tools.ReplayedThicknessRoom
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.ZeroSectionAdmitted
/-! # A realization which first stores the unit of its width

A realization may store the unit of its regular width with a moderate unit. The
stored chart is admitted on the clock read after the store, it is a weak closed
start in pairing form with quiet cuts in front when the store keeps such a
start, and the width whose unit is the new name is the old width there,
regular, with the comparison of the old width along that clock. Source: `05-elimination.tex:598–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
/-- Storing the unit of the width of a realization: the stored realization is
admitted and closed on the clock after the store, and the stored name is the
unit of a regular width equal to the old one, with its comparison. -/
theorem Retention.Admitted.store_unit {flag : Retention.StoreFlag} {J J₁ : Endpoint source} {p : Retention J J₁} {sub : ℕ → ℕ}
    (adm : p.Admitted sub)
    (w : StageWidth J₁) (regular : w.Regular J₁) (paid : w.moderateUnit J₁)
    (admW : Stage.wellFormed J₁.slots J₁.anchors w.unit) (ok : (J₁.history.packet w.unit).isSome)
    (pos : ((J₁.history.packet w.unit).get ok).Positive) (can : Stage.canStore J₁.slots J₁.anchors w.unit ok)
    (closes : (p.storeRight w.unit admW ok pos can).ClosedThroughFront (sub ∘ storeClock w.unit ok can) false)
    {σ : ℕ → ℝ} (comp : ComparableLogs (w.current J₁ ∘ J₁.anchors.point) σ) :
    let w' : StageWidth (rightStored w.unit admW ok pos can) := ⟨w.exponent, w.strict, .base (Fin.last (J₁.d+1))⟩
    (p.storeRight w.unit admW ok pos can).Admitted (sub ∘ storeClock w.unit ok can) ∧
      (p.storeRight w.unit admW ok pos can).ClosedThroughFront (sub ∘ storeClock w.unit ok can) false ∧
      (J₁.history.storeSegment w.unit admW ok pos can).Plain ∧ (J₁.history.storeSegment w.unit admW ok pos can).Hits ∧
      (J₁.history.storeSegment w.unit admW ok pos can).changes = [.store w.unit] ∧
      (J₁.history.storeSegment w.unit admW ok pos can).atStart = id ∧
      w'.Regular (rightStored w.unit admW ok pos can) ∧
      EqOn (w'.current (rightStored w.unit admW ok pos can)) (w.current J₁)
        (rightStored w.unit admW ok pos can).field.core.realDomain ∧
      ComparableLogs (w'.current (rightStored w.unit admW ok pos can) ∘
        (rightStored w.unit admW ok pos can).anchors.point) (σ ∘ storeClock w.unit ok can) := by
  intro w'
  obtain ⟨plain, hits, changes, atStart, _, _, regW, eqW⟩ :=
    J₁.quiet_store_width_unit_of_paid w regular admW ok pos can
  have point (a : ℕ) : (rightStored w.unit admW ok pos can).anchors.point a =
      J₁.anchors.point (storeClock w.unit ok can a) := rfl
  refine ⟨adm.storeRight w regular paid (Or.inl rfl) admW ok pos can,
    closes, plain, hits, changes, atStart, regW, eqW, ?_⟩
  refine (comp.comp_tendsto (storeClock_strict w.unit ok can).tendsto_atTop).congr_left
    (Eventually.of_forall fun a => ?_)
  change w'.current _ ((rightStored w.unit admW ok pos can).anchors.point a) =
    w.current J₁ (J₁.anchors.point (storeClock w.unit ok can a))
  exact (eqW ((rightStored w.unit admW ok pos can).anchors.admissible a)).trans
    (congrArg (w.current J₁) (point a))

#print axioms Retention.Admitted.store_unit

end Hilbert16.CleanRoom
