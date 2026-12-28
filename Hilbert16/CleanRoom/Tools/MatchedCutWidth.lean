import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.PlanValues
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CompletedReplayHits
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.WidthScale
/-! # The retained log width after the exact product cut

The product recut and cofinal selection change neither the retained
positions nor the affine reference multiplier. Its scale monomial
is read on the same independent coordinates and actual scales.
Source: `05-elimination.tex:43–58,233–245,383–400,636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {W K : Endpoint source}
  {t : ℕ → ℕ} {ht : StrictMono t} {O : Set (Space K.n)} {V : Set (Space K.k)}
  {cut : Stage.cuttable K.slots O V} {keep : ∀ a, K.anchors.point (t a) ∈ productSet O V}

namespace Retention

/-- The selected product cut retains the insertion data. -/
def readingCut (p : Retention W K) (ht : StrictMono t) (cut : Stage.cuttable K.slots O V)
    (keep : ∀ a, K.anchors.point (t a) ∈ productSet O V) : Retention W (K.selectedCut ht cut keep).endpoint where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := p.original
  oldFree := p.oldFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

theorem Passive.readingCut {p : Retention W K} (h : p.Passive) : (p.readingCut ht cut keep).Passive := h

end Retention

set_option backward.isDefEq.respectTransparency false in
/-- The affine log floor on the selected subchart gives the same
value as on the preceding chart, throughout its real domain. -/
theorem Width.current_readingCut (w : StageWidth K) (log : w.logRemainder K) :
    let E := (K.selectedCut ht cut keep).endpoint
    let w' : StageWidth E := w
    w'.Regular E ∧ w'.logRemainder E ∧
      ∀ x ∈ E.field.core.realDomain, w'.current E x = w.current K x := by
  let E := (K.selectedCut ht cut keep).endpoint
  let w' : StageWidth E := w
  have log' : w'.logRemainder E := log
  refine ⟨Width.regular_of_log E w' log',log',?_⟩
  intro x hx
  have hits := K.readingSegment_hits ht cut keep
  have scale : E.field.scale x = K.field.scale x := by
    funext j
    have read := hits.current x hx j
    rw [K.readingSegment_input ht cut keep] at read
    exact read
  have unit : E.history.value w'.unit x = K.history.value w.unit x := by
    rcases log with eq | ⟨c,v,eq⟩
    · change E.history.value w.unit x = K.history.value w.unit x
      rw [eq]
      rfl
    · change E.history.value w.unit x = K.history.value w.unit x
      rw [eq]
      change (PacketFormula.logUnit c v).eval (fun i => (E.slots i).value) (E.slots 0).scale x =
        (PacketFormula.logUnit c v).eval (fun i => (K.slots i).value) (K.slots 0).scale x
      rw [FloorPlan.logUnit_value,FloorPlan.logUnit_value]
      rfl
  change w'.current E x = w.current K x
  calc
    _ = E.history.value w'.unit x * E.field.monomial (exponentOfCoordinates E.m w'.exponent) x := Width.current_product E w' x
    _ = K.history.value w.unit x * K.field.monomial (exponentOfCoordinates K.m w.exponent) x := by
      rw [unit]
      apply congrArg (K.history.value w.unit x * ·)
      unfold RealPacketField.monomial
      simp only [exponentCoordinates_ofCoordinates]
      change Real.exp (-(∑ j, w.exponent j * E.field.scale x j)) =
        Real.exp (-(∑ j, w.exponent j * K.field.scale x j))
      rw [scale]
    _ = _ := (Width.current_product K w x).symm

#print axioms Retention.Passive.readingCut
#print axioms Width.current_readingCut

end Hilbert16.CleanRoom
