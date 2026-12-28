import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.MatchedCutWidth
import Hilbert16.CleanRoom.Tools.PreparedThicknessReadings
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.RetestedOrdinaryFormulas
import Hilbert16.CleanRoom.Tools.RetestedRegularBack
import Hilbert16.CleanRoom.Tools.RetestedWidthTransport
/-! # The entire regular width and the last ordinary input on a matched cut

The active prefix retains the added coordinates, the old ordinary
coordinate stores and the original normalization. Its genuine
inverse reads the arbitrary realized regular width. The last
ordinary input retains the negligible values on the matched clock.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–659,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X W J K : Endpoint source}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected common room of a completed regular block has the
full old inverse coordinate map and the prescribed transported
width with its actual charge bounds. -/
theorem matched_regular_width (B : Segment X X W) (plain : B.Plain) (stored : B.earlier.StoresOrdinary)
    (C : Segment X J K) (g : Retention W K) (pass : g.Passive) (ins : g.sameInsertion C.retention)
    (dim : W.n = X.n) (keepOrd : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (u : ℕ → ℕ) (hu : StrictMono u) (O : Set (Space K.n)) (V : Set (Space K.k))
    (cut : Stage.cuttable K.slots O V) (points : ∀ a, K.anchors.point (u a) ∈ productSet O V)
    (S : Segment W K (K.selectedCut hu cut points).endpoint)
    (ret : S.retention = g) (hits : S.Hits) (atStart : S.atStart = id)
    (steps : S.changes = [.select,.narrow O V])
    (map : ∀ x ∈ (K.selectedCut hu cut points).endpoint.field.core.realDomain,
      (C.extend S.suffix).input x = B.input (S.input x))
    (kept : J.AnchorsKept (K.selectedCut hu cut points).endpoint (C.extend S.suffix).earlier)
    (v : ℕ → ℕ) (hv : StrictMono v) (clock : C.clock = B.index ∘ v)
    (old : Space (X.n+X.k) → Space W.n)
    (oldRead : ∀ x ∈ W.field.core.realDomain, old (B.input x) = W.field.ordinaryInput x)
    (bound : ∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop,
      DifferentiableAt ℝ old (X.anchors.point (B.index a)) ∧ ‖fderiv ℝ old (X.anchors.point (B.index a))‖ ≤ A)
    (calculus : Packages.FormulaPacketClosure source)
    (w : StageWidth J) (regular : w.Regular J) (paid : w.moderateUnit J) :
    let U := (K.selectedCut hu cut points).endpoint
    let Q := C.extend S.suffix
    ∃ (back : Space (J.n+J.k) → Space (U.n+U.k)) (v' : StageWidth U),
      (∀ x ∈ U.field.core.realDomain, back (Q.atStart x) = x) ∧
      (∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop, DifferentiableAt ℝ back (J.anchors.point a) ∧
        ‖fderiv ℝ back (J.anchors.point a)‖ ≤ A) ∧
      HEq v'.exponent w.exponent ∧ v'.Regular U ∧ v'.moderateUnit U ∧
      ∀ R : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop,
        v'.current U (R.point a) = w.current J (Q.atStart (R.point a)) := by
  let U := (K.selectedCut hu cut points).endpoint
  let Q := C.extend S.suffix
  let g' := g.readingCut hu cut points
  have gp : g'.Passive := pass.readingCut
  have boundJ : X.n ≤ J.n := by simpa using Fintype.card_le_of_injective C.retention.ordinary C.retention.ordinary.injective
  have boundK : W.n ≤ K.n := by simpa using Fintype.card_le_of_injective g.ordinary g.ordinary.injective
  have dimU : J.n = U.n := by
    change J.n = K.n
    have := ins.2.2.2
    omega
  have sInput : S.input = g'.project (𝕜 := ℝ) := by
    change S.retention.project ∘ S.atStart = _
    rw [atStart,Function.comp_id,ret]
    rfl
  have admit : MapsTo g'.project U.field.core.realDomain W.field.core.realDomain := by
    rw [← sInput]
    exact hits.inside
  have empty : S.suffix.shape = [] := by
    change S.changes.filterMap Change.shape = []
    rw [steps]
    rfl
  have shape : Q.shape = C.shape := Segment.extend_shape_empty (S := S.suffix) C empty
  have keepQ : ∀ a < J.n-X.n, ∀ sh ∈ Q.shape, sh.keeps (.ordinary a) (.ordinary a) := by
    rw [shape]
    exact keepOrd
  have mapped : ∀ x ∈ U.field.core.realDomain, Q.input x = B.input (g'.project x) := by
    rw [← sInput]
    exact map
  obtain ⟨A,hA,hbound⟩ := bound
  have projected : ∃ A : ℝ, 0 < A ∧ ∀ᶠ a in atTop,
      DifferentiableAt ℝ old (Q.retention.project (J.anchors.point a)) ∧
      ‖fderiv ℝ old (Q.retention.project (J.anchors.point a))‖ ≤ A := by
    refine ⟨A,hA,?_⟩
    filter_upwards [hv.tendsto_atTop.eventually hbound,C.initial.project_anchors] with a ha hp
    change C.retention.project (J.anchors.point a) = _ at hp
    change DifferentiableAt ℝ old (C.retention.project (J.anchors.point a)) ∧
      ‖fderiv ℝ old (C.retention.project (J.anchors.point a))‖ ≤ A
    rw [hp,clock,Function.comp_apply]
    exact ha
  obtain ⟨back,backRead,C₀,hC₀,backBound⟩ := B.retested_regular_back Q g' dimU dim gp keepQ admit mapped old oldRead projected
  obtain ⟨ord,form,read⟩ := B.retested_ordinary_formulas plain stored Q S hits ins.2.2.1 dimU keepQ map
  obtain ⟨v',eq,reg,moderate,values⟩ := Q.transport_width_with_readings calculus w regular paid ord form read
    (by rw [dimU,Q.sameFree]) back backRead kept C₀ backBound
  exact ⟨back,v',backRead,⟨C₀,hC₀,backBound⟩,eq,reg,moderate,values⟩

#print axioms matched_regular_width

end Hilbert16.CleanRoom.Segment
