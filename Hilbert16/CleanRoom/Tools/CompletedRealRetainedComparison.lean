import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.SelectionPosition
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedPrimitiveRows
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionAncestorFields
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionScalarCounts
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
/-! # The real retained comparison along an actual matched history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source}

/-- The real scalar and scales of a matched primitive agree near
every admitted retained regime. The scalar is read directly from
the original real input map of the two primitive charts. -/
theorem Primitive.real_matchesAlongFree {p : Retention E D} {s : ℕ → ℕ} (initial : p.Primitive s) :
    p.MatchesAlongFree := by
  obtain ⟨r,hr,scales⟩ := initial.common_scales
  have input := initial.input_eq
  have count := (E.empty_frame initial.1).1
  have count' := (D.empty_frame initial.2.1).1
  intro W
  filter_upwards [p.project_admitted_free W,W.ordinary_converges.eventually (ball_mem_nhds _ hr)] with a ha ho free
  have projected : Continuous (p.project (𝕜 := ℝ)) := by rw [p.project_eq]; exact ContinuousLinearMap.continuous _
  have ord : Continuous D.field.ordinaryInput := (coordinateSelector (Fin.castAdd D.k)).continuous
  filter_upwards [D.field.core.realDomain_open.mem_nhds (W.admissible a),
    projected.tendsto (W.point a) |>.eventually (E.field.core.realDomain_open.mem_nhds (ha free)),
    ord.tendsto (W.point a) |>.eventually (isOpen_ball.mem_nhds ho)] with x hx hy close
  refine ⟨hx,hy,congrFun input x,scales x hx hy (mem_ball.mp close),?_⟩
  intro i
  have old : i = 0 := Fin.ext (by have hi := i.isLt; omega)
  have new : p.slot i = 0 := Fin.ext (by have hi := (p.slot i).isLt; omega)
  rw [new,old]
  exact (D.empty_real_value initial.2.1 x hx).trans (by
    rw [input]
    exact (E.empty_real_value initial.1 (p.project x) hy).symm)

theorem initial_real_matchesAlongFree {p : Retention E D} {g : Retention E.first D.first}
    {s : ℕ → ℕ} (prim : g.Primitive s) (insertion : p.sameInsertion g)
    {skip : ℕ} (bound : skip ≤ 1) (selected : skip = 1 → D.instructions[0]? = some .select) :
    ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree := by
  have count := initial_slot_count E D bound selected
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with rfl | rfl
  · rw [← E.first_eq_atStep,← D.first_eq_atStep] at count ⊢
    intro q keep
    have same : g.sameInsertion q :=
      ⟨keep.1.trans insertion.1.symm,keep.2.1.trans insertion.2.1.symm,keep.2.2.1,
        keep.2.2.2.trans insertion.2.2.2.symm⟩
    rw [← eq_of_sameInsertion insertion.2.2.1 same count]
    exact prim.real_matchesAlongFree
  · obtain ⟨t,strict,eq⟩ := D.each_selection 0 .select (selected rfl) rfl
    have point : D.first.selectAnchors t strict = D.atStep 1 := by
      rw [D.first_eq_atStep]
      exact eq
    rw [← E.first_eq_atStep,← point] at count ⊢
    intro q keep
    let g' := g.selectRefined strict
    have old : p.sameInsertion g' := insertion
    have same : g'.sameInsertion q :=
      ⟨keep.1.trans old.1.symm,keep.2.1.trans old.2.1.symm,keep.2.2.1,
        keep.2.2.2.trans old.2.2.2.symm⟩
    rw [← eq_of_sameInsertion old.2.2.1 same count]
    exact prim.real_matchesAlongFree

/-- The actual matched-history comparison is the propagation of
the primitive real comparison through each actual paired operation.
The old free inputs are required to lie in their admitted room
only along the regime being compared. -/
theorem chronological.real_matchesAlongFree {p : Retention E D}
    {s : ℕ → ℕ} (chron : p.chronological s) {g : Retention E.first D.first}
    {u : ℕ → ℕ} (prim : g.Primitive u) (insertion : p.sameInsertion g) :
    p.MatchesAlongFree := by
  obtain ⟨_,pass,skip,bound,selected,steps⟩ := chron
  have receipts : p.StageReceipts skip := by
    apply List.Forall₂.imp _ steps
    rintro old new ⟨q,t,stage,ins,step,_,_⟩
    exact ⟨q,t,stage,ins,step⟩
  have len : D.path.length = E.path.length + skip := by
    have eq := steps.length_eq
    rw [List.length_drop] at eq
    by_cases hs : skip ≤ D.path.length
    · omega
    · have : skip = 1 := by omega
      have first := selected this
      have lt := (List.getElem?_eq_some_iff.mp first).choose
      simp [Endpoint.instructions] at lt
      omega
  have all := receipts.compare_at adjacentComparison (receipts.count_at bound selected)
    (initial_real_matchesAlongFree prim insertion bound selected)
    E.path.length le_rfl
  rw [← len,E.atStep_length,D.atStep_length] at all
  exact all p ⟨HEq.rfl,HEq.rfl,pass,rfl⟩

#print axioms Primitive.real_matchesAlongFree
#print axioms chronological.real_matchesAlongFree

end Hilbert16.CleanRoom.Retention
