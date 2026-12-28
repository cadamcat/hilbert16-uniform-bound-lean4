import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.EmptyRecords
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedThicknessCommitment
import Hilbert16.CleanRoom.Tools.AnchorsKeptAlong
import Hilbert16.CleanRoom.Tools.ExogenousReferenceAlignment
import Hilbert16.CleanRoom.Tools.FixedRegularReplay
/-! # The record accuracy at aligned initial reference inputs

The stored reference records are those of the completed active hit.
If the active start has been centered at its completed references,
the exact root indices identify those records with their retained
readings on the matched initial realization. Source:
`05-elimination.tex:636–673,838–845,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e count : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J E : Endpoint source} {i : Fin (X.d+1)}
  {B : Segment X I V} {refs : Fin count ↪ Fin (I.n+I.k)} {plan : List (PendingStep I.m I.k)}
  {p : Retention I J} {s : ℕ → ℕ} {w : StageWidth J}
  {D : PrefixData J} {C : Segment X J E} {L : Layout C e count} {M order accuracy st : ℕ}

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The measured records agree with their aligned reference on the
actual initial chart to the requested power. -/
theorem MeasuredMember.record_error_at_initial (h : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    (aligned : I.AnchorsKept V B.earlier) (start : p.Starts s) :
    L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy := by
  obtain ⟨ok,keeps,_,records,_,_,_,_,v,clock,error⟩ := h
  have cofinal : Tendsto v atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro N
    filter_upwards [clock,E.history.strict.tendsto_atTop.eventually_ge_atTop (V.index N)] with a ha hb
    have bound : V.index N ≤ V.index (v a) := hb.trans_eq ha.symm
    exact (V.history.strict.le_iff_le).mp bound
  have clockEq : ∀ᶠ a in atTop,
      I.indexAt V B.earlier (v a) = s (J.indexAt E C.earlier a) := by
    filter_upwards [clock,cofinal.eventually B.reference_clock,C.reference_clock] with a hv hb hc
    apply B.clock_strict.injective
    apply X.history.strict.injective
    change X.index (B.clock (I.indexAt V B.earlier (v a))) = X.index (B.clock (s (J.indexAt E C.earlier a)))
    change X.index (B.clock (I.indexAt V B.earlier (v a))) = V.index (v a) at hb
    change X.index (C.clock (J.indexAt E C.earlier a)) = E.index a at hc
    rw [keeps.1,Function.comp_apply] at hc
    exact hb.trans (hv.trans hc.symm)
  have equal : ∀ᶠ a in atTop,
      (fun j => I.inputAt V B.earlier (V.anchors.point (v a)) (refs j)) =
        (fun j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) := by
    filter_upwards [clockEq,cofinal.eventually aligned,(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually start.project_anchors]
      with a clock hA hp
    funext j
    rw [hA,clock,records]
    have read := congrFun hp (refs j)
    rw [p.project_eq] at read
    exact read.symm
  obtain ⟨K,hK,bound⟩ := error
  refine ⟨K,hK,?_⟩
  filter_upwards [bound,equal] with a ha hb
  rwa [hb] at ha

/-- The measured records agree with their reference on the actual initial
chart to the requested power, when the block keeps its anchors along the
clock of the realization. -/
theorem MeasuredMember.record_error_at_initial_along (h : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    (aligned : ∀ v : ℕ → ℕ, s = I.indexAt V B.earlier ∘ v → I.AnchorsKeptAlong V B.earlier v)
    (start : p.Starts s) (initial : ∃ v : ℕ → ℕ, StrictMono v ∧ s = I.indexAt V B.earlier ∘ v) :
    L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy := by
  obtain ⟨v₀,_,hs⟩ := initial
  obtain ⟨ok,keeps,_,records,_,_,_,_,v,clock,error⟩ := h
  have cofinal : Tendsto v atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro N
    filter_upwards [clock,E.history.strict.tendsto_atTop.eventually_ge_atTop (V.index N)] with a ha hb
    have bound : V.index N ≤ V.index (v a) := hb.trans_eq ha.symm
    exact (V.history.strict.le_iff_le).mp bound
  have clockEq : ∀ᶠ a in atTop,
      I.indexAt V B.earlier (v a) = s (J.indexAt E C.earlier a) := by
    filter_upwards [clock,cofinal.eventually B.reference_clock,C.reference_clock] with a hv hb hc
    apply B.clock_strict.injective
    apply X.history.strict.injective
    change X.index (B.clock (I.indexAt V B.earlier (v a))) = X.index (B.clock (s (J.indexAt E C.earlier a)))
    change X.index (B.clock (I.indexAt V B.earlier (v a))) = V.index (v a) at hb
    change X.index (C.clock (J.indexAt E C.earlier a)) = E.index a at hc
    rw [keeps.1,Function.comp_apply] at hc
    exact hb.trans (hv.trans hc.symm)
  have along := (Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually (aligned v₀ hs)
  have equal : ∀ᶠ a in atTop,
      (fun j => I.inputAt V B.earlier (V.anchors.point (v a)) (refs j)) =
        (fun j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) := by
    filter_upwards [clockEq,along,(Endpoint.indexAt_strictMono C.earlier).tendsto_atTop.eventually start.project_anchors]
      with a clock hA hp
    have same : v a = v₀ (J.indexAt E C.earlier a) := by
      apply (Endpoint.indexAt_strictMono B.earlier).injective
      rw [clock, hs]
      rfl
    funext j
    rw [same,hA,← same,clock,records]
    have read := congrFun hp (refs j)
    rw [p.project_eq] at read
    exact read.symm
  obtain ⟨K,hK,bound⟩ := error
  refine ⟨K,hK,?_⟩
  filter_upwards [bound,equal] with a ha hb
  rwa [hb] at ha

/-- Together with the prescribed values of the exogenous inputs,
the measured record accuracy controls the entire independent
reference input of a lower member. -/
theorem MeasuredMember.full_reference_error_of_start (h : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    (startError : L.RecordError (C.hitScale (w.current J ∘ J.anchors.point))
      (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) accuracy)
    (exogenous : L.ExogenousAnchorsKept)
    (positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (C.atStart (E.anchors.point a)) (J.anchors.point (J.indexAt E C.earlier a)) ≤
        K * (C.hitScale (w.current J ∘ J.anchors.point) a)^accuracy :=
  L.input_error_of_exogenous_kept h.1.1 exogenous startError positive

/-- The full reference error of a member of an aligned block. -/
theorem MeasuredMember.full_reference_error (h : MeasuredMember i B plan refs p s w M order accuracy D C L st)
    (aligned : I.AnchorsKept V B.earlier) (start : p.Starts s) (exogenous : L.ExogenousAnchorsKept)
    (positive : ∀ᶠ a in atTop, 0 ≤ C.hitScale (w.current J ∘ J.anchors.point) a) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist (C.atStart (E.anchors.point a)) (J.anchors.point (J.indexAt E C.earlier a)) ≤
        K * (C.hitScale (w.current J ∘ J.anchors.point) a)^accuracy :=
  h.full_reference_error_of_start (h.record_error_at_initial aligned start) exogenous positive

#print axioms MeasuredMember.record_error_at_initial
#print axioms MeasuredMember.record_error_at_initial_along
#print axioms MeasuredMember.full_reference_error_of_start
#print axioms MeasuredMember.full_reference_error

end Hilbert16.CleanRoom
