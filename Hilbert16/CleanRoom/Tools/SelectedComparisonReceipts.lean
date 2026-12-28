import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CommonArguments
import Hilbert16.CleanRoom.CommonCorrection
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.RestrictionTailRoom
import Hilbert16.CleanRoom.TrialBlock
import Hilbert16.CleanRoom.TubeComparison
/-! # Comparisons at earlier positions of a selected product

Restricting the final real product and taking a cofinal subsequence
does not change any earlier intermediate chart. Its actual hit,
fixed independent inputs, and reference scale are reindexed by the
same subsequence. Thus the differentiated comparisons on all those
positions and independent trial tubes remain valid at their
prescribed powers. Source: `05-elimination.tex:319–332,425–435,528–573,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E U W U' W' : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} (V : Segment X I E)
  {ρ : ℕ → ℝ} {power order accuracy trial : ℕ}
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)

namespace Segment

theorem hitScale_selected_product :
    (V.extend (E.readingSegment hs cut points)).hitScale ρ = V.hitScale ρ ∘ s := by
  let S := E.readingSegment hs cut points
  rw [hitScale,Endpoint.indexAt_trans V.earlier S.earlier,(E.readingSegment_maps hs cut points).2]
  rfl

theorem hitAt_selected_product (before : W.Earlier E) :
    (V.extend (E.readingSegment hs cut points)).hitAt W
      (before.trans (E.readingSegment hs cut points).earlier) = V.hitAt W before ∘ s := by
  funext a
  change W.inputAt _ (before.trans (E.readingSegment hs cut points).earlier) _ = _
  rw [Endpoint.inputAt_trans before (E.readingSegment hs cut points).earlier,
    show E.inputAt _ (E.readingSegment hs cut points).earlier = id from (E.readingSegment_maps hs cut points).1]
  rfl

end Segment

namespace LiftRequest

variable {V}

/-- A comparison on an earlier chart is unchanged at the selected
images of the final hit. -/
theorem compareAt.selected_product (h : R.compareAt V U W ρ power order accuracy) :
    R.compareAt (V.extend (E.readingSegment hs cut points)) U W ρ power order accuracy := by
  obtain ⟨old,new,suffix,p,proj,retains,positions,c,K,hc,hK,ev⟩ := h
  refine ⟨old,new,suffix.trans (E.readingSegment hs cut points).earlier,p,proj,retains,positions,c,K,hc,hK,?_⟩
  rw [V.hitAt_selected_product hs cut points suffix,V.hitScale_selected_product hs cut points]
  exact hs.tendsto_atTop.eventually ev

/-- The selected independent trial inputs continue to read the
same earlier regular equations and their derivatives. -/
theorem compareTrial.selected_product {l l' q d d' : ℕ} {idx : Fin q → Fin (d+1)}
    {idx' : Fin q → Fin (d'+1)} (h : R.compareTrial V U W ρ power order accuracy l l' idx idx') :
    R.compareTrial (V.extend (E.readingSegment hs cut points)) U W ρ power order accuracy l l' idx idx' := by
  obtain ⟨new,suffix,p,du,dw,hu,hw,retains,positions,c,K,hc,hK,ev⟩ := h
  refine ⟨new,suffix.trans (E.readingSegment hs cut points).earlier,p,du,dw,hu,hw,retains,positions,c,K,hc,hK,?_⟩
  rw [V.hitAt_selected_product hs cut points suffix,V.hitScale_selected_product hs cut points]
  exact hs.tendsto_atTop.eventually ev

/-- The graph and trial tube of each earlier solve retain their
fixed powers and differentiated estimates after the final cut. -/
theorem graphTube.selected_product {l l' q d d' : ℕ} {idx : Fin q → Fin (d+1)}
    {idx' : Fin q → Fin (d'+1)} (h : R.graphTube V U U' W W' ρ power trial order accuracy l l' idx idx') :
    R.graphTube (V.extend (E.readingSegment hs cut points)) U U' W W' ρ power trial order accuracy l l' idx idx' := by
  obtain ⟨old,lifted,start,suffix,p,after,du,dw,hu,hw,retains,keep,positions,c,t,K,hc,ht,hK,ev⟩ := h
  refine ⟨old,lifted,start,suffix.trans (E.readingSegment hs cut points).earlier,p,after,du,dw,hu,hw,retains,keep,positions,c,t,K,hc,ht,hK,?_⟩
  rw [V.hitAt_selected_product hs cut points suffix,V.hitScale_selected_product hs cut points]
  exact hs.tendsto_atTop.eventually ev

/-- Relative corrections for monomial factors in earlier operands
are read on the same ordinary boxes and on the selected power balls. -/
theorem relative.selected_product {p : CommonInputs U W R.mode.fresh} {old : Space (U.n+U.k) → ℝ}
    {γ : Space W.m} {unit : W.Expression} (h : R.relative V p ρ power order accuracy old γ unit) :
    R.relative (V.extend (E.readingSegment hs cut points)) p ρ power order accuracy old γ unit := by
  obtain ⟨start,suffix,r,ε,K,hr,hε,hK,ordinary,c,hc,ev⟩ := h
  refine ⟨start,suffix.trans (E.readingSegment hs cut points).earlier,r,ε,K,hr,hε,hK,ordinary,c,hc,?_⟩
  rw [V.hitAt_selected_product hs cut points suffix,V.hitScale_selected_product hs cut points]
  exact hs.tendsto_atTop.eventually ev

end LiftRequest
end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.LiftRequest.compareAt.selected_product
#print axioms Hilbert16.CleanRoom.LiftRequest.compareTrial.selected_product
#print axioms Hilbert16.CleanRoom.LiftRequest.graphTube.selected_product
#print axioms Hilbert16.CleanRoom.LiftRequest.relative.selected_product
