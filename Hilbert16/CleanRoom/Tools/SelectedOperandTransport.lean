import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Collected
import Hilbert16.CleanRoom.CommonOperands
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DifferentiatedFormulas
import Hilbert16.CleanRoom.DivisorProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedPositions
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.SelectedComparisonReceipts
import Hilbert16.Retest.PrefixSupport
/-! # Operand and analytic-call comparisons on the selected product

Select the same actual earlier formula and every occurrence of its
operands. The cofinal final restriction changes only the anchor
clock of the power-ball comparison. Each relative monomial correction
and analytic argument comparison retains its old precision and powers.
Source: `05-elimination.tex:264–332,439–493,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy power : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {V : Segment X I E}
  {ρ : ℕ → ℝ} {slot : ℕ → ℕ}
  {s : ℕ → ℕ} (hs : StrictMono s) {O : Set (Space E.n)} {F₀ : Set (Space E.k)}
  (cut : Stage.cuttable E.slots O F₀) (points : ∀ a, E.anchors.point (s a) ∈ productSet O F₀)

theorem compareArguments.selected_product {a b : AnalyticSite source} {σ : Fin a.call.arity ↪o Fin b.call.arity}
    (h : R.compareArguments V ρ power order accuracy a b σ) :
    R.compareArguments (V.extend (E.readingSegment hs cut points)) ρ power order accuracy a b σ := by
  obtain ⟨p,start,suffix,retains,roomA,roomB,eval,maps,ordinary,c,K,hc,hK,ev⟩ := h
  refine ⟨p,start,suffix.trans (E.readingSegment hs cut points).earlier,retains,roomA,roomB,eval,maps,ordinary,c,K,hc,hK,?_⟩
  rw [V.hitAt_selected_product hs cut points suffix,V.hitScale_selected_product hs cut points]
  exact hs.tendsto_atTop.eventually ev

theorem compareSite.selected_product {a b : AnalyticSite source} {depth : ℕ}
    (h : R.compareSite V ρ power order accuracy depth a b) :
    R.compareSite (V.extend (E.readingSegment hs cut points)) ρ power order accuracy depth a b := by
  obtain ⟨word,le,σ,cmp⟩ := h
  exact ⟨word,le,σ,cmp.selected_product hs cut points⟩

theorem fromJet.selected_product {f : U.Expression} {i : ℕ}
    (h : fromJet J U V f i) : fromJet J U (V.extend (E.readingSegment hs cut points)) f i := by
  obtain ⟨form,j,depth,g,positive,zero,entry,jet,extras⟩ := h
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  obtain ⟨_,count,_,_,get⟩ := Segment.selected_position lt (E.readingSegment hs cut points)
  exact ⟨form,j,depth,g,positive,count.trans zero,get.trans entry,jet,extras⟩

theorem corrects.selected_product {p : CommonInputs U W R.mode.fresh} {γ : Space U.m}
    {ν : Space W.m} {v : W.Expression} (h : R.corrects V ρ power order accuracy p γ ν v) :
    R.corrects (V.extend (E.readingSegment hs cut points)) ρ power order accuracy p γ ν v :=
  ⟨h.1,h.2.1,h.2.2.selected_product hs cut points⟩

/-- The selected product retains every matched operand of the
actual arithmetic and analytic computation. -/
def Operand.selected_product {p : CommonInputs U W R.mode.fresh} {f : U.Expression} {g : W.Expression}
    (cmp : R.Operand V slot ρ power order accuracy p f g) :
    R.Operand (V.extend (E.readingSegment hs cut points)) slot ρ power order accuracy p f g := by
  induction cmp with
  | base same => exact .base same
  | ordinary i => exact .ordinary i
  | const c => exact .const c
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | mul split _ _ h₁ h₂ => exact .mul split h₁ h₂
  | deriv i _ h => exact .deriv i h
  | freeDeriv i _ h => exact .freeDeriv i h
  | derivSum i _ h => exact .derivSum i h
  | derivProduct i _ h => exact .derivProduct i h
  | derivComposition i _ h => exact .derivComposition i h
  | freeDerivSum i _ h => exact .freeDerivSum i h
  | freeDerivProduct i _ h => exact .freeDerivProduct i h
  | freeDerivComposition i _ h => exact .freeDerivComposition i h
  | analytic σ calls _ args => exact .analytic σ (calls.selected_product hs cut points) args
  | jet fromJet => exact .jet (fromJet.selected_product hs cut points)
  | unchanged ok => exact .unchanged (ok.selected_product hs cut points)
  | corrected ok => exact .corrected (ok.selected_product hs cut points)
  | correctedWidth split ok _ h => exact .correctedWidth split (ok.selected_product hs cut points) h
  | correctedAgain split inside ok _ _ h₁ h₂ =>
      exact .correctedAgain split inside (ok.selected_product hs cut points) h₁ h₂
  | storedProduct many _ h => exact .storedProduct many h
  | collect many _ h => exact .collect many h

#print axioms Operand.selected_product

end Hilbert16.CleanRoom.LiftRequest
