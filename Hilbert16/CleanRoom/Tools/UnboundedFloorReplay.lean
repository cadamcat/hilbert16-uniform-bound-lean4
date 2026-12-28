import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestAncestorClock
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CoarseIdentity
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorPowers
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Threshold
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.UnboundedVisible
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Inserting the transverse floor on the completed center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X Z I E : Endpoint source}

/-- The transverse derivative is read on a normalized ancestor of the
actual physical samples, using the original physical clock, even after
the completed center has made further flag selections. -/
theorem projected.physical_clock {i : Fin (X.d+1)} {p : ℕ}
    {j : Fin (Z.d+1)} {l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
    (h : projected X i p Z j l s w) (t : ℕ → ℕ) (ht : StrictMono t) :
    Reached source fun Y => ∃ (z : Fin Y.n) (v : ℕ → ℕ),
      axis X i p Y z ∧ StrictMono v ∧
      ∀ a, Y.index (v a) = X.index (s (t a)) ∧ w (t a) = derivativeValues Y z p (v a) := by
  obtain ⟨_,_,clock,_,_,_,TagY,mY,kY,nY,dY,FY,bY,YY,BY,HY,
    TagW,mW,kW,nW,dW,FW,bW,YW,BW,HW,TagJ,mJ,kJ,nJ,dJ,FJ,bJ,YJ,BJ,HJ,
    z,j₀,a,b,u,start,step,pick,axis,center,dim,dimY,slot,slot',steps,sectionSteps,tail,read⟩ := h
  let Y := HY.endpoint
  let W := HW.endpoint
  let J := HJ.endpoint
  let v := Y.indexAt W start ∘ W.indexAt J step ∘ J.indexAt Z pick ∘ t
  apply Y.reached
  refine ⟨z,v,axis,(Endpoint.indexAt_strictMono start).comp
    ((Endpoint.indexAt_strictMono step).comp ((Endpoint.indexAt_strictMono pick).comp ht)),?_⟩
  intro q
  refine ⟨?_,read (t q)⟩
  change Y.index (Y.indexAt W start (W.indexAt J step (J.indexAt Z pick (t q)))) = _
  have e₁ := congrFun (Endpoint.ancestor_clock start).2 (W.indexAt J step (J.indexAt Z pick (t q)))
  have e₂ := congrFun (Endpoint.ancestor_clock step).2 (J.indexAt Z pick (t q))
  have e₃ := congrFun (Endpoint.ancestor_clock pick).2 (t q)
  exact e₁.trans (e₂.trans (e₃.trans (clock (t q))))

/-- Inserting the pending transverse floor on the completed center
produces a permitted extension and transfers the lower power bound to
its realized numerical width. -/
theorem transverse_floor_permitted (insert : InsertFloor source) (retest : Retests source)
    (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
    (w : ℕ → ℝ) (θ : NumericalWidth) (floor : ∀ a, θ.value a = |w a|)
    (σ : ℕ → ℝ)
    (lower : ∃ K : ℕ, 0 < K ∧ ∀ᶠ a in atTop, |w (C.index a)| ^ K ≤ σ a) :
    ∃ R : FloorPlan E, R.Realizes (Segment.identity E) (alongFloor θ C.index ok.1.strict) ∧
      R.Permitted (Segment.identity E) [] ∧
      (∃ L N : ℕ, 0 < L ∧ 0 < N ∧ ∀ᶠ a in atTop,
        |w (C.index (R.extension.subsequence a))| ^ L ≤ R.value a ∧
        R.value a ^ N ≤ |w (C.index (R.extension.subsequence a))|) ∧
      ∃ M : ℕ, 0 < M ∧ ∀ᶠ a in atTop,
        R.value a ^ M ≤ σ (R.extension.subsequence a) := by
  obtain ⟨R,realizes,permitted⟩ := insert retest E (alongFloor θ C.index ok.1.strict)
  obtain ⟨L',N,hL,hN,powers⟩ := realizes.powers
  have cmp : ∀ᶠ a in atTop,
      |w (C.index (R.extension.subsequence a))| ^ L' ≤ R.value a ∧
      R.value a ^ N ≤ |w (C.index (R.extension.subsequence a))| := by
    filter_upwards [powers] with a ha
    change θ.value (C.index (R.extension.subsequence a)) ^ L' ≤ R.value a ∧
      R.value a ^ N ≤ θ.value (C.index (R.extension.subsequence a)) at ha
    rwa [floor] at ha
  obtain ⟨K,hK,hlower⟩ := lower
  refine ⟨R,realizes,permitted,⟨L',N,hL,hN,cmp⟩,N*K,Nat.mul_pos hN hK,?_⟩
  filter_upwards [cmp,R.extension.strictMono.tendsto_atTop.eventually hlower] with a ha hb
  rw [pow_mul]
  exact (pow_le_pow_left₀ (pow_pos (R.positive a) N).le ha.2 K).trans hb

/-- On the retest clause along the permitted clock, the inserted floor
has its actual initial power room; the added rows are preserved by the
finite history. -/
theorem transverse_floor_room (insert : InsertFloor source) (retest : Retests source)
    (C : Segment Z I E) (r : ℕ) (L : Layout C 0 r) (ok : L.Regular)
    (θ : NumericalWidth)
    (along : ∀ (J : Endpoint source) (g : Retention E.first J), RetestAlong E J g) :
    ∃ R : FloorPlan E, R.Realizes (Segment.identity E) (alongFloor θ C.index ok.1.strict) ∧
      R.Permitted (Segment.identity E) [] ∧ R.initialRoom := by
  obtain ⟨R,realizes,permitted⟩ := insert retest E (alongFloor θ C.index ok.1.strict)
  exact ⟨R,realizes,permitted,R.initialRoom_of_retest realizes.1 permitted along R.addedRowsKept⟩

#print axioms projected.physical_clock
#print axioms transverse_floor_permitted
#print axioms transverse_floor_room

end Hilbert16.CleanRoom.InductionCases
