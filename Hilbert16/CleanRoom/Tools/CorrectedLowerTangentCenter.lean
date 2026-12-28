import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.Tools.KeptThicknessOrder
/-! # The projected corrected center of the tangent ball

Deleting the fresh thickness parameter from the actual corrected
layout anchor gives exactly the lower independent input used in
the correction receipt. Its prescribed power accuracy places it
inside the lower inverse neighborhood at the same width and clock.
Source: `05-elimination.tex:383–400,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
  {old new : Powers} {precision pw : ℕ}

/-- The selected projected lower anchors converge to the lower
member's independent anchors to every fixed smaller power than
the requested correction precision. -/
theorem Corrected.lower_tangent_center (h : R.Corrected M R.ambientReferenceWidth old new precision)
    (calculus : Packages.FormulaPacketClosure source) (thick : R.mode.fresh = 1)
    (extra : M.exogenous = R.liftSlots L.exogenous) (clock : V.clock = R.clock) (large : pw < precision) :
    ∃ time : ℕ → ℕ, R.keepsAt M time ∧ StrictMono time ∧
      V.hitScale R.ambientReferenceWidth = R.referenceWidth ∘ time ∧
      PowerMove (L.anchor ∘ time) (fun a => R.dropParameter (M.anchor a)) (R.referenceWidth ∘ time) pw := by
  obtain ⟨valid,time,p,K,kept,retain,hK,accurate⟩ := h
  have perm := kept.thickness_order thick extra p retain
  have tick : ∀ a, I.indexAt E V.earlier a = R.referenceIndex (time a) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,indices⟩ := kept
    exact indices
  have ht : StrictMono time := by
    obtain ⟨_,_,_,_,strict,_,_,_,_,_,_⟩ := kept
    exact strict
  have width : V.hitScale R.ambientReferenceWidth = R.referenceWidth ∘ time := by
    funext a
    change R.ambientReferenceWidth (I.indexAt E V.earlier a) = R.referenceWidth (time a)
    rw [tick,R.ambientReferenceWidth_at]
  obtain ⟨pos,lim⟩ := R.selected_width_limits calculus
  refine ⟨time,kept,ht,width,PowerMove.of_power large (lim.comp ht.tendsto_atTop)
    (ht.tendsto_atTop.eventually pos) (K := K) ?_⟩
  filter_upwards [accurate 1 one_pos] with a ha
  obtain ⟨_,_,_,read,_,_,_,_,_,_,_,_,distance,_,_,_⟩ := ha
  have eq := R.project_assemble thick p retain perm clock tick a (M.anchor a)
  rw [M.assemble_anchor valid.1 a] at eq
  have point : (fun i => p.project (E.anchors.point a) (L.perm (Fin.castAdd Y.k i))) = R.dropParameter (M.anchor a) := by
    funext j
    have read := congrFun eq.symm (L.perm (Fin.castAdd Y.k j))
    simpa only [Layout.assemble,Equiv.symm_apply_apply,Fin.append_left] using read.symm
  change ‖(fun i => p.project (E.anchors.point a) (L.perm (Fin.castAdd Y.k i))) - L.anchor (time a)‖ ≤
      K * R.ambientReferenceWidth (R.referenceIndex (time a))^precision at distance
  rw [point,R.ambientReferenceWidth_at] at distance
  simpa only [Function.comp_apply,dist_eq_norm] using distance

#print axioms Corrected.lower_tangent_center

end Hilbert16.CleanRoom.LiftRequest
