import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassivePair
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.Tools.MatchedLastCoordinate
import Hilbert16.CleanRoom.Tools.NegligibleThicknessHits
import Hilbert16.CleanRoom.Tools.SingleThicknessJacobian
import Hilbert16.Retest.PrefixSupport
/-! # The complete independent input map of one thickness

All bounded variables preceding the last coordinate and every free
variable are retained. The final ordinary coordinate is multiplied
by the prescribed width power. Composing with the actual regular
back map therefore gives the inverse estimate in the original
matched reference variables. Source: `05-elimination.tex:636–685,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

variable {X J U E : Endpoint source}

/-- A plain exact suffix reads the actual former anchor. -/
theorem Plain.anchorsKept_of_hits {S : Segment U U E} (plain : S.Plain) (hits : S.Hits) :
    U.AnchorsKept E S.earlier := by
  refine Eventually.of_forall fun a => ?_
  change S.atStart (E.anchors.point a) = U.anchors.point (U.indexAt E S.earlier a)
  rw [← plain.input,← plain.index,hits.exact_hit]

/-- The eventual width identity passes to a later exact reading of
the multiplier without changing its initial formula. -/
theorem eventual_width_read_after_store (S : Segment U U E)
    (h : J.Earlier U) (w : StageWidth J) (v : StageWidth U) (v' : StageWidth E)
    (read : ∀ R : PacketRegimeWitness U.field.core, ∀ᶠ a in atTop,
      v.current U (R.point a) = w.current J (J.inputAt U h (R.point a)))
    (stored : ∀ x ∈ E.field.core.realDomain, v'.current E x = v.current U (S.atStart x)) :
    ∀ R : PacketRegimeWitness E.field.core, ∀ᶠ a in atTop,
      v'.current E (R.point a) = w.current J (J.inputAt E (h.trans S.earlier) (R.point a)) := by
  intro R
  have pulled := S.earlier.eventual_predicate_pullback
    (fun x => v.current U x = w.current J (J.inputAt U h x)) read R
  filter_upwards [pulled] with a ha
  rw [stored _ (R.admissible a),Endpoint.inputAt_trans,Function.comp_apply]
  exact ha

end Segment

namespace StageHistory

variable {Tag Tag' : Type} {M K l d d' : ℕ} {G : FlagSignature M K} {c : Space l}
  {Y : Fin (d+1) → RealPacketField Tag G (l+1) (Fin.append c (0 : Space 1))}
  {Y' : Fin (d'+1) → RealPacketField Tag' G (l+1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Y' 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- Read the last-coordinate scaling and all the untouched independent
inputs on the actual thickness and its exact selection. -/
theorem thickness_input_reads (H : StageHistory source Y B) (H' : StageHistory source Y' B')
    (S : Segment H.endpoint H.endpoint H'.endpoint) (plain : S.Plain)
    (w : StageWidth H.endpoint) (power : ℕ) (hp : 0 < power)
    (steps : S.changes = [.thickness c 0 ⟨w,power,hp⟩,.select])
    (eq : ∀ x ∈ H'.endpoint.field.core.realDomain,
      S.input x (Fin.castAdd K (Fin.last l)) = w.current H.endpoint (S.input x) ^ power * x (Fin.castAdd K (Fin.last l))) :
    ∀ x ∈ H'.endpoint.field.core.realDomain, ∀ j : Fin ((l+1)+K),
      S.atStart x j = if j = Fin.castAdd K (Fin.last l) then
        w.current H.endpoint (S.atStart x) ^ power * x (Fin.castAdd K (Fin.last l)) else x j := by
  intro x hx j
  by_cases e : j = Fin.castAdd K (Fin.last l)
  · subst j
    rw [if_pos rfl,← plain.input]
    exact eq x hx
  · rw [if_neg e]
    have trace : Change.preserves S.changes (InputPlace.ofIndex j) (InputPlace.ofIndex j) := by
      have retained : (InputPlace.ofIndex j).retained l := by
        induction j using Fin.addCases with
        | left j =>
          rw [InputPlace.ofIndex_left,InputPlace.retained]
          have no : j ≠ Fin.last l := fun h => e (congrArg (Fin.castAdd K) h)
          have lt := j.isLt
          have ne : j.val ≠ l := fun h => no (Fin.ext h)
          omega
        | right j => simp [InputPlace.retained]
      unfold Change.preserves
      rw [steps]
      simp only [List.filterMap_cons,Change.shape,List.filterMap_nil,Follows,Shape.keeps]
      exact ⟨_,⟨retained,rfl⟩,rfl⟩
    exact S.read_retained trace x

#print axioms thickness_input_reads

end StageHistory

#print axioms Segment.Plain.anchorsKept_of_hits
#print axioms Segment.eventual_width_read_after_store

end Hilbert16.CleanRoom
