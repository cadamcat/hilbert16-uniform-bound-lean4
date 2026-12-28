import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.LogRemainder
import Hilbert16.CleanRoom.OpeningMonomials
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PromotionStep
import Hilbert16.CleanRoom.PromotionValid
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
/-! # The initial promotion over the selected reference indices

The reverse polynomials and the original ordinary inputs have
already been stored. Apply the promotion on this very chart,
read the lower coordinates by erasing the solved variable, and
compose the two selection clocks.
Source: `05-elimination.tex:103–117,233–269,319–332,354–372`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K D d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}
  {G : FlagSignature M K} {c : Space l}
  {Y : Fin (D + 1) → RealPacketField Tag G (l + 1) (Fin.append c (0 : Space 1))}
  {Z : Fin (d + 1) → RealPacketField Tag G (l + 1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} {B' : PacketRegimeWitness (Z 0).core}
  (H : StageHistory source Y B) (H' : StageHistory source Z B')
  {p : Promotion l M K}

set_option maxHeartbeats 1500000 in
theorem promotion_selected (calculus : Packages.FormulaPacketClosure source)
    (V : Segment X H.endpoint H'.endpoint)
    (empty : V.changes.filterMap Change.shape = [])
    (valid : ∀ i c, V.changes[i]? = some c → V.validChange i c)
    (read : H.endpoint.inputAt H'.endpoint V.earlier = id)
    (anchors : H.endpoint.AnchorsKept H'.endpoint V.earlier)
    (unused : p.directSlot ∉ range V.retention.position)
    (chain : ResidualChain p V.retention H.endpoint p.width p.directSlot True)
    (test : LogSensitivity H.endpoint p.width p.directSlot (Fin.castAdd K (Fin.last l)) 1) :
    ∃ (T' : Type) (Y' : Fin (d + 1 + 1 + 1) → RealPacketField T' G l c)
      (B'' : PacketRegimeWitness (Y' 0).core) (G' : StageHistory source Y' B'')
      (S : Segment H'.endpoint H'.endpoint G'.endpoint),
      S.retention = Retention.identity H'.endpoint ∧ S.clock = id ∧
      S.changes = [.promotion (d + 1) c p none] ∧
      (∀ i a, (V.extend S).changes[i]? = some a → (V.extend S).validChange i a) ∧
      (∀ x, eraseGraphState (q := 1) ((V.extend S).atStart x) = x) ∧
      (∀ x ∈ G'.endpoint.field.core.realDomain,
        (V.extend S).atStart x (Fin.castAdd K (Fin.last l)) =
          H.value p.width.formula ((V.extend S).atStart x) * lateralSign p.sign) ∧
      ∀ᶠ i in atTop, B''.point i =
        eraseGraphState (q := 1) (B.point (H.endpoint.indexAt G'.endpoint (V.extend S).earlier i)) := by
  have reg : Width.Regular H'.endpoint p.width :=
    Width.regular_of_log H'.endpoint _ (Or.inr ⟨p.constant, p.remainder, rfl⟩)
  obtain ⟨T', Y', B'', G', S, ret, clk, changes, erase, eq, sample, _⟩ :=
    H'.promotion_step calculus p reg
  have valid' := V.valid_promotion S empty valid read anchors changes unused chain test
  have input : (V.extend S).atStart = S.atStart :=
    (V.extend_atStart S).trans (by rw [show V.atStart = id from read]; rfl)
  refine ⟨T', Y', B'', G', S, ret, clk, changes, valid', ?_, ?_, ?_⟩
  · rw [input]
    exact erase
  · intro x hx
    rw [input]
    exact (eq x hx).trans (congrArg (· * lateralSign p.sign)
      (p.width_on_prefix V.earlier read _ (S.earlier.inside x hx)))
  · filter_upwards [(Endpoint.indexAt_strictMono S.earlier).tendsto_atTop.eventually anchors]
      with i hi
    have idx := congrFun (Endpoint.indexAt_trans V.earlier S.earlier) i
    rw [read, id_eq] at hi
    have ci : S.index i = H'.endpoint.indexAt G'.endpoint S.earlier i := by
      rw [Segment.index, clk, id_eq]
    exact (sample i).trans (congrArg (fun z => eraseGraphState (n := l) (q := 1) (k := K) z)
      (((congrArg B'.point ci).trans hi).trans (congrArg B.point idx.symm)))

#print axioms promotion_selected

end Hilbert16.CleanRoom.StageHistory
