import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.OpeningMonomials
import Hilbert16.CleanRoom.OpeningSelect
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.ReverseRead
import Hilbert16.CleanRoom.ReverseWidth
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.StoredOpening
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.Retest.PrefixSupport
/-! # The stores before promotion at prescribed reference indices

Both initial substitutions use the same reverse polynomials and
ordinary stores. The stores use up a fixed finite tail of the
starting anchors. Shift the requested selection past this tail.
Source: `05-elimination.tex:233–245,254–281,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageHistory

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m k n M K D l r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}
  {G : FlagSignature M K} {c : Space l}
  {Y : Fin (D + 1) → RealPacketField Tag G (l + 1) (Fin.append c (0 : Space 1))}
  {B : PacketRegimeWitness (Y 0).core} (H : StageHistory source Y B)

set_option maxHeartbeats 1500000 in
theorem promotion_stores (calculus : Packages.FormulaPacketClosure source)
    (V : Segment X H.endpoint H.endpoint) (empty : V.changes = [])
    (depth : ℕ) (p : Promotion l M K) (hp : Width.Regular H.endpoint (p.width (d := D + 1)))
    (pick : ℕ → ℕ) (strict : StrictMono pick)
    (γ : Fin r → Space M) (nonneg : ∀ i, 0 ≤ exponentOfCoordinates M (γ i)) :
    ∃ (Y' : Fin (D + (D + 1) + r + (l + 1) + 1) →
          RealPacketField Tag G (l + 1) (Fin.append c (0 : Space 1)))
      (B' : PacketRegimeWitness (Y' 0).core) (H' : StageHistory source Y' B')
      (W : Segment X H.endpoint H'.endpoint) (extra : List (Change M K)) (time : ℕ → ℕ),
      W.retention = V.retention ∧ W.clock = V.clock ∧
      W.changes = reverseBlock l (D + 1) M K depth ++ extra ++ [.select] ∧
      extra.length = r + (l + 1) ∧
      (∀ a ∈ extra, a.Auxiliary) ∧
      W.StoredStart ∧ H.endpoint.AnchorsKept H'.endpoint W.earlier ∧
      H.endpoint.inputAt H'.endpoint W.earlier = id ∧ StrictMono time ∧
      (∀ i, H.endpoint.indexAt H'.endpoint W.earlier i = pick (time i)) ∧
      W.earlier.ReverseList (Fin.last l) depth γ := by
  obtain ⟨Y₁, B₁, H₁, W₁, extra, ret, clock, _, list, len, stores, stored, kept, read,
    ⟨N, index⟩, reads, _⟩ := H.store_before_thickness calculus V empty
      (fun i a eq => by simp [empty] at eq) depth _ hp γ nonneg
  have above (a : ℕ) : N ≤ pick (a + N) :=
    (Nat.le_add_left N a).trans (strict.id_le _)
  let s := fun a => pick (a + N) - N
  have hs : StrictMono s := by
    intro i j lt
    have := strict (Nat.add_lt_add_right lt N)
    have := above i
    unfold s
    omega
  let H₂ := H₁.subsequence s hs
  have tail := H₁.subsequence_earlier s hs
  let S : Segment H₁.endpoint H₁.endpoint H₂.endpoint :=
    Segment.single tail rfl rfl .select (H₁.subsequence_instructions s hs).symm
  have maps := H₁.subsequence_inputAt s hs S.earlier
  have select := H₁.subsequence_indexAt s hs S.earlier
  have selected : H₁.endpoint.AnchorsKept H₂.endpoint S.earlier :=
    Eventually.of_forall fun i => by rw [maps, select]; rfl
  refine ⟨Y₁, _, H₂, W₁.extend S, extra, fun a => a + N, ret, clock, ?_, len, stores,
    stored.extend S, kept.trans selected, ?_, fun _ _ lt => Nat.add_lt_add_right lt _, ?_,
    reads.extend S.earlier⟩
  · rw [W₁.extend_changes, list]
    rfl
  · exact (Endpoint.inputAt_trans W₁.earlier S.earlier).trans (by rw [read, maps]; rfl)
  · intro i
    refine (congrFun (Endpoint.indexAt_trans W₁.earlier S.earlier) i).trans ?_
    rw [Function.comp_apply, select, index]
    exact Nat.sub_add_cancel (above i)

#print axioms promotion_stores

end Hilbert16.CleanRoom.StageHistory
