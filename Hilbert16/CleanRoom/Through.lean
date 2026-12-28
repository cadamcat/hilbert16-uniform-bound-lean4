import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Transport
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Exact evaluation of a retained sequence through a finite history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.StageChain

open Set Filter
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The initial scalar on all actual independent inputs. This identity
does not require a hit at the selected sequence.
Source: `05-elimination.tex:48–58,623–626,723–748`. -/
theorem evaluation {free : Fin k₀ ↪o Fin k} (H : StageChain source free Y B) (x : Space (n + k))
    (hx : x ∈ (Y 0).core.realDomain) :
    H.input x ∈ P.core.realDomain ∧ (Y 0).value x = P.value (H.input x) := by
  induction H with
  | start O _ =>
    cases O with
    | initial _ _ => exact ⟨hx,rfl⟩
    | expanded _ S retained _ ok =>
      have h := (Refinement.tested source S retained ok).2.2.1 x hx
      exact ⟨h.1, (congrArg Complex.re h.2.2.1).trans (Complex.ofReal_re _)⟩
  | @absorb _ _ _ _ Y B H ready f _ ok pos can ih =>
    have inside := (Stage.store_restriction Y B f ok ready can).real_subset hx
    have eq : Stage.stored Y B f ok 0 = Y 0 := by
      change Stage.stored Y B f ok (0 : Fin (_ + 1)).castSucc = _
      rw [Stage.stored, Fin.snoc_castSucc]
    exact ⟨(ih x inside).1, (congrArg (fun Z => Z.value x) eq).trans (ih x inside).2⟩
  | @move _ _ _ _ _ _ Y B H M ok _ ih =>
    have actual := M.actual Y ok 0 hx
    exact ⟨(ih _ actual.1).1, actual.2.trans (ih _ actual.1).2⟩
  | @implicit _ _ _ _ _ _ Y B _ idx h reg ok _ _ _ ih =>
    have actual := ((Stage.solveWithRaws Y B idx h reg).get ok).actual 0 hx
    exact ⟨(ih _ actual.1).1, actual.2.trans (ih _ actual.1).2⟩
  | adjust _ _ _ _ _ ih | subsequence _ _ _ ih => exact ih x hx
  | narrow _ _ _ h _ ih => exact ih x ((h.choose 0).2.2.2 hx)

end Hilbert16.CleanRoom.StageChain

namespace Hilbert16.CleanRoom.StageHistory

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination


variable {Tag₀ Tag : Type} {m₀ k₀ m k n₀ n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n} {P : RealPacketField Tag₀ F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem evaluation (H : StageHistory source Y B) (x : Space (n + k))
    (hx : x ∈ (Y 0).core.realDomain) :
    H.input x ∈ P.core.realDomain ∧ (Y 0).value x = P.value (H.input x) :=
  H.chain.evaluation x hx

/-- Projection to a section need not hit the old anchor. Exact mode
requires the actual composed map to hit on the selected sequence.
Source: `05-elimination.tex:383–400,623–626,723–726`. -/
def Through (H : StageHistory source Y B) : Prop :=
  ∀ a, H.input (B.point a) = A.point (H.index a)

theorem through_start (source : RootCertificate P A) (pos : P.Positive)
    (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) :
    (StageHistory.start (Origin.initial (source := source) pos record)).Through :=
  fun _ => rfl

theorem hit_value (H : StageHistory source Y B) (hit : H.Through) (a : ℕ) :
    (Y 0).value (B.point a) = P.value (A.point (H.index a)) :=
  (H.evaluation _ (B.admissible a)).2.trans (congrArg P.value (hit a))

#print axioms evaluation
#print axioms hit_value

end Hilbert16.CleanRoom.StageHistory
