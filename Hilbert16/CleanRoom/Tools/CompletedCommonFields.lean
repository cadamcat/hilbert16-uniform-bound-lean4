import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Tools.ComparedHistoryNarrow
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
import Hilbert16.CleanRoom.Tools.CompletedRelativePrimitiveCompare
import Hilbert16.CleanRoom.Tools.StageCommonAlong
/-! # Common fields at corresponding actual stages -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {U V : Endpoint source}

/-- Two actual stages have the same independent coordinates and
flag and the same real field values along each common admitted
regime. Their selected reference clocks may be distinct. -/
def CommonFields (U V : Endpoint source) : Prop :=
  ∃ (Tag : Type) (Z : Fin (U.d+1) → RealPacketField Tag U.F U.n U.b)
    (B : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z B),
    H.endpoint = V ∧ Stage.CommonAlong U.slots Z

theorem CommonFields.select_left (h : U.CommonFields V) (s : ℕ → ℕ) (hs : StrictMono s) :
    (U.selectAnchors s hs).CommonFields V := h

theorem CommonFields.select_right (h : U.CommonFields V) (s : ℕ → ℕ) (hs : StrictMono s) :
    U.CommonFields (V.selectAnchors s hs) := by
  obtain ⟨Tag,Z,B,H,rfl,common⟩ := h
  exact ⟨Tag,Z,_,H.subsequence s hs,rfl,common⟩

theorem CommonFields.of_compared {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ} (h : U.ComparedFieldsAt V x t) :
    U.CommonFields V := by
  obtain ⟨Tag,Z,B,H,rfl,_,_,_,common⟩ := h
  exact ⟨Tag,Z,B,H,rfl,common⟩

/-- The comparison can be read from its actual stages, including
the original free embedding independently of the field values. -/
theorem CommonFields.compared_at (h : U.CommonFields V)
    {x : ℕ → Space (U.n+U.k)} {t : ℕ → ℕ}
    (points : HEq V.anchors.point x) (clock : V.index = U.index ∘ t)
    (free : HEq V.oldFree U.oldFree) : U.ComparedFieldsAt V x t := by
  obtain ⟨Tag,Z,B,H,rfl,common⟩ := h
  exact ⟨Tag,Z,B,H,rfl,eq_of_heq free,eq_of_heq points,clock,common⟩

#print axioms CommonFields.select_left
#print axioms CommonFields.select_right
#print axioms CommonFields.of_compared
#print axioms CommonFields.compared_at

end Hilbert16.CleanRoom.Endpoint
