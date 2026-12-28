import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
import Hilbert16.CleanRoom.Tools.PaddedChain
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Transport
/-! # The preserved free slices of a padded history

The selections inserted before corrections leave the same cuts and the
same anchors at those cuts.
Source: `05-elimination.tex:624–626,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀}
  {F : FlagSignature m k} {b₀ : Space n₀} {b : Space n}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

theorem StageChain.cutsKeepSlices_padAfter (H : StageChain source free Y B) (depth : ℕ)
    (keep : H.cutsKeepSlices) : (H.padAfter depth).cutsKeepSlices := by
  induction H with
  | start => trivial
  | absorb _ _ _ _ _ _ _ ih | move _ _ _ _ ih | implicit _ _ _ _ _ _ _ _ ih
  | subsequence _ _ _ ih => exact ih keep
  | narrow _ _ _ _ _ ih => exact ⟨ih keep.1, keep.2⟩
  | adjust H offset small fixed ok ih =>
    by_cases h : depth ≤ H.path.length
    · have eq : padAfter depth (.adjust H offset small fixed ok) =
          .adjust (.subsequence (padAfter depth H) id strictMono_id) offset small fixed ok := if_pos h
      rw [eq]
      exact ih keep
    · have eq : padAfter depth (.adjust H offset small fixed ok) =
          .adjust (padAfter depth H) offset small fixed ok := if_neg h
      rw [eq]
      exact ih keep

theorem Endpoint.cutsKeepSlices_padAfter (E : Endpoint source) (depth : ℕ)
    (keep : E.history.chain.cutsKeepSlices) : (E.padAfter depth).history.chain.cutsKeepSlices :=
  E.history.chain.cutsKeepSlices_padAfter depth keep

#print axioms StageChain.cutsKeepSlices_padAfter
#print axioms Endpoint.cutsKeepSlices_padAfter

end Hilbert16.CleanRoom
