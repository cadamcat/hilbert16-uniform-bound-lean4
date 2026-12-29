import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.AffineAnswers
import Hilbert16.CleanRoom.Calculus.PreparedRouteAffineLaw
/-! # The prepared joint law under an affine ordinary change -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.AffineListed (inAngularRooms_push)

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {Y : Fin v → FrameAtom C}
  (L : Space n ≃L[ℝ] Space n)

private theorem affineDatumReceipt_actual {K : PacketCore Tag F n b}
    (D : PacketData K) (receipts : DatumReceipts D) :
    DatumReceipts (pullDatum b c L (⟨K, D⟩ : AffineDatumSource Tag F n b)) := by
  let source : AffineDatumSource Tag F n b := ⟨K, D⟩
  obtain ⟨⟨path⟩, cuts, rebase, growth, full⟩ := receipts
  exact ⟨affine_datum_complexSupply c L source path,
    Calculation.Affine.datum_starts c L source cuts,
    pull_datum_rebase_with_domains b c L source rebase,
    Calculation.Affine.datum_growth c L source growth,
    fullForwardDatum_affine L source full⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
