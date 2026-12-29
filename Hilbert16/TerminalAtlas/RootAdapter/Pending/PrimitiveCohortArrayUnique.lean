import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.ResidualData
import Hilbert16.LocalElimination.Source.GuardedReplayedCohort
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PairedArrayOfCommonRealPacket
import Hilbert16.FramePolynomial.PayloadPacketOfData
/-! # The array of a concretely realized primitive is unique

Two concrete realizations of one substituted jet restrict to a common
ordinary frame inside their fixed complex rooms and a common free room.
The guarded polynomial difference has its own datum. Equality of the
real jets on that room then determines both original signed arrays.
Source: `03-separation.tex:222–253`, `04-calculus.tex:95–158,245–313`. -/

noncomputable section

namespace Hilbert16.RawPackets

open Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.CleanRoom
open Hilbert16.FramePolynomial Hilbert16.LocalElimination

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {D : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model D} {word : List (Fin a)}

/-- The arrays of two members of one cohort agree when both realize the same
primitive jet. Source: `03-separation.tex:222–253`, `04-calculus.tex:95–158,245–313`. -/
theorem pairedArray_eq_of_fixedCohort (array : Fin 2 → PairedArray m n b) {r : ℕ} {keep : Fin r ↪o Fin k}
    {E₀ : FlagChartExtension D}
    (cohort : PassiveFixedChartCohort keep E₀ (fun _ : Fin 2 => A) (fun _ => word) array) :
    array 0 = array 1 := by
  obtain ⟨E, V, Q, R, Y, prepare, refines, arrays, members, _, states, domains, fits, keeps, prepareWords, L, _⟩ :=
    exists_guardedReplayedCohort cohort 0
  let X : PacketTuple R.core 2 :=
    { core := fun i => (Q i).core
      data := fun i => (Q i).data
      path_supply := fun i => (Q i).data.pathSupply
      backgroundAtlas := fun i => members i ▸ (Y i).backgroundAtlas_frame
      background := fun i => members i ▸ (Y i).background_frame
      logarithm := fun i => members i ▸ (Y i).logarithm_frame
      lift := fun i => members i ▸ (Y i).realLift_frame
      free_domain := fun i => members i ▸ (Y i).freeDomain_frame }
  let Src : Option (Fin 2) → SeededFrameAtom R.core :=
    fun o => chartFrameSource E R.regular (Option.elim o (FrameAtom.context R.core) Y)
  obtain ⟨Z, data, _, _⟩ := AtomicResidualPacketData.guardedResidualData_exists R.data states
    Src prepare refines _ L prepareWords domains fits keeps X some members packetDifference
  let P := framePolyPayloadPacketOfData X packetDifference Z data data.pathSupply
  have agree (x : Space (n + k)) (hx : x ∈ P.core.realDomain) :
      (X.core 0).realFunction x = (X.core 1).realFunction x := by
    have read (i : Fin 2) : (X.core i).realFunction x = (independentJet word K.transfer (A.arguments x) : ℂ) := by
      have hx' := P.actual.input_room i hx
      exact ((Q i).core.realFunction_identity x hx').symm.trans ((Q i).actual_jet x hx')
    exact (read 0).trans (read 1).symm
  exact (arrays 0).symm.trans ((pairedArray_eq_of_common_real_packet X P agree).trans (arrays 1))

end Hilbert16.RawPackets
