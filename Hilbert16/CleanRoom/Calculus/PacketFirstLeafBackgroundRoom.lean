import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FirstLeafBackgroundDomains
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.FirstLeafItemRoom
import Hilbert16.Separation.FirstLeafRootRequest
import Hilbert16.Separation.Pending.FirstLeafRooms
import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.Separation.TerminalRequestAt
/-! # A compact ordinary room for the prescribed leaf visits -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Fix one compact neighbourhood in all the new main and background
domains of the prescribed leaf. Source: `03-separation.tex:91–112,1065–1166,1335–1354`;
`04-calculus.tex:46–77,141–158`. -/
theorem exists_packetFirstLeafRooms (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) :
    ∃ K : Set (ComplexSpace n), IsCompact K ∧ K ∈ 𝓝 (fun j => (b j : ℂ)) ∧ FirstLeafItemRoom C ν K ∧
      PacketLeafBackgroundRoom C (exponentCoordinates m ν) K ∧
      TerminalRoomAt C (packetLastBand C) (exponentCoordinates m ν)
        (exponentCoordinates m ν (packetLastBand C)) K := by
  obtain ⟨r, hr, terminal, items⟩ := exists_first_leaf_rooms C ν first
  let K := Metric.closedBall (fun j => (b j : ℂ)) r
  exact ⟨K, isCompact_closedBall _ _, Metric.closedBall_mem_nhds _ hr,
    items, items.2.2.2, terminal⟩

#print axioms exists_packetFirstLeafRooms

end Hilbert16.CleanRoom
