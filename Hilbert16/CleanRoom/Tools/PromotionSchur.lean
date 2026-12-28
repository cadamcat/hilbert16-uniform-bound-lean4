import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The prescribed inverse-record precision supplies the Schur column

Once the ambient zero-section width agrees with the center member's
width at its hit, the same inverse and powers control the distinguished
residual column. Source: `05-elimination.tex:334–381,847–857`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

/-- The measured inverse-record derivative bounds immediately give
the entire power-neighborhood Schur column for the selected promotion. -/
theorem schurAt_of_bounds {powers : Powers} {order precision : ℕ}
    (bounds : L.Bounds R.referenceTransverse order powers (some precision)) :
    R.SchurAt powers order precision := by
  cases mode : R.mode with
  | thickness => simp only [SchurAt,mode]
  | promotion d b p ξ =>
    rw [SchurAt,mode]
    obtain ⟨c,a₀,a₁,K,hc,h₀,h₁,hK,all⟩ := bounds
    refine ⟨a₀,a₁,K,h₀,h₁,hK,?_⟩
    filter_upwards [all] with t ht
    obtain ⟨_,_,_,_,_,B,small⟩ := ht
    refine ⟨B,fun y hy => ?_⟩
    calc ‖L.inverseRecords t B.inverse y (Pi.single ξ 1)‖ ≤
        ‖L.inverseRecords t B.inverse y‖ * ‖(Pi.single ξ 1 : Space e)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖L.inverseRecords t B.inverse y‖ := by rw [Pi.norm_single,norm_one,mul_one]
      _ ≤ K * R.referenceTransverse t ^ precision := small precision rfl y hy

/-- After exact synchronization of the reference width, the same
member supplies the requested layout bounds and Schur estimate. -/
theorem schurAt_of_controlled {profile : PrefixData J} {order precision : ℕ}
    {ρ : ℕ → ℝ} (controlled : L.Controlled profile ρ order (some precision))
    (same : C.hitScale ρ = R.referenceTransverse) :
    R.SchurAt (profile.powers profile.shape.length) order precision := by
  apply R.schurAt_of_bounds
  exact same ▸ controlled.2.2.2.2

#print axioms schurAt_of_bounds
#print axioms schurAt_of_controlled

end Hilbert16.CleanRoom.LiftRequest
