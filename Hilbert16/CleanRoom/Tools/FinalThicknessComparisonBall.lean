import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.LayoutTangent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.ThicknessDrop
import Hilbert16.CleanRoom.ThicknessPermutation
import Hilbert16.CleanRoom.Tools.FinalThicknessTangent
import Hilbert16.CleanRoom.Tools.KeptThicknessOrder
/-! # The common corrected tangent ball

The final comparison gives the tangent error on an independent
source ball of its prescribed power. The canonical retained layout
identifies the projected argument with the actual lower source
point. Source: `05-elimination.tex:425–435,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {V : Segment X I E} {M : Layout V e r}
  {ρ : ℕ → ℝ} {pw order precision : ℕ} {time : ℕ → ℕ}

/-- Compare the actual tangent outputs at all points in the
corrected source ball, including every record and exogenous
coordinate of the lower initial chart. -/
theorem final_tangent_on_ball (hits : V.Hits) (kept : R.keepsAt M time)
    (thick : R.mode.fresh = 1) (extra : M.exogenous = R.liftSlots L.exogenous)
    (clock : V.clock = R.clock) (one : 1 ≤ order)
    (compare : R.compareAt V D E ρ pw order precision) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ i in atTop,
      ∀ z ∈ ball (M.anchor i) (c * V.hitScale ρ i ^ pw),
        z ∈ M.domain i ∧ R.dropParameter z ∈ L.domain (time i) ∧
          ∀ v j, |M.tangent i z v (R.ambientSlot j) -
            L.tangent (time i) (R.dropParameter z) (R.dropParameter v) j| ≤
              K * V.hitScale ρ i ^ precision * ‖v‖ := by
  obtain ⟨old,new,tail,p,proj,pass,low,c,K,hc,hK,close⟩ := compare
  have perm := kept.thickness_order thick extra p pass
  have tick : ∀ a, I.indexAt E V.earlier a = R.referenceIndex (time a) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,indices⟩ := kept
    exact indices
  have center : V.hitAt E tail = E.anchors.point := by
    funext a
    rw [Segment.hitAt,Endpoint.inputAt_refl tail]
    rfl
  rw [center] at close
  refine ⟨c,K,hc,hK,?_⟩
  filter_upwards [close] with i hi z hz
  have near : M.assemble i z ∈ ball (E.anchors.point i) (c * V.hitScale ρ i ^ pw) := by
    rw [← M.assemble_anchor hits i]
    exact mem_ball.mpr ((M.assemble_dist i z (M.anchor i)).trans_lt (mem_ball.mp hz))
  have both := hi (M.assemble i z) near
  have fix := assembly_freeze (M := M) hits i z
  have assemble := R.project_assemble thick p pass perm clock tick i
  have inside : z ∈ M.domain i := by
    have read := both.1.1
    rw [fix] at read
    exact read
  have there : R.dropParameter z ∈ L.domain (time i) := by
    have read := both.1.2
    rw [fix,assemble] at read
    exact read
  exact ⟨inside,there,tangent_of_final_comparison hits low assemble inside there (both.2 1 one)⟩

#print axioms final_tangent_on_ball

end Hilbert16.CleanRoom.LiftRequest
