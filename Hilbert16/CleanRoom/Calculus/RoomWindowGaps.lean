import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.LeftSlackFree
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.SelectedRoomWindowReads
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Solved room gaps for controlled families -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P} {W : WideChart S.context}
  {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {T₀ : Type} {n₀ : ℕ} {b₀ : Space n₀} {C₀ : PacketCore T₀ F n₀ b₀}
variable {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

def WindowServesGrowingRoomsAt (C : PacketCore Tag F n b)
    (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (order : ℕ) (power : ℝ) (near : Set (ComplexSpace n))
    (depth : JointGrowth.RayDepth C) (jets : ℕ) (W : PacketRequest m n k b) (side lead : ℝ) : Prop :=
    ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type}
      (A : ControlledPacketTests F b₁ R₁ ι),
      side ≤ R₁.minimumSideWeight → (∀ j, 4 * R₁.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) →
      jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → A.InAngularRooms →
      (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R₁.backstep)) →
      ∀ inner : ℝ, inner < power → (∀ i, (A.test i).geometry.sidePower ≤ inner) →
      ∀ {near' : Set (ComplexSpace n)} (X : WindowFrameTrials C near' order A), X.box ⊆ near →
        X.box ⊆ W.ordinary.larger → (∀ i, (A.test i).path.anchor - W.backstep ≤ X.start i) →
        ∃ (far : RateThreshold m) (K D : ℝ), CommonFar A far ∧ 0 < K ∧ 0 < D ∧
          (∀ (κ : Type) (index : κ → ι), (∀ a, X.ServedWith far lead (index a)) →
            ∃ S : WindowFrameServing C mark power W (X.reindex index), JointGrowth.WindowRoomBounds S side depth D ∧
              (∀ a, (S.actual.test a).path.start ≤ (A.test (index a)).path.start) ∧
              ∀ step : ℝ, lead ≤ step → ∀ a, X.LeadsBy far step (index a) →
                (S.actual.test a).geometry.commonStart = X.start (index a)) ∧
          ∀ i, X.ServedWith far lead i →
            ∀ r : RepresentativeAt (C.logarithm (X.sign i) (X.band i) (X.band i))
                (mark (A.test i).path.freeLog (X.sign i) (X.band i)) (X.input i),
              GrowthAt F ((C.logarithm (X.sign i) (X.band i) (X.band i)).value r.representative) (X.input i)
                (X.band i) K ((A.test i).path.referenceLog (X.band i) (X.point i).re)

namespace SheetGraph

variable (G : SheetGraph X L weight)

def RoomWindowSolvedJetsIn (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (β : ℝ)
    (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι),
        side ≤ Q.minimumSideWeight → (∀ j, Q.maximumJoinEpsilon j ≤ join j) →
        (∀ j, 4 * Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ Q.jetOrder → jets ≤ Q.taylorOrder →
        Q.backstep ≤ β → Q.backstep < Qold.backstep → G.RoomFamily σ A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - Q.backstep)) →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        RoomBox σ Q V →
        G.WindowJetRead σ Qold keep K V A lead

/-- The gaps of the solved determinations for controlled families, read from a fixed lead past their cuts.
Source: `03-separation.tex:461–482,1380–1389`; `04-calculus.tex:46–77,795–869,927–1004`. -/
def RoomWindowSolvedGapsLed (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ) (β : ℝ)
    (V : Set (Space n)) (side : ℝ) (join : Fin m → ℝ) (jets : ℕ) (lead : ℝ) : Prop :=
      ∀ {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι),
        side ≤ Q.minimumSideWeight → (∀ j, Q.maximumJoinEpsilon j ≤ join j) →
        (∀ j, 4 * Q.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j) → jets ≤ Q.jetOrder → jets ≤ Q.taylorOrder →
        Q.backstep ≤ β → Q.backstep < Qold.backstep → G.RoomFamily σ A →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - Q.backstep)) →
        (∀ i u, (A.test i).geometry.commonStart < u → (LeftSlack.consecutiveFloor m).Ready (A.test i).path u) →
        RoomBox σ Q V →
        G.WindowGapRead σ Qold keep K V A lead

/-- The gaps of the solved determinations from their jets, a lead past the cuts fixed before the family.
Source: `04-calculus.tex:46–77,795–869,927–1004`. -/
theorem exists_roomWindowSolvedGaps_at (σ : G.SheetRoom) (Qold : PacketRequest m (n + q) k (Fin.append b u)) (keep K : ℕ)
    (two : 2 ≤ K) (β : ℝ) {V : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ} {lead : ℝ}
    (solved : G.RoomWindowSolvedJetsIn σ Qold keep K β V side join jets lead) :
    G.RoomWindowSolvedGapsLed σ Qold keep K β V side join jets lead := by
  intro Q ι A hside hjoin hjoinOld hjet htaylor hback hshort fam explicit floor fit
  exact WindowJetRead.gaps G two
    (solved A hside hjoin hjoinOld hjet htaylor hback hshort fam explicit floor fit)

end SheetGraph

#print axioms SheetGraph.exists_roomWindowSolvedGaps_at

end Hilbert16.CleanRoom
