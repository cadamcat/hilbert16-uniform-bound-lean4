import Hilbert16.CleanRoom.Calculus.SelectedRoomWindowReads
/-! # Solved room gaps for controlled families -/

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

end SheetGraph

end Hilbert16.CleanRoom
