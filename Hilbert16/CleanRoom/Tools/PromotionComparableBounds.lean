import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorModeration
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.PromotionSchur
import Hilbert16.CleanRoom.Tools.WidthPowerTransfer
/-! # The center family's Schur bounds at its calibrated width

The estimates at the center's reference width can be written at any
power-comparable physical calibration. The inverse and neighborhood
powers are fixed before requesting the additional precision needed
for the inverse-record derivative. Source:
`05-elimination.tex:334–381,643–673,847–864`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  (R : LiftRequest X I L)

/-- The measured member's complete prefix profile pays the moderate
monomial inventory along its actual completed hit. -/
theorem moderate_inventory_of_controlled {profile : PrefixData J} {order : ℕ} {ρ : ℕ → ℝ} {accuracy : Option ℕ}
    (controlled : L.Controlled profile ρ order accuracy)
    (pos : ∀ᶠ a in atTop, 0 ≤ C.hitScale ρ a) :
    ∀ γ ∈ Factors.inventory J.F J.instructions C.changes,
      Factors.moderate γ (fun t => J.field.scale (R.hit t)) (C.hitScale ρ) := by
  have generators := ((controlled.2.1).2.2.2.1 0 (Nat.zero_le _)).2
  rw [C.stage_zero] at generators
  obtain ⟨prior,same,all⟩ := generators
  intro γ mem
  apply Factors.moderate_of_generated (controlled.2.1.1.2.2.2.2 γ mem) _ pos
  intro δ member
  exact all δ member

/-- Fixed power comparisons between the selected center width and
the zero-section width permit the same choice of powers for all
calibrated lifts. The requested precision is multiplied by a fixed
integer before choosing the lower member. -/
theorem moderate_schur_of_comparable {profile : PrefixData J} {order precision K N : ℕ} {ρ : ℕ → ℝ}
    (regular : L.Regular)
    (controlled : L.Controlled profile ρ (max order 2+1) (some (N*precision)))
    (comparison : ∀ᶠ a in atTop, 0 < R.referenceTransverse a ∧ R.referenceTransverse a ≤ 1 ∧
      0 < C.hitScale ρ a ∧ R.referenceTransverse a^K ≤ C.hitScale ρ a ∧
      (C.hitScale ρ a)^N ≤ R.referenceTransverse a) :
    R.Moderate ((profile.powers profile.shape.length).weakenWidth K) order ∧
    R.SchurAt ((profile.powers profile.shape.length).weakenWidth K) (max order 2+1) precision := by
  have floor : ∀ᶠ a in atTop, 0 < R.referenceTransverse a ∧ R.referenceTransverse a ≤ 1 ∧
      0 < C.hitScale ρ a ∧ R.referenceTransverse a^K ≤ C.hitScale ρ a :=
    comparison.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have cost : ∀ᶠ a in atTop, ∀ q, some precision = some q →
      ∃ q', some (N*precision) = some q' ∧ (C.hitScale ρ a)^q' ≤ R.referenceTransverse a^q := by
    filter_upwards [comparison] with a ha q hq
    have eq : q = precision := Option.some.inj hq.symm
    subst q
    refine ⟨N*precision,rfl,?_⟩
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos ha.2.2.1 N).le ha.2.2.2.2 precision
  have bounds := controlled.2.2.2.2.weakenWidthWithAccuracy floor cost
  refine ⟨⟨regular,bounds.forgetAccuracy,?_⟩,R.schurAt_of_bounds bounds⟩
  intro γ mem
  obtain ⟨p,old⟩ := R.moderate_inventory_of_controlled controlled
    (comparison.mono fun _ h => h.2.2.1.le) γ mem
  refine ⟨K*p,?_⟩
  filter_upwards [old,comparison] with a ha hc
  have scale := pow_le_pow_left₀ (pow_pos hc.1 K).le hc.2.2.2.1 p
  rw [← pow_mul] at scale
  exact ⟨scale.trans ha.1,scale.trans ha.2⟩

#print axioms moderate_inventory_of_controlled
#print axioms moderate_schur_of_comparable

end Hilbert16.CleanRoom.LiftRequest
