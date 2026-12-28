import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularLabelCharges
import Hilbert16.CleanRoom.Calculus.AngularRestrictionPrecision
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawListMembers
import Hilbert16.CleanRoom.Tools.JointLawSmallerItems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
/-! # Charges of the sources after reading fewer items -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Blueprint.RequestBoundsRestriction Hilbert16.Blueprint.FrameEstimateRestriction

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
  {O R S : PacketRequest m n k b} {ι : Type}

/-- The selected estimates at fewer items carry their original physical charges. -/
theorem restrictsTo_items_atCharges (A : ControlledPacketTests F b O ι)
    (small : (O.withItems S).Refines (O.withItems R)) (charge : PacketAtom K → ℝ) :
    ∀ (E : ∀ i, PacketEvaluation K ((A.withItems R).test i)) (B : DifferentiatedPacketBounds (A.withItems R) E),
      HasAtomSourceCharge B.toUniformPacketBounds charge →
      ∃ (E' : ∀ i, PacketEvaluation K ((A.withItems S).test i)) (B' : DifferentiatedPacketBounds (A.withItems S) E'),
        ReadsEstimates B B' ∧ B'.sourcePrecision = B.sourcePrecision ∧ B'.joinPrecision = B.joinPrecision ∧
          HasAtomSourceCharge B'.toUniformPacketBounds charge := by
  let X := O.withItems R
  let A₀ := A.withItems R
  have initial : ∀ (E : ∀ i, PacketEvaluation K ((A₀.weaken X.refines_refl rfl).test i))
      (B : DifferentiatedPacketBounds (A₀.weaken X.refines_refl rfl) E),
      HasAtomSourceCharge B.toUniformPacketBounds charge →
      ∃ (E' : ∀ i, PacketEvaluation K ((A₀.weaken small rfl).test i))
        (B' : DifferentiatedPacketBounds (A₀.weaken small rfl) E'),
        ReadsEstimates B B' ∧ B'.sourcePrecision = B.sourcePrecision ∧ B'.joinPrecision = B.joinPrecision ∧
          HasAtomSourceCharge B'.toUniformPacketBounds charge := by
    intro E B paid
    exact ⟨fun i => (E i).weaken small, restrictBounds A₀ small small rfl rfl rfl rfl B,
      readsEstimates_inner A₀ X.refines_refl rfl small small rfl rfl rfl rfl E B, rfl, rfl,
      paid.restrict A₀ small small rfl rfl rfl rfl⟩
  rwa [family_self, withItems_weaken A small] at initial

section Members

variable {u : ℕ} {C : PacketCore Tag F n b}
  {W : ListRequest m n k u b} {A : ControlledPacketTests F b W.controls ι} {Z : Fin u → FrameAtom C}
  {B : OwnEstimates W A Z} {cut : RateThreshold m} {y : FrameAtom C} {S' : PacketRequest m n k b}
  {g : PacketRequest m n k b → ℝ}

/-- The selected list member at fewer demands keeps the charges of its original atoms. -/
theorem ListMember.restrict_atCharges (M : ListMember B cut y S g)
    (small : (W.controls.withItems S').Refines (W.controls.withItems S))
    {charge : PacketAtom y.core → ℝ} (paid : HasAtomSourceCharge M.bounds.toUniformPacketBounds charge) :
    ∃ M' : ListMember B cut y S' g, ReadsEstimates M.bounds M'.bounds ∧
      HasAtomSourceCharge M'.bounds.toUniformPacketBounds charge ∧ M'.bounds.joinPrecision = M.bounds.joinPrecision := by
  obtain ⟨E, D, reads, _, join, charged⟩ := restrictsTo_items_atCharges A small charge M.evaluation M.bounds paid
  exact ⟨M.restrict_read small reads, reads, charged, join⟩

end Members

#print axioms ListMember.restrict_atCharges

end Hilbert16.CleanRoom.JointGrowth
