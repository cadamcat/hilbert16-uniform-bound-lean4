import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.FlagContours.Slice
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BackgroundLowerOrder
/-! # Finite ordinary Taylor control of a restricted old history -/

noncomputable section

namespace Hilbert16.Blueprint
open Set Filter Classical

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R W : PacketRequest m n k b} {ι : Type}

/-- The larger original family may pay for the ordinary Taylor order
before it is read at the requested smaller ordinary jet order. -/
def OrdinaryTaylorControl.restrict_refinement {A : ControlledPacketTests F b W ι}
    {B : ControlledPacketTests F b R ι} (h : R.Refines W)
    (tests : ∀ i, B.test i = (A.test i).weaken h) {M : ℕ}
    (D : OrdinaryTaylorControl A M) : OrdinaryTaylorControl B M where
  constant := D.constant
  constant_positive := D.constant_positive
  smallJets := D.smallJets
  real_jet_bound := by
    intro i j a ha u hu hf
    rw [tests i] at hu hf ⊢
    exact D.real_jet_bound i j a ha u hu ((sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hf)
  positive_jet_small := by
    intro L i j a ha hM u hu hf window
    rw [tests i] at hu hf window ⊢
    exact D.positive_jet_small L i j a ha hM u hu ((sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hf) window
  comparison := by
    intro i sign band j u v inside hf
    rw [tests i] at inside hf ⊢
    exact D.comparison i sign band j u v ((A.test i).weaken_domain_subset h inside)
      ((sub_le_sub_left h.2.2.2.2.2.2.2.2.2.2.1 _).trans hf)

end Hilbert16.Blueprint
