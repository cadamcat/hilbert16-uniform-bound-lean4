import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Taylor control of responses retaining their ordinary inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- The same ordinary tests retain their Taylor bounds after moving the
working anchors farther and narrowing the angular regions of a response.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–77,780–786. -/
def responseTaylorControl_of_inputs (O : FlagPacketResponse A seed)
    (hordinary : ∀ i, (O.family.test i).ordinary = (A.test i).ordinary)
    (hanchor : ∀ i, (A.test i).workingAnchor ≤ (O.family.test i).workingAnchor)
    {M : ℕ} (H : OrdinaryTaylorControl A M) : OrdinaryTaylorControl O.family M where
  constant := H.constant
  constant_positive := H.constant_positive
  smallJets := H.smallJets
  real_jet_bound := by
    intro i j a ha u hu hf
    rw [hordinary i] at hu ⊢
    exact H.real_jet_bound i j a ha u hu
      ((sub_le_sub_right (hanchor i) _).trans hf)
  positive_jet_small := by
    intro L i j a hp ha u hu hf hL
    rw [hordinary i] at hu ⊢
    rw [← (O.same_inputs i).2.2.2.2.1] at hL
    exact H.positive_jet_small L i j a hp ha u hu
      ((sub_le_sub_right (hanchor i) _).trans hf) hL
  comparison := by
    intro i sign band j u v hz hf
    rw [hordinary i]
    exact H.comparison i sign band j u v (O.domain_subset i sign band hz)
      ((sub_le_sub_right (hanchor i) _).trans hf)

end Hilbert16.InversePackets.DatumEstimates
