import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.RequestRooms.AngularRooms
/-! # The angular positive estimates of the calculated old scalars -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.InversePackets.DatumEstimates

variable {Tag₀ : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField Tag₀ F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}
  {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The response keeps the common side parameter of the original
angular family. Source: `04-calculus.tex:46–77,93–122`. -/
theorem FlagPacketResponse.retains_common_side {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {tests : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketFlagEvaluation C (tests.test i)} (response : FlagPacketResponse tests seed)
    (angular : tests.InAngularRooms) :
    ∃ side : ℝ, R.minimumSideWeight ≤ side ∧
      ∀ i, (response.family.test i).geometry.sideWeight = side := by
  obtain ⟨side, large, rooms⟩ := angular
  exact ⟨side.side, large, fun i => (response.side_weight i).trans (rooms i).2.1⟩

/-- The selected scalars of this history have packet data carrying the angular estimates
of that very datum at every forward target of each admitted original family, with planned
responses uniform on full forward domains. The datum is a witness of the statement, not the
one chosen by an unrelated law. Source: `04-calculus.tex:46–77,110–122,197–205,494–605`. -/
def SelectedOldAngularEstimates (H : StageHistory origin Y B) : Prop :=
  ∀ i : Fin (d + 1), AngularDatumLaw (Y i).core

/-- Each selected scalar then has a uniform datum law. -/
theorem SelectedOldAngularEstimates.uniform {H : StageHistory origin Y B}
    (h : SelectedOldAngularEstimates H) (i : Fin (d + 1)) : UniformDatumLaw (Y i).core :=
  (h i).uniform

#print axioms FlagPacketResponse.retains_common_side
#print axioms SelectedOldAngularEstimates
#print axioms SelectedOldAngularEstimates.uniform

end Hilbert16.CleanRoom
