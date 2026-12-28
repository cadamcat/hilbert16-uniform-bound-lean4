import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionFamily
import Hilbert16.OrdinaryProducers.SectionGrowthJets
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionResponse
import Hilbert16.OrdinaryProducers.SectionRoom
import Hilbert16.OrdinaryProducers.SectionSource
/-! # Uniform background jets along the ordinary zero section -/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {n k : ℕ}

variable {Tag : Type} {m : ℕ} {F : FlagSignature m k} {ι : Type}
  {C : PacketCore Tag F (n + 1) 0}
  {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
  (A : ControlledPacketTests F (0 : Space (n + 1)) W ι)
  (E : ∀ i, PacketEvaluation C (A.test i))
  (B : UniformPacketBounds A E)
  (hsec : ∀ i (z : ℂ), (A.test i).ordinary.value z =
    complexOrdinarySection n (complexOrdinaryProjection n ((A.test i).ordinary.value z)))

/- Source: 04-calculus.tex:95–100,154,198–202,229–231.
Take the common K from B.background_jets. The projected background jet is the
old jet of embedZeroSectionWord n k word; embedWord_mem_of_pullback provides
its request membership. Projected tests copy the old geometry and path, so
belowSide and threshold readiness are unchanged. Keep the same K. -/
/-- Section projection keeps the old common bound for background jets.
Source: 04-calculus.tex:95–100,154,198–202,229–231. -/
theorem projectUniform_background_jets :
    ∃ K : ℝ, ∀ i sign (j : Fin m) l,
      ∀ word ∈ (pullbackPacketRequest W).derivatives, ∀ z,
      z ∈ ((projectPacketTest (A.test i) (hsec i)).geometry.room sign j).belowSide →
      B.threshold.Ready (projectPacketTest (A.test i) (hsec i)).path z.re →
      ‖((projectPacketEvaluation (A.test i) (hsec i) (E i)).background sign j l).jet word z‖ ≤ K := by
  obtain ⟨K, hK⟩ := B.background_jets
  refine ⟨K, ?_⟩
  intro i sign j l word hword z hz hready
  have hword' : embedZeroSectionWord n k word ∈ W.derivatives :=
    embedWord_mem_of_pullback W hword
  have hz' : z ∈ ((A.test i).geometry.room sign j).belowSide := by
    exact hz
  have hready' : B.threshold.Ready (A.test i).path z.re := by
    exact hready
  have hbound := hK i sign j l (embedZeroSectionWord n k word) hword' z hz' hready'
  rw [projectPacketEvaluation_background_jet (hsec i) (E i)]
  exact hbound

end Hilbert16.OrdinaryProducers
