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
/-! # Growth transport along the ordinary zero section -/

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

/- Source: 03-separation.tex:115–118,149–172; 04-calculus.tex:108–122.
Apply the corresponding UniformPacketBounds field at the embedded derivative
word and translate the projected jet by SectionGrowthJets. Path and geometry
are definitionally unchanged. Use the supported belowSide or fringe region;
keep B.constant, B.threshold, and every requested label unchanged. -/
/-- Section projection preserves the supported growth estimate.
Source: 03-separation.tex:115–118,149–172; 04-calculus.tex:108–122. -/
theorem projectUniform_background_raw_growth
    (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (l : Fin m)
    (hback : RequestedBackgroundLabel (pullbackPacketRequest W) sign j α l)
    {word : List (ComplexDerivativeSlot (n + k))}
    (hw : word ∈ (pullbackPacketRequest W).derivatives) {z : ℂ}
    (hz : z ∈ ((projectPacketTest (A.test i) (hsec i)).geometry.room sign j).belowSide)
    (hwin : (projectPacketTest (A.test i) (hsec i)).InWindow B.threshold z.re)
    (hdem : (projectPacketTest (A.test i) (hsec i)).BackgroundDemandAt (pullbackPacketRequest W)
      l sign ⟨j.castSucc, α⟩ z) :
    logPlusNorm
        (((projectPacketEvaluation (A.test i) (hsec i) (E i)).backgroundRaw l sign
            ⟨j.castSucc, α⟩).jet word z) ≤
      B.constant *
          (((projectPacketTest (A.test i) (hsec i)).geometry.determination sign j).scale j z).re +
        B.constant * (projectPacketTest (A.test i) (hsec i)).path.enteringExceptional j := by
  have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
  have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
  have hz' : z ∈ ((A.test i).geometry.room sign j).belowSide := by
    simpa [hgeom] using hz
  have hback' : RequestedBackgroundLabel W sign j α l :=
    requestedBackground_of_pullback W hback
  have hold := B.background_raw_growth i sign j α l hback'
    (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw) z hz' hwin hdem
  have hjet := projectPacketEvaluation_backgroundRaw_jet (hsec i) (E i) l sign
    ⟨j.castSucc, α⟩ word z
  rw [hjet]
  exact hold

end Hilbert16.OrdinaryProducers
