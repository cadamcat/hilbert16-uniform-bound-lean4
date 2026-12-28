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
Reuse the four old safe-column field transports. In growth and
background_growth, the transported membership is belowSide; entering and
background_entering retain their original collar/domain/window hypotheses.
Translate each jet using SectionGrowthJets and the embedded derivative word. -/
/-- Section projection preserves the supported growth estimate.
Source: 03-separation.tex:115–118,149–172; 04-calculus.tex:108–122. -/
theorem projectSafeColumn (i : ι) (u : ℝ)
    (S : SafeColumn (E i) B.threshold B.constant u) :
    SafeColumn (projectPacketEvaluation (A.test i) (hsec i) (E i))
      B.threshold B.constant u := by
  refine ⟨?growth, ?entering, ?background_growth, ?background_entering⟩
  · intro sign j α word hw z hz hre hwin hdem
    have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
    have hz' : z ∈ ((A.test i).geometry.room sign j).belowSide := by
      simpa [hgeom] using hz
    have hold := S.growth sign j α (embedZeroSectionWord n k word)
      (embedWord_mem_of_pullback W hw) z hz' hre hwin hdem
    have hjet := projectPacketEvaluation_raw_jet (hsec i) (E i) sign ⟨j.castSucc, α⟩ word z
    rw [hjet, hgeom]
    exact hold
  · intro sign j hj α hscale word hw z hcollar hdom hwin hdem hwindow
    have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
    have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
    have hwindowConst :
        (pullbackPacketRequest W).collarWindowConstant = W.collarWindowConstant := rfl
    have hscale' :
        (A.test i).path.scale j u /
            Real.rpow ((A.test i).path.referenceLog j u)
              ((A.test i).geometry.sidePower + 3) <
          (A.test i).path.enteringExceptional j := by
      simpa [hpath, hgeom] using hscale
    have hcollar' : z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar := by
      simpa [hgeom] using hcollar
    have hdom' : z ∈ ((A.test i).geometry.room sign j).domain := by
      simpa [hgeom] using hdom
    have hwindow' :
        |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
            (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          W.collarWindowConstant *
            Real.log (2 + (A.test i).path.enteringExceptional j) := by
      simpa [hpath, hwindowConst] using hwindow
    have hold := S.entering sign j hj α hscale' (embedZeroSectionWord n k word)
      (embedWord_mem_of_pullback W hw) z hcollar' hdom' hwin hdem hwindow'
    have hjet := projectPacketEvaluation_raw_jet (hsec i) (E i) sign ⟨j.castSucc, α⟩ word z
    rw [hjet, hgeom]
    exact hold
  · intro sign j α l hback word hw z hz hre hwin hdem
    have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
    have hz' : z ∈ ((A.test i).geometry.room sign j).belowSide := by
      simpa [hgeom] using hz
    have hold := S.background_growth sign j α l
      (requestedBackground_of_pullback W hback)
      (embedZeroSectionWord n k word) (embedWord_mem_of_pullback W hw) z hz' hre hwin hdem
    have hjet :=
      projectPacketEvaluation_backgroundRaw_jet (hsec i) (E i) l sign
        ⟨j.castSucc, α⟩ word z
    rw [hjet, hgeom]
    exact hold
  · intro sign j hj α l hback hscale word hw z hcollar hdom hwin hdem hwindow
    have hgeom : (projectPacketTest (A.test i) (hsec i)).geometry = (A.test i).geometry := rfl
    have hpath : (projectPacketTest (A.test i) (hsec i)).path = (A.test i).path := rfl
    have hwindowConst :
        (pullbackPacketRequest W).collarWindowConstant = W.collarWindowConstant := rfl
    have hscale' :
        (A.test i).path.scale j u /
            Real.rpow ((A.test i).path.referenceLog j u)
              ((A.test i).geometry.sidePower + 3) <
          (A.test i).path.enteringExceptional j := by
      simpa [hpath, hgeom] using hscale
    have hcollar' : z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar := by
      simpa [hgeom] using hcollar
    have hdom' : z ∈ ((A.test i).geometry.room sign j).domain := by
      simpa [hgeom] using hdom
    have hwindow' :
        |(A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ z.re -
            (A.test i).path.referenceLog ⟨j.val - 1, by omega⟩ u| ≤
          W.collarWindowConstant *
            Real.log (2 + (A.test i).path.enteringExceptional j) := by
      simpa [hpath, hwindowConst] using hwindow
    have hold := S.background_entering sign j hj α l
      (requestedBackground_of_pullback W hback) hscale' (embedZeroSectionWord n k word)
      (embedWord_mem_of_pullback W hw) z hcollar' hdom' hwin hdem hwindow'
    have hjet :=
      projectPacketEvaluation_backgroundRaw_jet (hsec i) (E i) l sign
        ⟨j.castSucc, α⟩ word z
    rw [hjet, hgeom]
    exact hold

end Hilbert16.OrdinaryProducers
