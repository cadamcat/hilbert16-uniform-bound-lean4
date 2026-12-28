import Hilbert16.AdditiveA.Pending.PrefixLaterJets.JetsOfBall
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.PacketDesign.DerivativeCore
/-! # Transfer of fringe jet bounds along local equality -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- If, beyond one threshold of the family, a function agrees with `g` near every test input of the fringe of a
band, the fringe jet bounds of `g` hold for it. Source: `07-regular.tex:478–509`. -/
theorem fringeJets_of_eventuallyEq {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (sign : Bool) (j : Fin m) (B : ℝ) (f g : ComplexSpace (n + k) → ℂ)
    (heq : EventuallyInThreshold T fun _ H =>
      ∀ i z, z ∈ ((T.test i).geometry.room sign j).fringe → H.Ready (T.test i).path z.re →
        f =ᶠ[nhds ((T.test i).input z)] g)
    (hg : EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ R.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room sign j).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word' g ((T.test i).input z)‖ ≤
        K * Real.exp (-B * (((T.test i).geometry.determination sign j).scale j z).re)) :
    EventuallyInThreshold T fun K H =>
      ∀ i word', word' ∈ R.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room sign j).fringe → H.Ready (T.test i).path z.re →
      ‖complexIndependentJet word' f ((T.test i).input z)‖ ≤
        K * Real.exp (-B * (((T.test i).geometry.determination sign j).scale j z).re) := by
  obtain ⟨K₀, H₀, hH₀, h⟩ := eventuallyInThreshold_and_local heq hg
  refine ⟨K₀, H₀, hH₀, fun K H hK hH i word' hw z hz hr => ?_⟩
  obtain ⟨h1, h2⟩ := h K H hK hH
  rw [(complexIndependentJet_eventuallyEq (h1 i z hz hr) word').eq_of_nhds]
  exact h2 i word' hw z hz hr

end Hilbert16.AdditiveA
