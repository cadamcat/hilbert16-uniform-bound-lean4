import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.BoundsTransport
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
/-! # Numerical factor transport at every loss modulus -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Bounded ordinary raw jets contribute one fixed additive constant, while
backgrounds and normalizations retain their values. The same coefficient
transports every loss modulus and preserves the current join weight.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–429,623–652. -/
theorem factorTransport (P : RealPacketField Tag F n b) (I : Input n b)
    {ι : Type} {R O : PacketRequest m n k b} (hPO : (I.prepare R).Refines O)
    (A : ControlledPacketTests F b O ι) (E : ∀ i, PacketEvaluation P.core (A.test i))
    (B : DifferentiatedPacketBounds A E)
    (B' : DifferentiatedPacketBounds (I.overlayFamily hPO A)
      (fun i => I.overlayEvaluation P hPO (E i)))
    (hnorm : ∀ i sign r (hr : r ∈ (R.overlay O).normalizations),
      (B'.normalization i sign r hr).jet = (B.normalization i sign r hr).jet) :
    CrossFactorTransport B B' := by
  let S := R.overlay O
  let c0 := I.growthConst S
  have hc0 : 0 ≤ c0 := I.growthConst_nonneg S
  have hSO : S.Refines O := PacketRequest.overlay_refines_right ((I.refines R).trans hPO)
  have hreq {s : Bool} {l : Fin m} {α : Space l.val} {node : Fin m}
      (h : RequestedBackgroundLabel S s l α node) : RequestedBackgroundLabel O s l α node :=
    RequestedBackgroundLabel.mono hSO h
  have hraw (i : ι) (s : Bool) (α : PacketLabel m) (word)
      (hw : word ∈ S.derivatives) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((A.test i).geometry.room sign j).domain) :
      logPlusNorm (((I.overlayEvaluation P hPO (E i)).raw s α).jet word z) ≤ c0 :=
    I.raw_log_le P hPO (E i) S s α word hw sign j z hz
  unfold CrossFactorTransport NumericalCrossFactorTransport
  refine ⟨1, c0, zero_le_one, hc0, ?_, ?_⟩
  · intro eta c etaS cS heta hc hetaS hcS i sign j z cost hz hscales hfac
    simp only [one_mul]
    obtain ⟨hr, hbr, hb, hn⟩ := hfac
    have hsc := hscales sign j j le_rfl hz
    have hscale0 : 0 ≤ etaS * cost + cS := by
      have := abs_nonneg (((A.test i).geometry.determination sign j).scale j z).re
      have := logPlusNorm_nonnegative (((A.test i).geometry.determination sign j).scale j z)
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s α hα word hw hdom
      have hold : z ∈ (E i).lossDomain s α :=
        PacketEvaluation.lossDomain_mono (E i) (I.overlayEvaluation P hPO (E i))
          (fun j => (A.test i).ownerRegion_weaken_subset hSO s j .band) (fun _ hx => hx.1) hdom
      have hbase := hr s α (RequestBoundsRestriction.mainLossDemandAt_refines hSO
        ((A.test i).ownerRegion_weaken_subset hSO) hα) word (hSO.2.2.1 hw) hold
      have hbase0 : 0 ≤ eta * cost + c := (logPlusNorm_nonnegative _).trans hbase
      exact (hraw i s α word hw sign j z hz).trans (by nlinarith)
    · intro s l α node hl word hw demand hdom
      exact (hbr s l α node (hreq hl) word (hSO.2.2.1 hw)
        (RequestBoundsRestriction.backgroundDemandAt_refines hSO ((A.test i).ownerRegion_weaken_subset hSO) demand) hdom).trans (by nlinarith)
    · intro node word hw
      exact (hb node word (hSO.2.2.1 hw)).trans (by nlinarith)
    · intro r hr hband word hw
      rw [hnorm i sign r hr]
      exact (hn r hr hband word (hSO.2.2.1 hw)).trans (by nlinarith)
  · intro eta c heta hc w i sign j z hfac
    simp only [one_mul]
    obtain ⟨hcur, hlater, hj⟩ := hfac
    have room (s : Bool) (l : Fin m) :
        ((I.overlayFamily hPO A).test i).geometry.room s l = (A.test i).geometry.room s l :=
      (A.test i).weaken_room_of_backstep hSO rfl s l
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hband word hw hz
      rw [room] at hz
      rw [hnorm i sign r hr]
      exact (hcur r hr hband word (hSO.2.2.1 hw) hz).trans (by dsimp only [Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken, AngularGeometry.restrictStart_determination]; linarith)
    · intro r hr hband word hw hz
      rw [room] at hz
      rw [hnorm i sign r hr]
      exact (hlater r hr hband word (hSO.2.2.1 hw) hz).trans (by dsimp only [Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken, AngularGeometry.restrictStart_determination]; linarith)
    · intro s l α hjl hα word hw hz hd
      rw [room] at hz
      have hs := hj.2.2.2 s l l hjl le_rfl hz
      have hV : 0 ≤ eta * (A.test i).path.joinCost j z.re + c := by
        have := abs_nonneg (((A.test i).geometry.determination s l).scale l z).re
        have := logPlusNorm_nonnegative (((A.test i).geometry.determination s l).scale l z)
        linarith
      exact (hraw i s ⟨l.castSucc, α⟩ word hw s l z hz).trans (by dsimp only [Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken, AngularGeometry.restrictStart_determination]; linarith)
    · intro s l α node hjl hl word hw hz demand hd
      rw [room] at hz
      exact (hj.2.1 s l α node hjl (hreq hl) word (hSO.2.2.1 hw) hz
        (RequestBoundsRestriction.backgroundDemandAt_refines hSO ((A.test i).ownerRegion_weaken_subset hSO) demand) hd).trans (by dsimp only [Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken, AngularGeometry.restrictStart_determination]; linarith)
    · intro s l node hjl word hw hz
      rw [room] at hz
      exact (hj.2.2.1 s l node hjl word (hSO.2.2.1 hw) hz).trans (by dsimp only [Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken, AngularGeometry.restrictStart_determination]; linarith)
    · intro s l l' hjl hll hz
      rw [room] at hz
      exact (hj.2.2.2 s l l' hjl hll hz).trans (by dsimp only [Input.overlayFamily, ControlledPacketTests.weaken, PacketTest.weaken, AngularGeometry.restrictStart_determination]; linarith)

end Hilbert16.OrdinaryPacketPackages.FunctionSource
