import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Pending.BoundsTransfer
/-!
# Label growth for agreeing evaluations

Label growth reads only the raw and background-raw jets, the rooms, the scales
and the threshold of a family. It therefore passes between two agreeing
evaluations on two weakenings of the same base tests.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Label growth passes to an agreeing evaluation on another weakening whose window lies in the
first one. Source: 03-separation.tex:91–112,149–172; 04-calculus.tex:95–109,288–304. -/
theorem PacketLabelGrowth.transferAgreement {Q : PacketCore Tag F n b}
    {S W O : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b O ι)
    (hS : S.Refines O) (hW : W.Refines O)
    (htS : S.taylorOrder = O.taylorOrder) (htW : W.taylorOrder = O.taylorOrder)
    (hB : W.backstep = S.backstep)
    (E₁ : ∀ i, PacketEvaluation Q ((A.test i).weaken hS))
    (E₂ : ∀ i, PacketEvaluation Q ((A.test i).weaken hW))
    (hagree : ∀ i, EvaluationAgreement (E₁ i) (E₂ i))
    {L : PacketRequest m n k b} {K : ℝ}
    (hG : PacketLabelGrowth (A.weaken hS htS) E₁ L K) :
    PacketLabelGrowth (A.weaken hW htW) E₂ L K := by
  obtain ⟨H, hH, hG⟩ := hG
  have hwin : ∀ i u, ((A.weaken hW htW).test i).InWindow H u →
      ((A.weaken hS htS).test i).InWindow H u :=
    fun i _ hw => ⟨(sub_le_sub_left hB.le (A.test i).workingAnchor).trans hw.1, hw.2⟩
  have main (i : ι) {sign : Bool} {α : PacketLabel m} {z : ℂ}
      (hd : ((A.weaken hW htW).test i).MainDemandAt L sign α z) :
      ((A.weaken hS htS).test i).MainDemandAt L sign α z := by
    rcases hd with ⟨j, p, ha, hl, hz⟩ | ⟨v, hv, hb, hs, hl, ho, hz⟩
    · exact Or.inl ⟨j, p, ha, hl, (A.test i).ownerRegion_weaken_mono hW hS hB.le _ _ _ hz⟩
    · exact Or.inr ⟨v, hv, hb, hs, hl, ho, (A.test i).ownerRegion_weaken_mono hW hS hB.le _ _ _ hz⟩
  have background (i : ι) {l : Fin m} {sign : Bool} {α : PacketLabel m} {z : ℂ}
      (hd : ((A.weaken hW htW).test i).BackgroundDemandAt L l sign α z) :
      ((A.weaken hS htS).test i).BackgroundDemandAt L l sign α z := by
    obtain ⟨v, hv, hs, hb, hl, ho, hz⟩ := hd
    exact ⟨v, hv, hs, hb, hl, ho, (A.test i).ownerRegion_weaken_mono hW hS hB.le _ _ _ hz⟩
  refine ⟨H, hH, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i sign j α word hw z hz
    rw [(hagree i).raw_jet]
    exact hG.raw_growth i sign j α word hw z
      ⟨⟨(A.test i).ownerRegion_weaken_mono hW hS hB.le _ _ _ hz.1.1, hwin i _ hz.1.2⟩, main i hz.2⟩
  · intro i sign j α word hw z hz hd
    rw [(hagree i).raw_jet]
    exact hG.side_growth i sign j α word hw z
      ⟨(A.test i).weaken_fringe_mono hW hS hB.le hz.1, hwin i _ hz.2⟩ (main i hd)
  · intro i sign j α l hα word hw z hz hr hd
    rw [(hagree i).backgroundRaw_jet]
    exact hG.background_raw_growth i sign j α l hα word hw z
      ((A.test i).ownerRegion_weaken_mono hW hS hB.le sign j .band hz)
      (hwin i _ hr) (background i hd)
  · intro i sign j α l hα word hw z hz hr hd
    rw [(hagree i).backgroundRaw_jet]
    exact hG.background_raw_side i sign j α l hα word hw z
      ((A.test i).ownerRegion_weaken_mono hW hS hB.le sign j .fringe hz)
      (hwin i _ hr) (background i hd)

#print axioms PacketLabelGrowth.transferAgreement

end Hilbert16.PacketCalculus
