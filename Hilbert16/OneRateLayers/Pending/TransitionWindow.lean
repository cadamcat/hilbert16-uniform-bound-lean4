import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.Pending.ChartSeedWindow
import Hilbert16.OneRateLayers.Pending.EventuallyAnd
/-! # Evaluation of a transition on its admitted fringe -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The parent is used below its side at the fringe point itself.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,141–158. -/
theorem transition_parent_domain {T : PacketTest F n b R}
    (seed E : PacketEvaluation C T) (same : E.domain = seed.domain) (t : TransitionRequest m)
    (label : (t.sign, ⟨t.band.castSucc, t.prefixValues⟩) ∈ R.labels)
    (H : RateThreshold m) (cover : ∀ z : ℂ, T.InWindow H z.re →
      T.CoverAt seed.domain seed.backgroundRawDomain z) :
    T.admittedRegion H t.sign t.band .fringe ⊆ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ := by
  rw [same]
  intro z hz
  exact (cover z hz.2).1 _ _ (Or.inl ⟨t.band, t.prefixValues, rfl, label,
    BandRoom.fringe_subset_belowSide _ hz.1⟩)

/-- The selected child is read at its occurrence on the preceding fringe.
This also covers ordinary terminal coefficients.
Source: 03-separation.tex:132–147 and 04-calculus.tex:95–109,141–158,291–306. -/
theorem transition_child_domain {T : PacketTest F n b R}
    (seed E : PacketEvaluation C T) (same : E.domain = seed.domain) (t : TransitionRequest m)
    (c : ℝ) (use : PacketDomainUse.mk t.sign (PacketLabel.child t.band t.prefixValues c)
      none t.band .fringe ∈ R.domainUses)
    (H : RateThreshold m) (cover : ∀ z : ℂ, T.InWindow H z.re →
      T.CoverAt seed.domain seed.backgroundRawDomain z) :
    T.admittedRegion H t.sign t.band .fringe ⊆
      E.domain t.sign (PacketLabel.child t.band t.prefixValues c) := by
  rw [same]
  intro z hz
  exact (cover z hz.2).1 _ _ (Or.inr ⟨_, use, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz.1⟩)

/-- For a vanishing transition only the comparison list of the chosen
representatives is needed.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,141–158. -/
theorem eventuallyInThreshold_of_coverage {T : ControlledPacketTests F b R ι}
    {seed : ∀ i, PacketEvaluation C (T.test i)} (window : PacketFamilyCoverage T seed)
    {P : ℝ → RateThreshold m → Prop}
    (h : ∀ K H, 0 ≤ K → (∀ i (z : ℂ), (T.test i).InWindow H z.re →
      (T.test i).CoverAt (seed i).domain (seed i).backgroundRawDomain z) → P K H) :
    EventuallyInThreshold T P := by
  obtain ⟨H₀, expr, cover⟩ := window
  refine ⟨0, H₀, expr, fun K H hK keep => h K H hK ?_⟩
  intro i z time
  exact cover i z ⟨time.1, fun e he => time.2 e (keep e he)⟩

end Hilbert16.OneRateLayers
