import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.GrowthLabels
/-! # Common numerical comparisons for growth and label coverage -/

namespace Hilbert16.Blueprint

/-- A single threshold enforces the geometric estimates and covers each
main label used by the smaller finite demand, in its actual region.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–109,288–304. -/
theorem PacketMainGrowthCoverage.growthWindow {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R L : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (h : PacketMainGrowthCoverage A E L)
    (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    ∃ U : RateThreshold m, (∀ e ∈ U.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ i u, (A.test i).InWindow U u → H.Ready (A.test i).path u) ∧
      (L.derivatives.Nonempty →
        ∀ i sign (j : Fin m) (α : Space j.val), ∀ z ∈ (A.test i).mainRegion L U sign j α,
          z ∈ (E i).domain sign ⟨j.castSucc, α⟩) := by
  obtain ⟨D, hD, cover⟩ := h
  refine ⟨⟨H.comparisons ++ D.comparisons⟩, ?_, ?_, ?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (hH e) (hD e)
  · exact fun _ _ ht e he => ht.2 e (List.mem_append_left _ he)
  · intro words i sign j α z hz
    exact cover words i sign j α z ⟨⟨hz.1.1, hz.1.2.1,
      fun e he => hz.1.2.2 e (List.mem_append_right _ he)⟩, hz.2⟩

end Hilbert16.Blueprint
