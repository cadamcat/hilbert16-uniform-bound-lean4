import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.BoundedCutHeights
/-!
# The original anchor clock places targets beyond bounded cuts

A permitted numerical clock threshold pays the fixed working-anchor
offset and the bounded cut allowance. Central height fractions then
hold on all ready targets without a separate placement condition.
Source: 03-separation.tex:91–112,807–817,1380–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Raising the original clock places every ready point beyond the
specified common offset from its member's working anchor. -/
theorem probe_cut_clock_threshold (A : ControlledPacketTests F b R ι) (offset L : ℝ)
    (hanchor : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + offset)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i u, H.Ready (A.test i).path u → (A.test i).workingAnchor + L ≤ u := by
  let H : RateThreshold m := ⟨[(RateExpression.sinceAnchor, offset + L)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    have heq : e = (RateExpression.sinceAnchor, offset + L) := List.mem_singleton.mp he
    subst e
    obtain ⟨t, ht, hclock⟩ := clock
    exact ⟨t, ht, hclock.symm⟩
  · intro i u hu
    have h := hu (RateExpression.sinceAnchor, offset + L) (by simp [H])
    change offset + L ≤ u - (A.test i).path.anchor at h
    linarith [hanchor i]

/-- The actual reference gap and central height comparison hold at every
ready target after one allowed threshold is chosen. -/
theorem probe_central_cut_height_threshold (B : CoupledProxyFamily G)
    (ratios : CoupledSourceRatios G B) (left : ι → ℝ)
    (hnonempty : ∀ i, (leftProxyHeights B i (left i)).Nonempty)
    (L : ℝ) (gap : ∀ i u, (A.test i).workingAnchor + L ≤ u → left i < u ∧
      4 * (A.test i).path.referenceLog p (left i) ≤ (A.test i).path.referenceLog p u)
    (offset : ℝ) (hanchor : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + offset)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, z ∈ centralCoupledTargets B i → H.Ready (A.test i).path z.re →
        left i < z.re ∧ sSup (leftProxyHeights B i (left i)) ≤ ρ * B.x i z := by
  obtain ⟨H₀, hexpr₀, hfrac⟩ := probe_bounded_cut_height_fraction B ratios left hnonempty ρ hρ
  obtain ⟨H₁, hexpr₁, hplace⟩ := probe_cut_clock_threshold A offset L hanchor clock
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hexpr₀ e he
    · exact hexpr₁ e he
  · intro i z hz hr
    have h₀ : H₀.Ready (A.test i).path z.re := fun e he => hr e (List.mem_append_left _ he)
    have h₁ : H₁.Ready (A.test i).path z.re := fun e he => hr e (List.mem_append_right _ he)
    have hg := gap i z.re (hplace i z.re h₁)
    exact ⟨hg.1, hfrac i z hz h₀ hg.2⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
