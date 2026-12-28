import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Numerical losses on a fixed family of raw sources -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- The five cutoff losses at one numerical level, with sources and normalizations
fixed before that level. Source: `03-separation.tex:174–205`; `04-calculus.tex:455–489`. -/
structure NumericalRawSourceLossBounds {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) (E : ∀ i, PacketEvaluation C (T.test i))
    (H₀ : RateThreshold m)
    (sources : ∀ i sign (j : Fin m) (α : Space j.val), R.RequestedMainLabel sign ⟨j.castSucc, α⟩ →
      ∀ word ∈ R.derivatives, ∀ direction,
        SourceDecomposition (E i) sign j (.raw sign ⟨j.castSucc, α⟩) word direction H₀)
    (norm : ∀ i sign r, r ∈ R.normalizations →
      FormulaEvaluation (E i) (PacketFormula.normalization sign r.band r.exponent)
        ((T.test i).geometry.room sign r.band).domain)
    (epsilon K : ℝ) (H : RateThreshold m) : Prop where
  cost_large : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
      1 ≤ epsilon * ((sources i sign j α hα word hw direction).source q).cost z
  raw_loss : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
    ∀ sign' α', R.RequestedMainLabel sign' α' → ∀ word' ∈ R.derivatives, z ∈ (E i).lossDomain sign' α' →
      logPlusNorm (((E i).raw sign' α').jet word' z) ≤
        epsilon * ((sources i sign j α hα word hw direction).source q).cost z + K
  rule_loss : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
    ∀ c r hr hd hl cos hc,
      ((sources i sign j α hα word hw direction).source q).mechanism =
        SourceMechanism.cutoff c r hr hd hl cos hc →
      ∀ word' ∈ R.derivatives, logPlusNorm (((E i).cutoff c).jet word' z) ≤
        epsilon * ((sources i sign j α hα word hw direction).source q).cost z + K
  normalization_loss : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
    ∀ r (hr : r ∈ R.normalizations), r.band = j → ∀ word' ∈ R.derivatives,
      logPlusNorm ((norm i sign r hr).jet word' z) ≤
        epsilon * ((sources i sign j α hα word hw direction).source q).cost z + K
  /-- At the raw sources every current scale of a band room containing the point has real part and logarithmic size
  within the loss of the source's cost, up to the constant `K`. Source: `04-calculus.tex:455–489`. -/
  scale_loss : ∀ i sign j α hα word hw direction q z,
    z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
    ((sources i sign j α hα word hw direction).source q).value z ≠ 0 →
    ∀ sign' (j' l : Fin m), j' ≤ l → z ∈ ((T.test i).geometry.room sign' j').domain →
      |(((T.test i).geometry.determination sign' j').scale l z).re| +
          logPlusNorm (((T.test i).geometry.determination sign' j').scale l z) ≤
        epsilon * ((sources i sign j α hα word hw direction).source q).cost z + K

end Hilbert16.OneRateLayers
