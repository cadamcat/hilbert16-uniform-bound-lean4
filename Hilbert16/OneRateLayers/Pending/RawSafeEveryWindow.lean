import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- Source: `07-regular.tex:528–531; 04-calculus.tex:64–66`.

Choose u=a. Membership in the closed window follows from R.safeIntervalLength_positive; a window after the common
start begins after the path start (`AngularGeometry.path_start`); apply the all-column hypothesis using readiness at a. This is the one-rate upgrade to the window contract.
Constants: same original family, paths and comparison expressions. -/
theorem rawSafe_exists_of_every {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (T.test i)}
    {H : RateThreshold m} {K' : ℝ}
    (h : ∀ i u, (T.test i).path.start < u → H.Ready (T.test i).path u →
      RawSafeColumn (E i) H K' u) :
    ∀ i a, (T.test i).geometry.commonStart < a →
      (∀ u ∈ Set.Icc a (a + R.safeIntervalLength), H.Ready (T.test i).path u) →
      ∃ u ∈ Set.Icc a (a + R.safeIntervalLength), RawSafeColumn (E i) H K' u := by
  intro i a hstart hready
  have ha : a ∈ Set.Icc a (a + R.safeIntervalLength) := by
    exact ⟨le_rfl, le_add_of_nonneg_right R.safeIntervalLength_positive.le⟩
  exact ⟨a, ha, h i a ((T.test i).geometry.path_start.trans_lt hstart) (hready a ha)⟩

end Hilbert16.OneRateLayers
