import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ScheduledFringeLarge
import Hilbert16.CleanRoom.Calculus.ScheduledFringeMass
import Hilbert16.CleanRoom.Calculus.ScheduledFringeModerate
import Hilbert16.CleanRoom.Calculus.ScheduledFringePhase
import Hilbert16.CleanRoom.Calculus.Targets
/-! # A common logarithmic loss for earlier cutoff nodes

The moderate case uses the differentiated real mass. In the
large case the leading child alone already supplies the required
margin. The resulting loss is independent of the phase margin.
Source: `03-separation.tex:959–1004`, `04-calculus.tex:455–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {j q : Fin m}

theorem fringeLog (B : DifferentiatedPacketBounds A E) (rates : CommonFar A A.threshold)
    (next : j.val + 1 = q.val) :
    ∃ (L : ℝ) (H : RateThreshold m), CommonFar A H ∧ ∀ i s (z : ℂ) M, H.Ready (A.test i).path z.re →
      let T := A.test i
      FringePhase T.geometry s j q z.re M → 1026 ≤ M →
      (T.geometry.room s j).good z.re ≤ signedHeight s z →
      signedHeight s z ≤ (T.geometry.room s j).good z.re + 256 / T.path.rate j z.re ^ 2 →
      ∀ r, r < q → r ∉ Set.range F.freeNode → (∀ l, l < q → F.coefficient r l = 0) →
        T.path.referenceLog j z.re - L ≤ ((T.geometry.determination s q).logarithm r z).re := by
  obtain ⟨K, pos, H, ch, mass⟩ := fringeMass B rates next
  obtain ⟨J, cj, moderate⟩ := fringeModerate A pos
  obtain ⟨N, cn, large⟩ := fringeLarge A j q
  refine ⟨K + (R.taylorOrder + 3 : ℝ) * A.commonBound, ⟨H.comparisons ++ J.comparisons ++ N.comparisons⟩,
    (ch.append cj).append cn, ?_⟩
  intro i s z M ready T phase big low width r before dep clean
  obtain ⟨r₀, rn⟩ := (RateThreshold.ready_append _ N).mp ready
  obtain ⟨rh, rj⟩ := (RateThreshold.ready_append H J).mp r₀
  rcases le_total (T.path.referenceLog r z.re) (T.path.referenceLog j z.re ^ 4) with small | huge
  · have le : r ≤ j := Fin.le_def.mpr (by have := Fin.lt_def.mp before; omega)
    rw [sub_add_eq_sub_sub]
    have leq := moderate i z.re phase.past rj j r le small
    exact (sub_le_sub leq le_rfl).trans (mass i s z M rh phase low width r dep clean)
  refine le_trans ?_ (large i s z M rn phase big low width r dep clean huge)
  linarith [A.commonBound_positive]

#print axioms fringeLog

end Hilbert16.CleanRoom.Route
