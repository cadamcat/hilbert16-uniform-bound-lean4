import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CutClockThresholds
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.JoinDecay
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.LaterGrowth
/-!
# Small entering losses at every old collar

The entering exceptional loss is bounded by a common reference-logarithm
multiple beyond the working anchor. The actual join cost absorbs that
multiple at one finite threshold common to all bands and family members.
Source: 03-separation.tex:1080–1114,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- After one allowed threshold, every next entering exceptional loss is
smaller than the prescribed fraction of the original collar's join cost.
The threshold is chosen before all bands, members, signs and points. -/
theorem probe_entering_exceptional_small_on_collar
    (A : ControlledPacketTests F b R ι)
    (offset : ℝ) (anchor : ∀ i, (A.test i).workingAnchor ≤ (A.test i).path.anchor + offset)
    (clock : ∃ t ∈ A.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (η : ℝ) (hη : 0 < η) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign p (hp : p.val + 1 < m) z,
        z ∈ ((A.test i).geometry.room sign p).collar →
        H.Ready (A.test i).path z.re →
        (A.test i).path.enteringExceptional ⟨p.val + 1, hp⟩ ≤
          η * (A.test i).path.joinCost p z.re := by
  let D : ℝ := A.commonBound ^ 2 + A.commonBound + (A.polylogBound : ℝ) + 2
  have hcommon : 0 < A.commonBound := A.commonBound_positive
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨H₀, hH₀, hdecay⟩ := probe_join_weighted_exponential_decay A
    η hη D hD 1 zero_le_one 1 zero_lt_one
  obtain ⟨H₁, hH₁, hanchor⟩ := probe_cut_clock_threshold A offset 0 anchor clock
  let H : RateThreshold m := ⟨H₀.comparisons ++ H₁.comparisons⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (hH₀ e) (hH₁ e)
  · intro i sign p hp z hz hr
    have hsmall := hdecay i sign p z hz.1
      (fun e he => hr e (List.mem_append_left _ he))
    rw [one_mul] at hsmall
    have hcost : D * (A.test i).path.referenceLog p z.re ≤
        η * (A.test i).path.joinCost p z.re := by
      have h := Real.exp_le_one_iff.mp hsmall
      linarith
    have htime := hanchor i z.re (fun e he => hr e (List.mem_append_right _ he))
    have hDentry := probe_entering_exceptional_bound A i sign p hp z
      (probe_collar_subset_fringe (A.test i).geometry sign p hz) (by simpa using htime)
    exact hDentry.trans hcost

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
