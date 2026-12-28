import Hilbert16.Blueprint.FlagCalculus.AngularSampleHeights
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Real far starts expressed by existing rate comparisons -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The last free clock converts a fixed real far start to a numerical rate
threshold. Its speed expression is already among the family's comparisons,
and the threshold is chosen before any sample.
Source: 02-flags.tex:288–294; 03-separation.tex:91–105; 04-calculus.tex:702–711. -/
theorem far_start_threshold {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (first : Fin m) (start : ℝ) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ (i : ι) (u : ℝ), (A.test i).workingAnchor ≤ u →
        H.Ready (A.test i).path u → start ≤ u := by
  let last : Fin m := ⟨m - 1, by have h := first.isLt; omega⟩
  let H : RateThreshold m := ⟨[(.speed last, Real.exp start)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    have heq : e = (.speed last, Real.exp start) := by simpa only [H, List.mem_singleton] using he
    subst e
    obtain ⟨t, ht, he⟩ := A.speed_comparisons last
    exact ⟨t, ht, he.symm⟩
  · intro i u hanchor hready
    have hlast : last = (A.test i).path.smallestNode := by
      apply Fin.ext
      have h := (A.test i).path.smallest_last
      dsimp only [last]
      omega
    have hpath : (A.test i).path.start < u :=
      (A.test i).path.anchor_after_start.trans_le
        ((A.test i).working_anchor_after_tuning.trans hanchor)
    have hspeed : Real.exp start ≤ (A.test i).path.rate last u :=
      hready (.speed last, Real.exp start) (by simp [H])
    rw [hlast, (A.test i).path.smallest_rate_eq_exp hpath] at hspeed
    exact Real.exp_le_exp.mp hspeed

end Hilbert16.InversePackets.DatumEstimates
