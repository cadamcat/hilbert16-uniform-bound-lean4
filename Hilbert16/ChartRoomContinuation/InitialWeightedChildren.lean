import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogThresholds
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonTails
import Hilbert16.Separation.CutoffLeading
/-! # Uniform bounds on the child contributions of the original path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths
open Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison

/-- The original controlled family has one numerical threshold and one
weighted child bound on all its late columns. The real background
derivatives are controlled by the original root band.
Source: `02-flags.tex:735–760`, `03-separation.tex:91–112`, `04-calculus.tex:795–812`. -/
theorem initialWeightedChildren_exists
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) :
    ∃ (K : ℝ) (threshold : RateThreshold m), 0 ≤ K ∧ familyGate A threshold ∧
      ∀ q u, (A.test q).geometry.commonStart < u → threshold.Ready (A.test q).path u →
        (∀ l, 1 ≤ (A.test q).path.rate l u) ∧
        ∀ i, i ∉ range F.freeNode →
          ∑ l, |F.coefficient i l| *
            (Real.exp ((A.test q).path.referenceLog l u) * (A.test q).path.rate l u) ≤
              K * (A.test q).path.rate i u := by
  by_cases members : Nonempty ι
  · obtain ⟨index⟩ := members
    let K := ∑ i, ulog_Kd F i
    let threshold := ulog_threshold F A.commonBound
    have nonnegative : 0 ≤ K := Finset.sum_nonneg fun i _ => ulog_Kd_nonneg F i
    have gate : familyGate A threshold :=
      ulog_familyGate (A.reindex (fun _ : ℕ => index)) A.commonBound
    refine ⟨K, threshold, nonnegative, gate, fun q u late ready => ⟨ulog_ready_rate ready, ?_⟩⟩
    intro i dependent
    let T := A.test q
    have background (l : Fin m) (v : ℝ) (hv : T.geometry.commonStart < v) :
        |deriv (fun s => T.path.referenceBackground s l) v| ≤ A.commonBound := by
      have smooth : Smooth (fun s => T.path.referenceBackground s l) := fun order =>
        (contDiff_pi.mp T.path.referenceBackground_smooth l).of_le (by exact_mod_cast le_top)
      have reference : (A.backgroundControl q false i l).reference =
          fun s => (T.path.referenceBackground s l : ℂ) :=
        funext (A.background_reference q false i l)
      have bound := Hilbert16.Separation.controlled_background_reference_jet_bound A
        q false i l (a := 1) (by omega) hv
      rwa [reference, realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal smooth, iteratedDeriv_one] at bound
    have weighted :
        ∑ l, |F.coefficient i l| * (Real.exp (T.path.referenceLog l u) * T.path.rate l u) ≤
          ulog_Kd F i * T.path.rate i u := by
      simpa only [ulog_Kd, dif_neg dependent] using
        ulog_leading_derivative T.geometry background dependent late
          (T.geometry.path_start.trans_lt late) (ulog_ready_lead_speed ready dependent)
          (ulog_ready_gap ready dependent)
    have weightLe : ulog_Kd F i ≤ K :=
      Finset.single_le_sum (fun l _ => ulog_Kd_nonneg F l) (Finset.mem_univ i)
    exact weighted.trans
      (mul_le_mul_of_nonneg_right weightLe (zero_le_one.trans (ulog_ready_rate ready i)))
  · exact ⟨0, ⟨[]⟩, le_rfl, by simp [familyGate], fun q => (members ⟨q⟩).elim⟩

#print axioms initialWeightedChildren_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
