import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
/-! # Real controls on the unchanged free inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.PackageProofs.RetainedContours
open scoped Topology

/-- Retaining the entire free functions preserves the real rate and finite
jet controls of free nodes and free-to-free gaps on the original forward
range. Source: `02-flags.tex:366–387,389–407` and `03-separation.tex:91–112`. -/
theorem initialFamily_retained_free_real_controls
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (P : FreePath F) (u : ℝ)
    (past : P.start < u) (oldCut : (A.test i).workingAnchor - R.backstep < u)
    (freeLog : P.freeLog = (A.test i).path.freeLog) (N : ℕ) (order : N ≤ (A.test i).geometry.jetOrder) :
    (∀ l : Fin k, 1 < P.referenceLog (F.freeNode l) u ∧ 0 < P.rate (F.freeNode l) u ∧
      P.rate (F.freeNode l) u ≤ A.commonBound * P.referenceLog (F.freeNode l) u *
        plog A.polylogBound (P.referenceLog (F.freeNode l) u) ∧
      JetsAt N A.commonBound A.polylogBound (P.referenceLog (F.freeNode l)) u ∧
      |deriv (P.rate (F.freeNode l)) u| ≤ A.geometry_error.value u * (P.rate (F.freeNode l) u) ^ 2) ∧
    ∀ l s : Fin k, F.freeNode l < F.freeNode s →
      1 ≤ P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode s) u →
      P.rate (F.freeNode s) u < P.rate (F.freeNode l) u ∧
      JetsAt N A.commonBound A.polylogBound
        (fun v => P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode s) v) u := by
  let T := A.test i
  have oldPast : T.path.start < u := T.path_backstep.trans_lt oldCut
  have room (l : Fin k) : (T.geometry.room true (F.freeNode l)).start < u := by
    rwa [T.geometry.common_start, T.geometry_backstep]
  have refNear (l : Fin k) : P.referenceLog (F.freeNode l) =ᶠ[𝓝 u] T.path.referenceLog (F.freeNode l) := by
    filter_upwards [Ioi_mem_nhds past, Ioi_mem_nhds oldPast] with v newer older
    rw [P.free_agreement l v newer, T.path.free_agreement l v older, freeLog]
  have rateNear (l : Fin k) : P.rate (F.freeNode l) =ᶠ[𝓝 u] T.path.rate (F.freeNode l) := by
    filter_upwards [Ioi_mem_nhds past, Ioi_mem_nhds oldPast] with v newer older
    have near : P.referenceLog (F.freeNode l) =ᶠ[𝓝 v] T.path.referenceLog (F.freeNode l) := by
      filter_upwards [Ioi_mem_nhds newer, Ioi_mem_nhds older] with w hP hT
      rw [P.free_agreement l w hP, T.path.free_agreement l w hT, freeLog]
    exact near.deriv_eq
  have smooth (l : Fin k) : Smooth (T.path.referenceLog (F.freeNode l)) := fun r =>
    (T.path.referenceLog_smooth _).of_le (by exact_mod_cast le_top)
  constructor
  · intro l
    have reference := T.geometry.reference_positive true (F.freeNode l) (F.freeNode l) u (room l)
    have rate := T.geometry.rates_positive true (F.freeNode l) u (room l)
    have bound := (T.geometry.real_rate_bounds true (F.freeNode l) (F.freeNode l) u (room l)).2
    refine ⟨(refNear l).eq_of_nhds.symm ▸ reference, (rateNear l).eq_of_nhds.symm ▸ rate, ?_, ?_, ?_⟩
    · rw [(refNear l).eq_of_nhds, (rateNear l).eq_of_nhds]
      exact bound.trans (poly_mono T.geometry.constant_positive.le (A.geometry_bound i) (A.polylog_bound i) reference.le)
    · intro r hr hrN
      have old := T.geometry.reference_jet_bounds true (F.freeNode l) (F.freeNode l) r u hr (hrN.trans order) (room l)
      rw [realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal (smooth l)] at old
      rw [(refNear l).iteratedDeriv_eq r, (refNear l).eq_of_nhds]
      exact old.trans (poly_mono T.geometry.constant_positive.le (A.geometry_bound i) (A.polylog_bound i) reference.le)
    · rw [(rateNear l).deriv_eq, (rateNear l).eq_of_nhds]
      exact (T.geometry.second_rate_small true (F.freeNode l) (F.freeNode l) u (room l)).trans
        (mul_le_mul_of_nonneg_right (A.geometry_error_bound i u oldCut.le) (sq_nonneg _))
  · intro l s lt gapOne
    have ordered := T.geometry.real_rate_order true (F.freeNode l) (F.freeNode l) (F.freeNode s) u (room l) lt
    refine ⟨by simpa only [(rateNear l).eq_of_nhds, (rateNear s).eq_of_nhds] using ordered, ?_⟩
    intro r hr hrN
    have same := (refNear l).sub (refNear s)
    change (fun v => P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode s) v) =ᶠ[𝓝 u]
      (fun v => T.path.referenceLog (F.freeNode l) v - T.path.referenceLog (F.freeNode s) v) at same
    have equal : P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode s) u =
        T.path.referenceLog (F.freeNode l) u - T.path.referenceLog (F.freeNode s) u := same.eq_of_nhds
    have old := T.geometry.gap_jet_bounds true (F.freeNode l) (F.freeNode l) (F.freeNode s) r u
      lt hr (hrN.trans order) (room l)
    rw [realJet_eq_iteratedDeriv, norm_iteratedDeriv_ofReal ((smooth l).sub (smooth s))] at old
    change |iteratedDeriv r (fun v => P.referenceLog (F.freeNode l) v - P.referenceLog (F.freeNode s) v) u| ≤
      A.commonBound * (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode s) u) *
        plog A.polylogBound (P.referenceLog (F.freeNode l) u - P.referenceLog (F.freeNode s) u)
    rw [same.iteratedDeriv_eq r, equal]
    exact old.trans (poly_mono T.geometry.constant_positive.le (A.geometry_bound i) (A.polylog_bound i) (equal ▸ gapOne))

#print axioms initialFamily_retained_free_real_controls

end Hilbert16.FramePolynomial.ChartRoomAssembly
