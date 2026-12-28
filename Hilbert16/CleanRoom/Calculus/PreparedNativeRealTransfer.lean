import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedNativePathEstimates
import Hilbert16.CleanRoom.Calculus.PreparedNativeReferenceFloors
/-! # Real estimates of the same continued native path -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- Analytically continuing the free coordinates does not change
the real logarithms or their derivatives on the common actual ray.
Source: `02-flags.tex:289–364,389–392`. -/
theorem FreePath.native_log_rate_eq (P Q : FreePath F) (free : P.freeLog = Q.freeLog)
    (background : P.referenceBackground = Q.referenceBackground)
    {t : ℝ} (pPast : P.start < t) (qPast : Q.start < t) (i : Fin m) :
    P.referenceLog i t = Q.referenceLog i t ∧ P.rate i t = Q.rate i t := by
  have germ : P.referenceLog i =ᶠ[𝓝 t] Q.referenceLog i := by
    filter_upwards [Ioi_mem_nhds pPast, Ioi_mem_nhds qPast] with u hp hq
    exact FreePath.referenceLog_eq_of_commonRay P Q free background hp hq i
  exact ⟨germ.eq_of_nhds, germ.deriv_eq⟩

/-- All the real path estimates transfer to the native determination
with the same free coordinates, real backgrounds and marks.
Source: `02-flags.tex:338–392,426–505,793–835`. -/
theorem PreparedNativeRealBounds.transfer {P Q : FreePath F} {start width C : ℝ} {power : ℕ}
    {E : ℕ → VanishingModulus} (estimate : PreparedNativeRealBounds P start width C power E)
    (pStart : P.start ≤ start) (qStart : Q.start ≤ start)
    (free : P.freeLog = Q.freeLog) (background : P.referenceBackground = Q.referenceBackground)
    (anchors : P.anchor = Q.anchor) (marks : P.uncappedAnchor = Q.uncappedAnchor) :
    PreparedNativeRealBounds Q start width C power E := by
  have value (i : Fin m) (t : ℝ) (past : start < t) : P.referenceLog i t = Q.referenceLog i t :=
    (FreePath.native_log_rate_eq P Q free background (pStart.trans_lt past) (qStart.trans_lt past) i).1
  have rate (i : Fin m) (t : ℝ) (past : start < t) : P.rate i t = Q.rate i t :=
    (FreePath.native_log_rate_eq P Q free background (pStart.trans_lt past) (qStart.trans_lt past) i).2
  have D (j : Fin m) : P.enteringExceptional j = Q.enteringExceptional j := by
    simp only [FreePath.enteringExceptional, FreePath.exceptional, marks]
  have logTail (i : Fin m) : P.referenceLog i =ᶠ[atTop] Q.referenceLog i :=
    (eventually_gt_atTop start).mono fun u hu => value i u hu
  have rateTail (i : Fin m) : P.rate i =ᶠ[atTop] Q.rate i :=
    (eventually_gt_atTop start).mono fun u hu => rate i u hu
  refine {
    positive := ?_
    width_rate := ?_
    clock := ?_
    diverges := fun i => (estimate.diverges i).congr' (logTail i)
    rate_diverges := fun i => (estimate.rate_diverges i).congr' (rateTail i)
    gap_diverges := fun i j ord => (estimate.gap_diverges i j ord).congr' ((logTail i).sub (logTail j))
    first := ?_
    gaps := ?_
    adjacent := ?_
    exceptional := ?_
    exceptional_speed := ?_ }
  · intro i u past
    simpa only [value i u past, rate i u past] using estimate.positive i u past
  · intro i u past
    simpa only [rate i u past] using estimate.width_rate i u past
  · intro i u past
    simpa only [value i u past] using estimate.clock i u past
  · intro i u past
    simpa only [value i u past, rate i u past] using estimate.first i u past
  · intro i j u ord past
    simpa only [value i u past, value j u past, rate i u past, rate j u past] using estimate.gaps i j u ord past
  · intro i h u past
    simpa only [value i u past, value ⟨i.val + 1, h⟩ u past,
      rate i u past, rate ⟨i.val + 1, h⟩ u past] using estimate.adjacent i h u past
  · intro j h loss u past
    have rate' := rate ⟨j.val - 1, by have := j.isLt; omega⟩ u past
    simpa only [FreePath.scale, value j u past, rate', D j] using estimate.exceptional j h loss u past
  · intro j h u past large
    have rate' := rate ⟨j.val - 1, by have := j.isLt; omega⟩ u past
    simpa only [rate', D j, anchors] using estimate.exceptional_speed j h u past ((D j).symm ▸ large)

#print axioms FreePath.native_log_rate_eq
#print axioms PreparedNativeRealBounds.transfer

end Hilbert16.CleanRoom
