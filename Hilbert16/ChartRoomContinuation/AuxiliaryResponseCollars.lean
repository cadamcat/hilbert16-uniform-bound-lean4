import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.AuxiliaryChartResponseFamily
import Hilbert16.ChartRoomContinuation.AuxiliaryChartTestFamily
import Hilbert16.ChartRoomContinuation.CollarPhaseAngle
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # Good contours through the points of the given collars -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
open Hilbert16.PackageProofs.RetainedContours

variable {a m n k : ℕ} {Kr : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate Kr} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {E : FlagChartExtension C}
  {V : Set (Space k)} {ι : Type}
  {P : ChartFramePacket A word E V} {J W : PacketRequest m n k b}
  {T : ControlledPacketTests F b W ι} {i : ι} {θ : ℝ}

private theorem good_height_of_phase_angle_heq
    {p p' : FreePath F} {D : Bool → Fin m → BandDetermination p}
    {N : ℕ} {width start : ℝ} (H : PathEstimates p D N width start) (wide : 4 ≤ width)
    (G : AngularGeometry p') (path : p' = p) (det : ∀ sign j, HEq (G.determination sign j) (D sign j))
    (sign : Bool) (j : Fin m) {z : ℂ} (past : start < z.re) (geometryPast : G.commonStart < z.re)
    (geometryError : G.error.value z.re ≤ 1 / 2) (error : H.error.value z.re < 1)
    (height : |signedHeight sign z| < width / p.rate j z.re)
    (phase : th (D sign j) sign j z.re (signedHeight sign z) ∈ Ioo 0 (Real.pi / 2))
    (angle : G.epsilon j = p.rate j z.re *
      Real.cos (th (D sign j) sign j z.re (signedHeight sign z))) :
    (G.room sign j).good z.re = signedHeight sign z := by
  subst p'
  exact good_height_of_phase_angle H wide G (fun sign j => eq_of_heq (det sign j)) sign j
    past geometryPast geometryError error height phase angle

/-- After a common column, every point of a given good collar is on a good
contour of the auxiliary response. The angle may depend on the point, while
the auxiliary tests and the response are already fixed.
Source: `02-flags.tex:581–597` and `03-separation.tex:91–112,141–147`. -/
theorem AuxiliaryChartResponseFamily.exists_good_height_on_collars
    (U : AuxiliaryChartResponseFamily P J T i θ)
    (X : ChartPathContext E (T.test i).path (T.test i).ordinary.value)
    (oldDet : ∀ sign j, (T.test i).geometry.determination sign j =
      chartDetermination E (T.test i).path (T.test i).ordinary.value X.region X.region_open X.analytic)
    (theta : θ ≤ 1 / 2) (small : ∀ j, θ ≤ (T.test i).geometry.epsilon j / 4)
    (half : ∀ j, (T.test i).geometry.epsilon j ≤ 1 / 2) :
    ∃ S : ℝ, ∀ sign j z, S < z.re → z ∈ ((T.test i).geometry.room sign j).collar →
      ∃ e : AuxiliaryChartHalfAngles m θ, (U.response.family.test e).geometry.commonStart < z.re ∧
        ((U.response.family.test e).geometry.room sign j).good z.re = signedHeight sign z := by
  obtain ⟨start, _, ⟨H⟩⟩ := X.estimates 0 U.cut
  obtain ⟨column, responseStart⟩ := U.response_cut
  have oldError : ∀ᶠ u in atTop, (T.test i).geometry.error.value u < 1 / 2 :=
    (T.test i).geometry.error.tends_zero.eventually (gt_mem_nhds (by norm_num))
  have auxError : ∀ᶠ u in atTop, U.tests.geometry_error.value u < 1 / 2 :=
    U.tests.geometry_error.tends_zero.eventually (gt_mem_nhds (by norm_num))
  have pathError : ∀ᶠ u in atTop, H.error.value u < 1 / 2 :=
    H.error.tends_zero.eventually (gt_mem_nhds (by norm_num))
  have rates : ∀ᶠ u in atTop, ∀ j, 1 ≤ (T.test i).path.rate j u :=
    eventually_all.mpr fun j => (H.rate_diverges j).eventually (eventually_ge_atTop _)
  obtain ⟨floor, late⟩ := eventually_atTop.mp (oldError.and (auxError.and (pathError.and rates)))
  refine ⟨max floor (max column (max start U.cut)), ?_⟩
  intro sign j z past member
  have floorPast : floor ≤ z.re := (le_max_left _ _).trans past.le
  have columnPast : column < z.re := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt past
  have innerPast := ((le_max_right column (max start U.cut)).trans (le_max_right floor _)).trans_lt past
  have pathPast : start < z.re := (le_max_left _ _).trans_lt innerPast
  have seedPast : U.cut < z.re := (le_max_right _ _).trans_lt innerPast
  obtain ⟨oldSmall, auxSmall, pathSmall, rate⟩ := late z.re floorPast
  obtain ⟨_, height, phasePos, phaseBound, angleLower, angleUpper⟩ :=
    collar_phase_angle H X.width_large (T.test i).geometry oldDet sign j member
      pathPast oldSmall.le pathSmall.le (rate j) (half j)
  let D := chartDetermination E (T.test i).path (T.test i).ordinary.value X.region X.region_open X.analytic
  let angle := (T.test i).path.rate j z.re * Real.cos (th D sign j z.re (signedHeight sign z))
  change (T.test i).geometry.epsilon j / 2 ≤ angle at angleLower
  change angle ≤ 3 * (T.test i).geometry.epsilon j / 2 at angleUpper
  let e : AuxiliaryChartHalfAngles m θ :=
    ⟨fun l => if l = j then angle / 2 else θ, fun l => by
      by_cases eq : l = j
      · simpa only [eq, ite_true] using
          (show θ ≤ angle / 2 ∧ angle / 2 ≤ 1 / 2 from
            ⟨by linarith only [small j, angleLower], by linarith only [angleUpper, half j]⟩)
      · simpa only [eq, ite_false] using (show θ ≤ θ ∧ θ ≤ 1 / 2 from ⟨le_rfl, theta⟩)⟩
  let G := (U.tests.test e).geometry
  have seedStart : G.commonStart < z.re := (U.start e).symm ▸ seedPast
  have geomSmall : G.error.value z.re ≤ 1 / 2 := by
    refine (U.tests.geometry_error_bound e z.re ?_).trans auxSmall.le
    rw [← (U.tests.test e).geometry_backstep]
    exact seedStart.le
  have chosen : G.epsilon j = angle := by
    rw [show G.epsilon = _ from U.epsilon e]
    change 2 * (if j = j then angle / 2 else θ) = angle
    simp only [eq_self, ite_true]
    ring
  have sameHeight : (G.room sign j).good z.re = signedHeight sign z :=
    good_height_of_phase_angle_heq H X.width_large G (U.path e)
      (fun sign j => (U.determination e sign j).trans (heq_of_eq (oldDet sign j)))
      sign j pathPast seedStart geomSmall (pathSmall.trans (by norm_num)) height
      ⟨phasePos, phaseBound⟩ chosen
  let G' := (U.response.family.test e).geometry
  have responsePast : G'.commonStart < z.re := (responseStart e).trans columnPast
  have contours := U.response.contours e sign j z.re
    ((G'.common_start sign j).symm ▸ responsePast) ((G.common_start sign j).symm ▸ seedStart)
  exact ⟨e, responsePast, (contours.1.2 (U.joins j)).trans sameHeight⟩

#print axioms AuxiliaryChartResponseFamily.exists_good_height_on_collars
#print axioms BandRoom.regions_of_good_height
#print axioms good_height_of_phase_angle

end Hilbert16.FramePolynomial.ChartRoomAssembly
