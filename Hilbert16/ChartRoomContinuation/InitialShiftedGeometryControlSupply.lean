import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialFreeJetBudget
import Hilbert16.ChartRoomContinuation.InitialFreeJetCauchy
import Hilbert16.ChartRoomContinuation.InitialRealGeometryBounds
import Hilbert16.ChartRoomContinuation.InitialShiftedSixthPowerGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.GeometryPrelude
/-! # Common reference floors for corrected geometry -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Choose one reference floor for the quantitative real bounds and the
free jets. A preceding unit of the broad real range supplies the disks for
the Cauchy estimate. Source `02-flags.tex:338–424` and `04-calculus.tex:46–57`. -/
theorem initialShiftedGeometryControls_exists
    {m k : ℕ} {F : FlagSignature m k} (cap : ℝ) (capOne : 1 ≤ cap) (p N : ℕ) :
    ∃ floor : ℝ, ∀ {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
      {width start : ℝ} (H : PathEstimates P D N width start) (wide : 4 ≤ width)
      (earlier base : AngularGeometry P) {c : ℝ} (constant : 4 ≤ c),
      H.constant ≤ cap → H.polylogPower ≤ p → base.jetOrder ≤ N →
      max earlier.commonStart start + 1 ≤ base.commonStart →
      (∀ u, base.commonStart - 1 ≤ u → earlier.error.value u ≤ 1 ∧ H.error.value u ≤ 1) →
      (∀ i u, base.commonStart < u → floor ≤ P.referenceLog i u) →
      (∀ i l u, base.commonStart < u → i < l → Real.exp cap ≤ P.referenceLog i u - P.referenceLog l u) →
      (∀ (i : Fin m) (h : i.val + 1 < m) u, base.commonStart < u →
        (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
        (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤ c * P.rate ⟨i.val + 1, h⟩ u) →
      (∀ sign (j : Fin m) (h : 0 < j.val) z, z ∈ (base.room sign j).domain →
        P.scale j z.re / (1 + P.referenceLog j z.re) ^ 6 ≤ ((base.determination sign j).scale j z).re →
        Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
          c * P.enteringExceptional j + base.error.value z.re * ((base.determination sign j).scale j z).re) →
      (∀ sign (j : Fin m) (h : 0 < j.val) u, (base.room sign j).start < u → c < P.enteringExceptional j →
        Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / c ≤ P.rate ⟨j.val - 1, by omega⟩ u) →
      InitialShiftedGeometryControls base c (p + 1) := by
  obtain ⟨freeFloor, budget⟩ := initialFreeJetBudget_exists cap capOne p N
  refine ⟨max (Real.exp cap) freeFloor, ?_⟩
  intro P D width start H wide earlier base c constant capBound powerBound order margin errors
    referenceFloor gapFloor relative exceptional largeExceptional
  have starts {u : ℝ} (late : base.commonStart < u) : max earlier.commonStart start < u - 1 := by
    linarith only [margin, late]
  have realBounds (u : ℝ) (late : base.commonStart < u) :=
    initialPath_real_geometry_bounds H capBound powerBound constant
      (lt_of_le_of_lt (le_max_right _ _) ((starts late).trans (sub_lt_self _ zero_lt_one)))
      (fun i => (le_max_left _ _).trans (referenceFloor i u late))
      (fun i l il => gapFloor i l u late il)
  refine {
    real_rate_bounds := fun i u late => (realBounds u late).1 i
    real_gap_bounds := fun i l u late il => (realBounds u late).2.1 i l il
    relative_gap_speed := relative
    reference_jet_bounds := fun i r u hr hN late => (realBounds u late).2.2.1 i r hr (hN.trans order)
    gap_jet_bounds := fun i l r u il hr hN late => (realBounds u late).2.2.2 i l r il hr (hN.trans order)
    free_path_jets := ?_
    exceptional_speed_bound := exceptional
    exceptional_large_speed := largeExceptional }
  intro sign j l r z jl hr inside height
  let i := F.freeNode l
  have late : base.commonStart < z.re := (base.common_start sign j).symm.trans_lt inside.1
  have before := (starts late).trans (sub_lt_self _ zero_lt_one)
  have hStart := (le_max_right earlier.commonStart start).trans_lt before
  obtain ⟨ref, positive⟩ := H.positive i z.re hStart
  obtain ⟨lower, upper⟩ := H.first_bounds i z.re hStart
  have radius : 1 / (32 * P.rate i z.re) ≤ 1 :=
    (div_le_iff₀ (mul_pos (by norm_num) positive)).mpr (by linarith only [ref, lower, one_mul (32 * P.rate i z.re)])
  have height' : |z.im| ≤ 2 / P.rate i z.re := by
    rcases jl.lt_or_eq with strict | eq
    · exact height.trans (div_le_div_of_nonneg_left (by norm_num) positive
        (H.rate_order j i z.re strict hStart).le)
    · simpa only [eq] using height
  have cauchy := initialPath_free_jet_cauchy H earlier wide l r
    ((le_max_left _ _).trans_lt before) height'
    ((starts late).trans_le (sub_le_sub_left radius _))
    (fun u hu => errors u (by linarith only [hu.1, radius, late]))
  have rate : P.rate i z.re ≤ cap * P.referenceLog i z.re * (1 + Real.log (P.referenceLog i z.re)) ^ p :=
    upper.trans (poly_mono H.constant_positive.le capBound powerBound ref.le)
  exact cauchy.trans (budget ((le_max_right _ _).trans (referenceFloor i z.re late))
    positive.le constant (hr.trans order) rate)

#print axioms initialShiftedGeometryControls_exists

end Hilbert16.FramePolynomial.ChartRoomAssembly
