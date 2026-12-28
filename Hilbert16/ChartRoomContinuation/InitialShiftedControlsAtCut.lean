import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.ChartRoomContinuation.InitialRealGeometryBounds
import Hilbert16.ChartRoomContinuation.InitialShiftedSixthPowerGeometry
/-! # Shifted room controls on the prescribed forward range -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Direct horizontal jets on the angular range give the controls for
shifted rooms from the prescribed cut. The real bounds and the horizontal
jets use the same forward range.
Source: `02-flags.tex:338–424`, `04-calculus.tex:46–57,795–812`. -/
theorem initialShiftedGeometryControls_at_cut
    {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N p : ℕ} {start cap c : ℝ}
    (H : PathEstimates P D N 4 start) (base : AngularGeometry P)
    (constant : 4 ≤ c) (capBound : H.constant ≤ cap) (powerBound : H.polylogPower ≤ p)
    (order : base.jetOrder ≤ N) (starts : start ≤ base.commonStart)
    (referenceFloor : ∀ i u, base.commonStart < u → Real.exp cap ≤ P.referenceLog i u)
    (gapFloor : ∀ i l u, base.commonStart < u → i < l → Real.exp cap ≤ P.referenceLog i u - P.referenceLog l u)
    (relative : ∀ (i : Fin m) (h : i.val + 1 < m) u, base.commonStart < u →
      (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤ c * P.rate ⟨i.val + 1, h⟩ u)
    (direct : ∀ (j : Fin m) (l : Fin k) (r : ℕ) (z : ℂ), j ≤ F.freeNode l → r ≤ N →
      z ∈ angularRange P j 4 start →
      ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
        Real.exp (3 * P.referenceLog (F.freeNode l) z.re))
    (exceptional : ∀ sign (j : Fin m) (h : 0 < j.val) z, z ∈ (base.room sign j).domain →
      P.scale j z.re / (1 + P.referenceLog j z.re) ^ 6 ≤ ((base.determination sign j).scale j z).re →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        c * P.enteringExceptional j + base.error.value z.re * ((base.determination sign j).scale j z).re)
    (largeExceptional : ∀ sign (j : Fin m) (h : 0 < j.val) u, (base.room sign j).start < u →
      c < P.enteringExceptional j →
      Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / c ≤ P.rate ⟨j.val - 1, by omega⟩ u) :
    InitialShiftedGeometryControls base c (p + 1) := by
  have realBounds (u : ℝ) (late : base.commonStart < u) :=
    initialPath_real_geometry_bounds H capBound powerBound constant
      (starts.trans_lt late) (fun i => referenceFloor i u late) (fun i l il => gapFloor i l u late il)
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
  have late : base.commonStart < z.re := (base.common_start sign j).symm.trans_lt inside.1
  have before := starts.trans_lt late
  have rate := (H.positive j z.re before).2
  have narrow : 2 / P.rate j z.re < 4 / P.rate j z.re := by
    exact (div_lt_div_iff_of_pos_right rate).mpr (by norm_num)
  have bound := direct j l r z jl (hr.trans order) ⟨before, height.trans_lt narrow⟩
  have positive := (H.positive (F.freeNode l) z.re before).1
  exact bound.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (show (3 : ℝ) ≤ c by linarith only [constant]) (by linarith only [positive])))

#print axioms initialShiftedGeometryControls_at_cut

end Hilbert16.FramePolynomial.ChartRoomAssembly
