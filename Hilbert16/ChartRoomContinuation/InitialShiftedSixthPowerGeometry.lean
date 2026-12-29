import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.ChartRoomContinuation.InitialShiftedInwardBarrier
import Hilbert16.ChartRoomContinuation.InitialShiftedSideContour
import Hilbert16.ChartRoomContinuation.InitialCollarCost
import Hilbert16.ChartRoomContinuation.InitialFringeRatio
import Hilbert16.FlagContours.Trig
import Hilbert16.ChartRoomContinuation.InitialLaterGoodContour
/-! # Sixth-power chart geometry with a corrected side -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours

/-- Bounds at the prescribed constant and exponent that depend on the
quantitative path estimates. The contour and collar bounds come from the
phase construction. Source `02-flags.tex:366–424,581–630,793–829`. -/
structure InitialShiftedGeometryControls {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (base : AngularGeometry P) (c : ℝ) (p : ℕ) : Prop where
  real_rate_bounds : ∀ i u, base.commonStart < u →
    P.referenceLog i u / c ≤ P.rate i u ∧
      P.rate i u ≤ c * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ p
  real_gap_bounds : ∀ i l u, base.commonStart < u → i < l →
    (P.referenceLog i u - P.referenceLog l u) / c ≤ P.rate i u - P.rate l u ∧
      P.rate i u - P.rate l u ≤ c * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ p
  relative_gap_speed : ∀ (i : Fin m) (h : i.val + 1 < m) u, base.commonStart < u →
    (P.rate i u - P.rate ⟨i.val + 1, h⟩ u) /
      (P.referenceLog i u - P.referenceLog ⟨i.val + 1, h⟩ u) ≤ c * P.rate ⟨i.val + 1, h⟩ u
  reference_jet_bounds : ∀ i r u, 0 < r → r ≤ base.jetOrder → base.commonStart < u →
    ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤
      c * P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ p
  gap_jet_bounds : ∀ i l r u, i < l → 0 < r → r ≤ base.jetOrder → base.commonStart < u →
    ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ)) u‖ ≤
      c * (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ p
  free_path_jets : ∀ sign j l r z, j ≤ F.freeNode l → r ≤ base.jetOrder →
    z ∈ (base.room sign j).domain → |z.im| ≤ 2 / P.rate j z.re →
    ‖realJet r (fun u => Complex.exp (P.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re‖ ≤
      Real.exp (c * P.referenceLog (F.freeNode l) z.re)
  exceptional_speed_bound : ∀ sign (j : Fin m) (h : 0 < j.val) z,
    z ∈ (base.room sign j).domain →
    P.scale j z.re / (1 + P.referenceLog j z.re) ^ 6 ≤ ((base.determination sign j).scale j z).re →
    Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
      c * P.enteringExceptional j + base.error.value z.re * ((base.determination sign j).scale j z).re
  exceptional_large_speed : ∀ sign (j : Fin m) (h : 0 < j.val) u,
    (base.room sign j).start < u → c < P.enteringExceptional j →
    Real.exp (P.enteringExceptional j) * Real.exp (u - P.anchor) / c ≤ P.rate ⟨j.val - 1, by omega⟩ u

end Hilbert16.FramePolynomial.ChartRoomAssembly
