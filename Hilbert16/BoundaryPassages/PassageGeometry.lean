import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.BoundaryPassages.Tangency
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.BoundaryPassages.Cutting
/-! # Scalar interior links and physical graph connectors -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology ContDiff

def clockSign (forward : Bool) : ℝ := if forward then 1 else -1

/-- A continuous nonvanishing scalar on a connected set has a fixed orientation. -/
theorem exists_positive_clockSign {K : Set ℝ} (hK : IsConnected K) {f : ℝ → ℝ}
    (hf : ContinuousOn f K) (hne : ∀ t ∈ K, f t ≠ 0) :
    ∃ forward : Bool, ∀ t ∈ K, 0 < clockSign forward * f t := by
  obtain ⟨t₀, ht₀⟩ := hK.nonempty
  rcases lt_or_gt_of_ne (hne t₀ ht₀) with hneg | hpos
  · refine ⟨false, fun t ht => ?_⟩
    have htneg : f t < 0 := by
      by_contra hn
      obtain ⟨u, hu, hfu⟩ := hK.isPreconnected.intermediate_value ht₀ ht hf
        (show (0 : ℝ) ∈ Icc (f t₀) (f t) from ⟨hneg.le, le_of_not_gt hn⟩)
      exact hne u hu hfu
    simpa [clockSign] using neg_pos.mpr htneg
  · refine ⟨true, fun t ht => ?_⟩
    have htpos : 0 < f t := by
      by_contra hn
      obtain ⟨u, hu, hfu⟩ := hK.isPreconnected.intermediate_value ht ht₀ hf
        (show (0 : ℝ) ∈ Icc (f t) (f t₀) from ⟨le_of_not_gt hn, hpos.le⟩)
      exact hne u hu hfu
    simpa [clockSign] using htpos

/-- The physical clock velocity of an analytic scalar chart is continuous on its fiber. -/
theorem scalar_clock_continuousOn {d a : ℕ} {A : PolynomialFieldFamily d a}
    (P : ScalarIdentityPiece A) (p : Space a) :
    ContinuousOn (fun z : Plane => P.clockVelocity (Fin.append p (planeCoordinates z)))
      {z | Fin.append p (planeCoordinates z) ∈ P.region} := by
  have hc : ContDiffOn ℝ 1
      (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
      {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
    ((P.coordinate_analytic p).contDiffOn (P.region_fiber_open p).uniqueDiffOn).fst
  have hd := hc.continuousOn_fderiv_of_isOpen (P.region_fiber_open p) (by norm_num)
  have hF : ContinuousOn (A.field p).toFun
      {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
    (Hilbert16.Flows.PolynomialVectorField.contDiff (A.field p)).continuous.continuousOn
  exact (hd.clm_apply hF).congr fun z hz => P.clock_velocity p z hz

/-- Admissibility and orientation of one actual closed passage. -/
def GeometricPassage {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (V : PolynomialVectorField) (z : ℝ → Plane)
    (letter : GeometricLetter S.count) (x y : ℝ) : Prop :=
  match letter with
  | .interior i forward =>
      (∀ t ∈ Icc x y, Fin.append (A.parameter V) (planeCoordinates (z t)) ∈ (S.piece i).region) ∧
      ∀ t ∈ Icc x y, 0 < clockSign forward * (S.piece i).clockVelocity
        (Fin.append (A.parameter V) (planeCoordinates (z t)))
  | .connector horizontal forward =>
      (∃ U : Set Plane, IsOpen U ∧ (∀ t ∈ Icc x y, z t ∈ U) ∧
        ∀ w ∈ U, physicalClock horizontal (V.toFun w) ≠ 0) ∧
      ∀ t ∈ Icc x y, 0 < clockSign forward * physicalClock horizontal (V.toFun (z t))

theorem physicalClock_continuous (horizontal : Bool) : Continuous (physicalClock horizontal) := by
  cases horizontal
  · exact continuous_snd
  · exact continuous_fst

/-- A connected set avoiding the frontier cannot leave an open set it meets. -/
theorem subset_of_connected_avoids_frontier {K R : Set Plane} (hK : IsPreconnected K)
    (hR : IsOpen R) (hne : (K ∩ R).Nonempty) (hfront : ∀ z ∈ K, z ∉ frontier R) :
    K ⊆ R := by
  apply hK.subset_left_of_subset_union hR isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) ?_ hne
  intro z hz
  by_cases hzr : z ∈ R
  · exact Or.inl hzr
  · right
    intro hzcl
    exact hfront z hz (by rw [hR.frontier_eq]; exact ⟨hzcl, hzr⟩)

end Hilbert16.BoundaryPassages
