import Hilbert16.Blueprint.Dynamics
import Hilbert16.Blueprint.Subdivision.Covers.ScalarCover
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.GeometricLetter
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.BoundaryPassages.Cutting
import Hilbert16.BoundaryPassages.Tangency
import Hilbert16.Challenge
import Hilbert16.Flows.Basic
import Hilbert16.Graphs.FiniteJetGraphs
/-! # Scalar interior links and physical graph connectors -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology ContDiff

def clockSign (forward : Bool) : ℝ := if forward then 1 else -1

theorem clockSign_ne_zero (forward : Bool) : clockSign forward ≠ 0 := by
  cases forward <;> norm_num [clockSign]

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

/-- Nonzero physical components supply an open graph-clock cover of a regular trajectory. -/
theorem exists_intervalSubdivision_passages {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (V : PolynomialVectorField) (z : ℝ → Plane)
    (hz : Continuous z) (hnz : ∀ t, V.toFun (z t) ≠ 0) {x y : ℝ} (hxy : x ≤ y) :
    ∃ n, Nonempty (IntervalSubdivision
      (fun u v => ∃ l, GeometricPassage S V z l u v) x y n) := by
  let U : Bool × Bool → Set Plane := fun k =>
    {w | 0 < clockSign k.2 * physicalClock k.1 (V.toFun w)}
  have hU (k : Bool × Bool) : IsOpen (U k) :=
    isOpen_lt continuous_const
      (continuous_const.mul ((physicalClock_continuous k.1).comp
        (Hilbert16.Flows.PolynomialVectorField.contDiff V).continuous))
  let c : Bool × Bool → Set (Icc x y) := fun k => {t | z t ∈ U k}
  apply intervalSubdivision_of_open_cover hxy c
    (fun k => (hU k).preimage (hz.comp continuous_subtype_val)) ?_ ?_
  · intro t _
    have hv : (V.toFun (z t)).1 ≠ 0 ∨ (V.toFun (z t)).2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hnz t (Prod.ext h.1 h.2)
    rcases hv with h | h
    · rcases lt_or_gt_of_ne h with h | h
      · refine mem_iUnion.mpr ⟨(true, false), ?_⟩
        change 0 < (-1 : ℝ) * (V.toFun (z t)).1
        linarith
      · refine mem_iUnion.mpr ⟨(true, true), ?_⟩
        change 0 < (1 : ℝ) * (V.toFun (z t)).1
        simpa only [one_mul] using h
    · rcases lt_or_gt_of_ne h with h | h
      · refine mem_iUnion.mpr ⟨(false, false), ?_⟩
        change 0 < (-1 : ℝ) * (V.toFun (z t)).2
        linarith
      · refine mem_iUnion.mpr ⟨(false, true), ?_⟩
        change 0 < (1 : ℝ) * (V.toFun (z t)).2
        simpa only [one_mul] using h
  · intro k u v hsub
    refine ⟨.connector k.1 k.2, ?_⟩
    change (∃ W : Set Plane, IsOpen W ∧ (∀ t ∈ Icc (u : ℝ) (v : ℝ), z t ∈ W) ∧
      ∀ w ∈ W, physicalClock k.1 (V.toFun w) ≠ 0) ∧
      ∀ t ∈ Icc (u : ℝ) (v : ℝ),
        0 < clockSign k.2 * physicalClock k.1 (V.toFun (z t))
    refine ⟨⟨U k, hU k, ?_, ?_⟩, ?_⟩
    · intro t ht
      exact @hsub ⟨t, ⟨u.property.1.trans ht.1, ht.2.trans v.property.2⟩⟩ ⟨ht.1, ht.2⟩
    · intro w hw heq
      have hpos : 0 < clockSign k.2 * physicalClock k.1 (V.toFun w) := hw
      simpa [heq] using hpos
    · intro t ht
      exact @hsub ⟨t, ⟨u.property.1.trans ht.1, ht.2.trans v.property.2⟩⟩ ⟨ht.1, ht.2⟩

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

/-- A boundary-free compact trajectory segment lies in one oriented scalar chart. -/
theorem boundary_free_passage {d a : ℕ} {A : PolynomialFieldFamily d a}
    (S : ScalarCover A) (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (z : ℝ → Plane) (hz : Continuous z) {x y : ℝ} (hxy : x ≤ y)
    (hsquare : ∀ t ∈ Icc x y, z t ∈ square)
    (hnz : ∀ t ∈ Icc x y, V.toFun (z t) ≠ 0)
    (hboundary : ∀ t ∈ Icc x y,
      Fin.append (A.parameter V) (planeCoordinates (z t)) ∉ S.boundary) :
    ∃ l, GeometricPassage S V z l x y := by
  have hrecover := A.recovery V hV
  have hx : x ∈ Icc x y := ⟨le_rfl, hxy⟩
  obtain ⟨i, hi⟩ := (S.covers (A.parameter V) (z x) (hsquare x hx)
    (by simpa only [hrecover] using hnz x hx)).resolve_left (hboundary x hx)
  let R : Set Plane := {w | Fin.append (A.parameter V) (planeCoordinates w) ∈ (S.piece i).region}
  have hK : IsPreconnected (z '' Icc x y) := isPreconnected_Icc.image z hz.continuousOn
  have hsub : z '' Icc x y ⊆ R := subset_of_connected_avoids_frontier hK
    ((S.piece i).region_fiber_open _) ⟨z x, ⟨x, hx, rfl⟩, hi⟩ (by
      rintro w ⟨t, ht, rfl⟩ hfront
      exact hboundary t ht ((S.boundary_actual _ _).mpr ⟨i, hfront⟩))
  have hmaps : MapsTo z (Icc x y) R := fun t ht => hsub ⟨t, ht, rfl⟩
  obtain ⟨forward, hsign⟩ := exists_positive_clockSign (isConnected_Icc hxy)
    ((scalar_clock_continuousOn (S.piece i) (A.parameter V)).comp hz.continuousOn hmaps)
    (fun t ht => (S.piece i).clock_nonzero _ (hmaps ht))
  exact ⟨.interior i forward, hmaps, hsign⟩

end Hilbert16.BoundaryPassages
