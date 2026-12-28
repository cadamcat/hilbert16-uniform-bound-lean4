import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Subdivision.Boundary.PlanarDeterminant
import Hilbert16.BoundaryPassages.Jordan
import Hilbert16.BoundaryPassages.LocalDefiningFunctions
import Hilbert16.BoundaryPassages.LocalStraightening
import Hilbert16.BoundaryPassages.OrientedSides
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.Challenge
/-! # Constancy of the inward orientation of a regular curve -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology

theorem determinant_vector_decomposition (v n w : Plane) :
    planarDeterminant v n • w =
      planarDeterminant v w • n - planarDeterminant n w • v := by
  ext <;> simp [planarDeterminant] <;> ring

theorem annihilator_determinant_relation (L : Plane →L[ℝ] ℝ) {v : Plane} (hv : L v = 0)
    (n w : Plane) :
    planarDeterminant v n * L w = L n * planarDeterminant v w := by
  have h := congrArg L (determinant_vector_decomposition v n w)
  simpa [hv, mul_comm] using h

/-- An annihilator of the tangent can be normalized by a positive scalar while
retaining its chosen normal orientation. -/
theorem normalize_positive_annihilator (L : Plane →L[ℝ] ℝ) {v n : Plane}
    (hv : L v = 0) (hvn : 0 < planarDeterminant v n) (forward : Bool)
    (hLn : 0 < clockSign forward * L n) :
    ∃ c : ℝ, 0 < c ∧ c • L = clockSign forward • determinantFunctional v := by
  let c := planarDeterminant v n / (clockSign forward * L n)
  have hc : 0 < c := div_pos hvn hLn
  have hn : L n ≠ 0 := by intro hn; simpa [hn] using hLn
  refine ⟨c, hc, ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  change c * L w = clockSign forward * planarDeterminant v w
  calc
    c * L w = planarDeterminant v n * L w / (clockSign forward * L n) := by dsimp [c]; ring
    _ = L n * planarDeterminant v w / (clockSign forward * L n) := by
      rw [annihilator_determinant_relation L hv n w]
    _ = clockSign forward * planarDeterminant v w := by
      cases forward <;> simp [clockSign] <;> field_simp <;> ring

/-- The same point cannot have both normal orientations pointing into the region. -/
theorem local_defining_orientations_disjoint {z : ℝ → Plane} {s : ℝ}
    (hv : deriv z s ≠ 0) :
    ¬ (PositiveLocalDefiningFunction z s true ∧ PositiveLocalDefiningFunction z s false) := by
  rintro ⟨⟨ρ, _, hρ, hρzero, hρside, _⟩, ⟨τ, _, hτ, hτzero, hτside, _⟩⟩
  let γ : ℝ → Plane := fun t => z s + t • normalVector (deriv z s)
  have hγ : HasDerivAt γ (normalVector (deriv z s)) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const
      (normalVector (deriv z s))).const_add (z s)
  have hbase : z s = γ 0 := by simp [γ]
  have hdρ := hρ.comp_hasDerivAt_of_eq 0 hγ hbase
  have hdτ := hτ.comp_hasDerivAt_of_eq 0 hγ hbase
  obtain ⟨ε, hε, _, hentry⟩ := entry_of_positive_defining_derivative hγ.continuousAt
    (hbase ▸ hρside) hdρ (by simpa only [← hbase] using hρzero)
    (by simpa [clockSign] using tangentSquare_pos hv)
  obtain ⟨δ, hδ, _, hexit⟩ := exit_of_negative_defining_derivative hγ.continuousAt
    (hbase ▸ hτside) hdτ (by simpa only [← hbase] using hτzero)
    (by simpa [clockSign] using neg_neg_of_pos (tangentSquare_pos hv))
  let u := min ε δ / 2
  have hu : 0 < u := half_pos (lt_min hε hδ)
  have huε : u < ε := by dsimp [u]; linarith [min_le_left ε δ, lt_min hε hδ]
  have huδ : u < δ := by dsimp [u]; linarith [min_le_right ε δ, lt_min hε hδ]
  exact hexit u ⟨by simpa using hu, by simpa using huδ⟩
    (hentry u ⟨by simpa using hu, by simpa using huε⟩)

/-- An inward orientation persists on a parameter neighborhood. -/
theorem local_defining_orientation_persists {z : ℝ → Plane} (hz : ContDiff ℝ 1 z)
    {s : ℝ} (hv : deriv z s ≠ 0) {forward : Bool}
    (hs : PositiveLocalDefiningFunction z s forward) :
    ∀ᶠ u in 𝓝 s, PositiveLocalDefiningFunction z u forward := by
  obtain ⟨ρ, hρcd, hρ, hρzero, hside, hzero⟩ := hs
  let n := normalVector (deriv z s)
  have hLcont : ContinuousAt (fun u => (fderiv ℝ ρ (z u)) n) s :=
    ((hρcd.continuousAt_fderiv (by norm_num)).comp hz.continuous.continuousAt).clm_apply
      continuousAt_const
  have hsign : 0 < clockSign forward * (fderiv ℝ ρ (z s)) n := by
    rw [hρ.fderiv]
    cases forward <;> simpa [clockSign, n] using tangentSquare_pos hv
  have hsignnear : ∀ᶠ u in 𝓝 s, 0 < clockSign forward * (fderiv ℝ ρ (z u)) n :=
    (continuousAt_const.mul hLcont).eventually (Ioi_mem_nhds hsign)
  have hdetcont : Continuous (fun u => planarDeterminant (deriv z u) n) :=
    (hz.continuous_deriv_one.fst.mul continuous_const).sub
      (hz.continuous_deriv_one.snd.mul continuous_const)
  have hdetnear : ∀ᶠ u in 𝓝 s, 0 < planarDeterminant (deriv z u) n :=
    hdetcont.continuousAt.eventually (Ioi_mem_nhds (by simpa [n] using tangentSquare_pos hv))
  have hcdnear : ∀ᶠ u in 𝓝 s, ContDiffAt ℝ 1 ρ (z u) :=
    hz.continuous.continuousAt.eventually (hρcd.eventually (by norm_num))
  have hsidenear : ∀ᶠ u in 𝓝 s, ∀ᶠ w in 𝓝 (z u),
      w ∈ periodicInside z ↔ 0 < ρ w :=
    hz.continuous.continuousAt.eventually hside.eventually_nhds
  filter_upwards [hsignnear, hdetnear, hcdnear, hsidenear, hzero.eventually_nhds]
    with u husign hudet hucd huside huzero
  let L := fderiv ℝ ρ (z u)
  have hLd : HasFDerivAt ρ L (z u) := (hucd.differentiableAt (by norm_num)).hasFDerivAt
  have hkernel : L (deriv z u) = 0 := by
    have hcomp := hLd.comp_hasDerivAt u (hz.differentiable (by norm_num) u).hasDerivAt
    have hconst : HasDerivAt (ρ ∘ z) 0 u :=
      (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq huzero
    exact hcomp.unique hconst
  obtain ⟨c, hc, hnormalize⟩ := normalize_positive_annihilator L hkernel hudet forward husign
  refine ⟨fun w => c * ρ w, contDiffAt_const.mul hucd, ?_, ?_, ?_, ?_⟩
  · simpa only [hnormalize] using hLd.const_mul c
  · simp only [huzero.self_of_nhds, mul_zero]
  · simpa only [mul_pos_iff_of_pos_left hc] using huside
  · filter_upwards [huzero] with t ht
    simp only [ht, mul_zero]

/-- The parameters admitting either fixed inward orientation form an open set. -/
theorem local_defining_orientation_isOpen {z : ℝ → Plane} (hz : ContDiff ℝ 1 z)
    (hv : ∀ s, deriv z s ≠ 0) (forward : Bool) :
    IsOpen {s | PositiveLocalDefiningFunction z s forward} := by
  rw [isOpen_iff_mem_nhds]
  intro s hs
  exact local_defining_orientation_persists hz (hv s) hs

/-- A simple regular periodic curve has a single inward orientation. -/
theorem regular_periodic_defining_functions : RegularPeriodicDefiningFunctions := by
  intro z T hT hz hp hi hv
  have htrue := local_defining_orientation_isOpen hz hv true
  have hfalse := local_defining_orientation_isOpen hz hv false
  have hdisj : Disjoint {s | PositiveLocalDefiningFunction z s true}
      {s | PositiveLocalDefiningFunction z s false} := by
    rw [Set.disjoint_left]
    intro s ht hf
    exact local_defining_orientations_disjoint (hv s) ⟨ht, hf⟩
  have hcover : (univ : Set ℝ) ⊆ {s | PositiveLocalDefiningFunction z s true} ∪
      {s | PositiveLocalDefiningFunction z s false} := by
    intro s _
    obtain ⟨forward, hs⟩ := regular_periodic_local_defining_function hT hz hp hi s (hv s)
    cases forward
    · exact Or.inr hs
    · exact Or.inl hs
  have huniform := IsPreconnected.subset_or_subset htrue hfalse hdisj hcover isPreconnected_univ
  have hcoherent (forward : Bool) (hall : ∀ s, PositiveLocalDefiningFunction z s forward) :
      CoherentPeriodicDefiningFunctions z := by
    refine ⟨forward, fun s => ?_⟩
    obtain ⟨ρ, _, hd, hzero, hside, _⟩ := hall s
    exact ⟨ρ, hd, hzero, hside⟩
  rcases huniform with ht | hf
  · exact hcoherent true (fun s => ht (mem_univ s))
  · exact hcoherent false (fun s => hf (mem_univ s))

#print axioms normalize_positive_annihilator
#print axioms local_defining_orientations_disjoint
#print axioms local_defining_orientation_persists
#print axioms regular_periodic_defining_functions

end Hilbert16.BoundaryPassages
