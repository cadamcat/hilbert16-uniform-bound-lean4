import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RawLogarithms
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.RetainedContours.Construction.Rooms
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Root Narrowing1

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Raise only the root lower boundary, using the opposite root good
contour to retain a common neighborhood of the real ray. -/
noncomputable def rootClippedRoom (geometry : AngularGeometry P)
    (sign : Bool) (j : Fin m) : BandRoom sign :=
  { geometry.room sign j with
    lower := fun u => if j.val = 0 then
      max ((geometry.room sign j).lower u) (-(geometry.room (!sign) j).good u / 4)
      else (geometry.room sign j).lower u
    continuous_lower := by
      by_cases hj : j.val = 0
      · simpa only [hj, ite_true, Pi.neg_apply] using (geometry.room sign j).continuous_lower.max
          ((geometry.room (!sign) j).continuous_good.neg.div_const 4)
      · simpa only [hj, ite_false] using (geometry.room sign j).continuous_lower
    ordered := by
      intro u hu
      obtain ⟨hlower, hmiddle, hupper⟩ := (geometry.room sign j).ordered u hu
      refine ⟨?_, hmiddle, hupper⟩
      split_ifs with hj
      · apply max_lt hlower
        have hopen : (geometry.room (!sign) j).start < u := by
          rwa [geometry.common_start] at hu ⊢
        obtain ⟨hgood, hwidth⟩ := (geometry.room sign j).collar_small u hu
        have hopgood := ((geometry.room (!sign) j).collar_small u hopen).1
        linarith
      · exact hlower }

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every clipped room stays in its original room. -/
theorem rootClippedRoom_domain_subset (geometry : AngularGeometry P)
    (sign : Bool) (j : Fin m) :
    (rootClippedRoom geometry sign j).domain ⊆ (geometry.room sign j).domain := by
  rintro z ⟨hstart, hlower, hupper⟩
  refine ⟨hstart, ?_, hupper⟩
  change (if j.val = 0 then _ else _) < signedHeight sign z at hlower
  split_ifs at hlower with hj
  · exact (le_max_left _ _).trans_lt hlower
  · exact hlower

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Clipping retains every original point at nonnegative signed height. -/
theorem mem_rootClippedRoom_of_nonneg (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (geometry.room sign j).domain)
    (hheight : 0 ≤ signedHeight sign z) :
    z ∈ (rootClippedRoom geometry sign j).domain := by
  refine ⟨hz.1, ?_, hz.2.2⟩
  change (if j.val = 0 then _ else _) < signedHeight sign z
  split_ifs with hj
  · apply max_lt hz.2.1
    have hopen : (geometry.room (!sign) j).start < z.re := by
      have hstart := hz.1
      rwa [geometry.common_start] at hstart ⊢
    have hgood := ((geometry.room (!sign) j).collar_small z.re hopen).1
    linarith
  · exact hz.2.1

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- All selected collars are exactly preserved by the root clipping. -/
theorem rootClippedRoom_collar (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) :
    (rootClippedRoom geometry sign j).collar = (geometry.room sign j).collar := by
  ext z
  constructor
  · rintro ⟨hz, hcollar⟩
    exact ⟨rootClippedRoom_domain_subset geometry sign j hz, hcollar⟩
  · rintro ⟨hz, hcollar⟩
    refine ⟨mem_rootClippedRoom_of_nonneg geometry hz ?_, hcollar⟩
    obtain ⟨hgood, hwidth⟩ := (geometry.room sign j).collar_small z.re hz.1
    have hleft := (abs_lt.mp hcollar).1
    linarith

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The original owning fringes are exactly preserved as well. -/
theorem rootClippedRoom_fringe (geometry : AngularGeometry P) (sign : Bool) (j : Fin m) :
    (rootClippedRoom geometry sign j).fringe = (geometry.room sign j).fringe := by
  ext z
  constructor
  · rintro ⟨hz, hfringe⟩
    exact ⟨rootClippedRoom_domain_subset geometry sign j hz, hfringe⟩
  · rintro ⟨hz, hfringe⟩
    refine ⟨mem_rootClippedRoom_of_nonneg geometry hz ?_, hfringe⟩
    obtain ⟨hgood, hwidth⟩ := (geometry.room sign j).collar_small z.re hz.1
    linarith [hfringe.1]

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Positive-index rooms keep their complete original domains. -/
theorem rootClippedRoom_domain_of_pos (geometry : AngularGeometry P)
    (sign : Bool) {j : Fin m} (hj : 0 < j.val) :
    (rootClippedRoom geometry sign j).domain = (geometry.room sign j).domain := by
  ext z
  simp only [BandRoom.domain, rootClippedRoom, ne_of_gt hj, ite_false]

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The clipped rooms retain all quantitative angular data. -/
noncomputable def rootClippedGeometry (geometry : AngularGeometry P) : AngularGeometry P :=
  { geometry with
    room := rootClippedRoom geometry
    domain_inside := fun sign j z hz =>
      geometry.domain_inside sign j (rootClippedRoom_domain_subset geometry sign j hz)
    path_domain := fun sign j z hz =>
      geometry.path_domain sign j (rootClippedRoom_domain_subset geometry sign j hz)
    angular_width := fun sign j z hz =>
      geometry.angular_width sign j z (rootClippedRoom_domain_subset geometry sign j hz)
    angular_real := fun sign j i z hji hz =>
      geometry.angular_real sign j i z hji (rootClippedRoom_domain_subset geometry sign j hz)
    angular_imaginary := fun sign j i z hji hz =>
      geometry.angular_imaginary sign j i z hji (rootClippedRoom_domain_subset geometry sign j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      geometry.angular_gap sign j i l z hji hil (rootClippedRoom_domain_subset geometry sign j hz)
    angular_speed := fun sign j i z hji hz =>
      geometry.angular_speed sign j i z hji (rootClippedRoom_domain_subset geometry sign j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      geometry.vertical_real_speed sign j i z hji (rootClippedRoom_domain_subset geometry sign j hz)
    horizontal_phase := fun sign j => (geometry.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (rootClippedRoom_domain_subset geometry sign j hz) hU
    free_path_jets := fun sign j l r z hji hr hz =>
      geometry.free_path_jets sign j l r z hji hr (rootClippedRoom_domain_subset geometry sign j hz)
    side_approximation := fun sign j z hz =>
      geometry.side_approximation sign j z (rootClippedRoom_domain_subset geometry sign j hz)
    good_cost := by
      intro sign j z hz
      exact geometry.good_cost sign j z (by rwa [rootClippedRoom_collar] at hz)
    retained_buffer := fun sign j i z hji hz =>
      geometry.retained_buffer sign j i z hji (rootClippedRoom_domain_subset geometry sign j hz)
    side_buffer := by
      intro sign j z hz
      exact geometry.side_buffer sign j z (by rwa [rootClippedRoom_fringe] at hz)
    later_ratio := by
      intro sign j i l z hji hil hz
      exact geometry.later_ratio sign j i l z hji hil (by rwa [rootClippedRoom_fringe] at hz)
    later_join_cost := by
      intro sign j i z hji hz
      exact geometry.later_join_cost sign j i z hji (by rwa [rootClippedRoom_collar] at hz)
    exceptional_speed_bound := fun sign j h z hz =>
      geometry.exceptional_speed_bound sign j h z (rootClippedRoom_domain_subset geometry sign j hz)
    entering_boundary := by
      intro sign j hj u hu
      simpa only [rootClippedRoom, ne_of_gt hj, ite_false] using
        geometry.entering_boundary sign j hj u hu
    inward_positive := fun sign j z hz hside =>
      geometry.inward_positive sign j z (rootClippedRoom_domain_subset geometry sign j hz) hside
    inward_buffer := fun sign j z hz hside =>
      geometry.inward_buffer sign j z (rootClippedRoom_domain_subset geometry sign j hz) hside
    entering_overlap := by
      intro sign j hj z hz
      rw [rootClippedRoom_domain_of_pos geometry sign hj]
      exact geometry.entering_overlap sign j hj (by rwa [rootClippedRoom_collar] at hz)
    fringe_overlap := by
      intro sign j hj z hz
      rw [rootClippedRoom_domain_of_pos geometry sign (show 0 < j.val + 1 by omega)]
      exact geometry.fringe_overlap sign j hj (by rwa [rootClippedRoom_fringe] at hz)
    first_lower := by
      intro j hj sign u hu
      have hopen : (geometry.room (!sign) j).start < u := by
        rw [geometry.common_start]; exact hu
      have hgood := ((geometry.room (!sign) j).collar_small u hopen).1
      change -(if j.val = 0 then
          max ((geometry.room sign j).lower u) (-(geometry.room (!sign) j).good u / 4)
          else (geometry.room sign j).lower u) ≤ (geometry.room (!sign) j).good u
      rw [if_pos hj]
      have hmax := le_max_right ((geometry.room sign j).lower u)
        (-(geometry.room (!sign) j).good u / 4)
      linarith
    root_ray := by
      intro j hj sign u hu
      exact mem_rootClippedRoom_of_nonneg geometry (geometry.root_ray j hj sign u hu)
        (by simp [signedHeight]) }

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Clipping the two root boundaries is an actual finite angular
narrowing at every coupling depth, with all inner joins unchanged. -/
noncomputable def rootClippedNarrowing (geometry : AngularGeometry P) (p : Fin m) :
    AngularNarrowing geometry p where
  geometry := rootClippedGeometry geometry
  domains := rootClippedRoom_domain_subset geometry
  logarithms := fun _ _ => rfl
  backgrounds := fun _ _ => rfl
  weight := le_rfl
  power := le_rfl
  inner_epsilon := fun _ _ => rfl
  inner_joins := fun _ _ _ _ _ _ => rfl
  inner_rooms := fun _ _ _ _ _ _ => ⟨rfl, rfl⟩
  coupled_subset := by
    rintro sign z ⟨j, hj, hz, hstop⟩
    exact ⟨j, hj, rootClippedRoom_domain_subset geometry sign j hz, hstop⟩

end

section

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Every later entering boundary lies above a quarter of the root good
height. This separates all nonroot rooms from the central overlap. -/
theorem root_quarter_lt_nonroot_lower (geometry : AngularGeometry P)
    (sign : Bool) {root j : Fin m} (hroot : root.val = 0) (hj : 0 < j.val)
    {u : ℝ} (hu : geometry.commonStart < u) :
    (geometry.room sign root).good u / 4 < (geometry.room sign j).lower u := by
  let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
  have henter := geometry.entering_boundary sign j hj u hu
  change (geometry.room sign j).lower u =
    (geometry.room sign prev).good u - (geometry.room sign prev).collarWidth u at henter
  rw [henter]
  have hstart : (geometry.room sign root).start < u := by rwa [geometry.common_start]
  obtain ⟨hgood, hsmall⟩ := (geometry.room sign root).collar_small u hstart
  by_cases heq : prev = root
  · rw [heq]
    linarith
  · have hlt : root < prev := by
      have hne : prev.val ≠ root.val := fun h => heq (Fin.ext h)
      change root.val < prev.val
      omega
    have hsep := collar_edges_separated geometry sign hu hlt
    have hwidth := (geometry.room sign root).collar_positive u hstart
    linarith

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
