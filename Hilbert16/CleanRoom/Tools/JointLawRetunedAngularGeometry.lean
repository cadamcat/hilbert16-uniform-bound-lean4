import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OneScaleReanchoring
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.OneRateLayers.Pending.OrdinaryCoefficientExists
/-! # Angular geometry with an earlier numerical tuning anchor -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Put a tuning anchor and its uncapped amplitudes on the same
independent path functions. Source: 02-flags.tex:288–336,429–487. -/
def FreePath.withTuning (P : FreePath F) (anchor : ℝ) (after : P.start < anchor)
    (amplitudes : Fin m → Option ℝ) (positive : ∀ i c, amplitudes i = some c → 0 < c) : FreePath F :=
  { P.reanchor anchor after with uncappedAnchor := amplitudes, uncapped_positive := positive }

/-- Put the same angular geometry on a path sharing the independent
free functions and real references. The new path must contain the
rooms and pay the bounds involving its own numerical tuning.
Source: 02-flags.tex:288–305,793–834; 03-separation.tex:91–112,1092–1103. -/
def AngularGeometry.onSharedFreeFunctions {Q : FreePath F} (G : AngularGeometry P)
    (free : Q.freeLog = P.freeLog) (reference : Q.referenceLog = P.referenceLog)
    (start : Q.start ≤ G.commonStart)
    (inside : ∀ sign j, (G.room sign j).domain ⊆ Q.domain)
    (upper : ∀ sign (j : Fin m) (positiveIndex : 0 < j.val) z, z ∈ (G.room sign j).domain →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        G.constant * Q.enteringExceptional j + G.error.value z.re * ((G.determination sign j).scale j z).re)
    (lower : ∀ sign (j : Fin m) (positiveIndex : 0 < j.val) u, (G.room sign j).start < u →
      G.constant < Q.enteringExceptional j →
      Real.exp (Q.enteringExceptional j) * Real.exp (u - Q.anchor) / G.constant ≤
        P.rate ⟨j.val - 1, by omega⟩ u) : AngularGeometry Q := by
  have rates : Q.rate = P.rate := by unfold FreePath.rate; rw [reference]
  exact {
    room := G.room
    commonStart := G.commonStart
    common_start := G.common_start
    path_start := start
    determination := fun sign j =>
      let d := G.determination sign j
      ⟨d.domain, d.domain_open, d.background, d.background_smooth, d.logarithm, d.logarithm_smooth,
        (fun z hz i => by simpa only [free] using d.free_identity z hz i), d.dependency_identity⟩
    domain_inside := G.domain_inside
    path_domain := inside
    sideWeight := G.sideWeight
    sideWeight_positive := G.sideWeight_positive
    sideWeight_large := G.sideWeight_large
    dependency_dominance := G.dependency_dominance
    sidePower := G.sidePower
    sidePower_lower := G.sidePower_lower
    sidePower_upper := G.sidePower_upper
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    constant := G.constant
    constant_positive := G.constant_positive
    bufferPower := G.bufferPower
    error := G.error
    jetOrder := G.jetOrder
    polylogPower := G.polylogPower
    reference_diverges := by simpa only [reference] using G.reference_diverges
    rate_diverges := by simpa only [rates] using G.rate_diverges
    gap_diverges := by simpa only [reference] using G.gap_diverges
    reference_positive := by simpa only [reference] using G.reference_positive
    real_rate_bounds := by simpa only [reference, FreePath.rate] using G.real_rate_bounds
    real_rate_order := by simpa only [reference, FreePath.rate] using G.real_rate_order
    real_gap_bounds := by simpa only [reference, FreePath.rate] using G.real_gap_bounds
    relative_gap_speed := by simpa only [reference, FreePath.rate] using G.relative_gap_speed
    reference_jet_bounds := by simpa only [reference, FreePath.rate] using G.reference_jet_bounds
    gap_jet_bounds := by simpa only [reference, FreePath.rate] using G.gap_jet_bounds
    second_rate_small := by simpa only [rates] using G.second_rate_small
    angular_width := by simpa only [reference, FreePath.rate] using G.angular_width
    angular_real := by simpa only [reference, FreePath.rate] using G.angular_real
    angular_imaginary := by simpa only [reference, FreePath.rate] using G.angular_imaginary
    angular_gap := by simpa only [reference, FreePath.rate] using G.angular_gap
    angular_speed := by simpa only [reference, FreePath.rate] using G.angular_speed
    vertical_real_speed := by simpa only [reference, FreePath.rate] using G.vertical_real_speed
    horizontal_phase := by simpa only [reference, FreePath.rate] using G.horizontal_phase
    free_path_jets := by simpa only [reference, free] using G.free_path_jets
    collar_width_lower := by simpa only [reference, FreePath.rate] using G.collar_width_lower
    collar_width_upper := by simpa only [reference, FreePath.rate] using G.collar_width_upper
    collar_width_quarter := by simpa only [reference, FreePath.rate] using G.collar_width_quarter
    side_width_lower := by simpa only [reference, FreePath.rate] using G.side_width_lower
    rates_positive := by simpa only [reference, FreePath.rate] using G.rates_positive
    good_equation := by simpa only [reference, FreePath.rate] using G.good_equation
    good_phase := G.good_phase
    sideDefining := G.sideDefining
    side_equation := G.side_equation
    side_approximation := G.side_approximation
    good_cost := by simpa only [reference, FreePath.rate, FreePath.scale, FreePath.joinCost, BandDetermination.scale] using G.good_cost
    retained_buffer := by simpa only [reference, FreePath.scale, BandDetermination.scale] using G.retained_buffer
    side_buffer := by simpa only [reference, FreePath.scale, BandDetermination.scale] using G.side_buffer
    later_ratio := G.later_ratio
    later_join_cost := by simpa only [reference, FreePath.rate, FreePath.scale, FreePath.joinCost, BandDetermination.scale] using G.later_join_cost
    exceptional_speed_bound := by simpa only [reference, FreePath.rate, BandDetermination.scale] using upper
    exceptional_large_speed := by simpa only [reference, FreePath.rate] using lower
    entering_boundary := G.entering_boundary
    contours_nested := G.contours_nested
    inward_positive := G.inward_positive
    inward_buffer := by simpa only [reference, FreePath.scale, BandDetermination.scale] using G.inward_buffer
    entering_overlap := G.entering_overlap
    fringe_overlap := G.fringe_overlap
    first_lower := G.first_lower
    root_ray := G.root_ray }

/-- The geometry changes its tuning data using the two bounds that
read the exceptional amplitudes or the tuning anchor. All contours
and determination functions are kept. Source: 02-flags.tex:288–305,793–834;
03-separation.tex:91–112,1092–1103. -/
def AngularGeometry.retuneOfExceptionalBounds (G : AngularGeometry P)
    (anchor : ℝ) (after : P.start < anchor)
    (amplitudes : Fin m → Option ℝ) (positive : ∀ i c, amplitudes i = some c → 0 < c)
    (upper : ∀ sign (j : Fin m) (positiveIndex : 0 < j.val) z, z ∈ (G.room sign j).domain →
      Real.log (2 + P.rate ⟨j.val - 1, by omega⟩ z.re) ≤
        G.constant * (P.withTuning anchor after amplitudes positive).enteringExceptional j +
          G.error.value z.re * ((G.determination sign j).scale j z).re)
    (lower : ∀ sign (j : Fin m) (positiveIndex : 0 < j.val) u, (G.room sign j).start < u →
      G.constant < (P.withTuning anchor after amplitudes positive).enteringExceptional j →
      Real.exp ((P.withTuning anchor after amplitudes positive).enteringExceptional j) *
        Real.exp (u - anchor) / G.constant ≤ P.rate ⟨j.val - 1, by omega⟩ u) :
    AngularGeometry (P.withTuning anchor after amplitudes positive) :=
  G.onSharedFreeFunctions rfl rfl G.path_start G.path_domain upper lower

#print axioms AngularGeometry.onSharedFreeFunctions
#print axioms AngularGeometry.retuneOfExceptionalBounds
end Hilbert16.Blueprint
