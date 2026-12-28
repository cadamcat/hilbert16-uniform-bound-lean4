import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Geometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-! # An angular geometry from geometries at the single columns

The estimates of an angular geometry are read at one real column at a time. When every column has its own
geometry with common constants, and the determinations of these geometries agree near the rooms of their column
with one determination, the rooms of the columns form one geometry for that determination.
Source: `02-flags.tex:581–774`; `03-separation.tex:114–147`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.PackageProofs.RetainedContours
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Geometries at the single columns, with common constants, give one geometry on continuous rooms which have the
contours of these columns, do not go above their upper edges, and do not go below their lower edges; only the first
band may start higher, below the real ray. The determination agrees near the rooms with that of the column. Source: `02-flags.tex:581–774`; `03-separation.tex:114–147`. -/
theorem AngularGeometry.exists_glued {s : ℝ} (base : AngularGeometry P) (S : Bool → Fin m → BandDetermination P)
    (G : ∀ u, s < u → AngularGeometry P) (before : ∀ u hu, (G u hu).commonStart < u)
    (weight : ∀ u hu, (G u hu).sideWeight = base.sideWeight) (power : ∀ u hu, (G u hu).sidePower = base.sidePower)
    (join : ∀ u hu, (G u hu).epsilon = base.epsilon) (constant : ∀ u hu, (G u hu).constant = base.constant)
    (buffer : ∀ u hu, (G u hu).bufferPower = base.bufferPower) (error : ∀ u hu, (G u hu).error = base.error)
    (jet : ∀ u hu, (G u hu).jetOrder = base.jetOrder) (polylog : ∀ u hu, (G u hu).polylogPower = base.polylogPower)
    (pathStart : P.start ≤ s) (B : (sign : Bool) → Fin m → BandRoom sign) (starts : ∀ sign j, (B sign j).start = s)
    (agrees : ∀ sign j u (hu : s < u), ((G u hu).room sign j).lower u ≤ (B sign j).lower u ∧
      (B sign j).good u = ((G u hu).room sign j).good u ∧ (B sign j).side u = ((G u hu).room sign j).side u ∧
      (B sign j).upper u ≤ ((G u hu).room sign j).upper u ∧
      (B sign j).collarWidth u = ((G u hu).room sign j).collarWidth u ∧
      (B sign j).sideWidth u = ((G u hu).room sign j).sideWidth u)
    (lowers : ∀ sign j u (hu : s < u), (0 < j.val → (B sign j).lower u = ((G u hu).room sign j).lower u) ∧
      (j.val = 0 → (B sign j).lower u < 0))
    (inside : ∀ sign j, (B sign j).domain ⊆ (S sign j).domain)
    (same : ∀ sign j z, z ∈ (B sign j).domain → ∀ (hz : s < z.re) i, j ≤ i →
      ((G z.re hz).determination sign j).logarithm i =ᶠ[𝓝 z] (S sign j).logarithm i)
    (horizontal : ∀ sign j, ∃ c U : ℝ, ∀ z, z ∈ (B sign j).domain → U < z.re →
      |fderiv ℝ (fun w => ((S sign j).logarithm j w).im) z 1| ≤ Real.exp (c * P.referenceLog j z.re)) :
    ∃ G₁ : AngularGeometry P, G₁.room = B ∧ G₁.commonStart = s ∧ G₁.determination = S ∧
      G₁.sideWeight = base.sideWeight ∧ G₁.sidePower = base.sidePower ∧ G₁.epsilon = base.epsilon ∧
      G₁.constant = base.constant ∧ G₁.bufferPower = base.bufferPower ∧ G₁.error = base.error ∧
      G₁.jetOrder = base.jetOrder ∧ G₁.polylogPower = base.polylogPower := by
  have move : ∀ (u : ℝ) (hu : s < u) (v : ℝ) (hv : s < v), v = u → G v hv = G u hu := by
    rintro u hu v hv rfl; rfl
  have started (sign : Bool) (j : Fin m) (u : ℝ) (hu : s < u) : ((G u hu).room sign j).start < u := by
    rw [(G u hu).common_start]; exact before u hu
  have after {sign : Bool} {j : Fin m} {u : ℝ} (hu : (B sign j).start < u) : s < u := starts sign j ▸ hu
  have late {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) : s < z.re := after hz.1
  have domain {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) :
      z ∈ ((G z.re (late hz)).room sign j).domain := by
    obtain ⟨lo, _, _, hi, _, _⟩ := agrees sign j z.re (late hz)
    exact ⟨started sign j _ (late hz), lo.trans_lt hz.2.1, hz.2.2.trans_le hi⟩
  have collar {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).collar) :
      z ∈ ((G z.re (late hz.1)).room sign j).collar := by
    obtain ⟨_, good, _, _, width, _⟩ := agrees sign j z.re (late hz.1)
    refine ⟨domain hz.1, ?_⟩
    have h : |signedHeight sign z - (B sign j).good z.re| < (B sign j).collarWidth z.re := hz.2
    change |signedHeight sign z - ((G z.re (late hz.1)).room sign j).good z.re| < ((G z.re (late hz.1)).room sign j).collarWidth z.re
    rw [← good, ← width]
    exact h
  have fringe {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).fringe) :
      z ∈ ((G z.re (late hz.1)).room sign j).fringe := by
    obtain ⟨_, good, side, _, width, _⟩ := agrees sign j z.re (late hz.1)
    have h : (B sign j).good z.re - (B sign j).collarWidth z.re < signedHeight sign z ∧
      signedHeight sign z ≤ (B sign j).side z.re := hz.2
    exact ⟨domain hz.1, by linarith [h.1], by linarith [h.2]⟩
  have log {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) {i : Fin m} (hi : j ≤ i) :
      ((G z.re (late hz)).determination sign j).logarithm i z = (S sign j).logarithm i z :=
    (same sign j z hz (late hz) i hi).eq_of_nhds
  have imaginary {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) {i : Fin m} (hi : j ≤ i) :
      fderiv ℝ (fun w => (((G z.re (late hz)).determination sign j).logarithm i w).im) z =
        fderiv ℝ (fun w => ((S sign j).logarithm i w).im) z :=
    Filter.EventuallyEq.fderiv_eq ((same sign j z hz (late hz) i hi).mono fun w h => by simp only [h])
  have real {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) {i : Fin m} (hi : j ≤ i) :
      fderiv ℝ (fun w => (((G z.re (late hz)).determination sign j).logarithm i w).re) z =
        fderiv ℝ (fun w => ((S sign j).logarithm i w).re) z :=
    Filter.EventuallyEq.fderiv_eq ((same sign j z hz (late hz) i hi).mono fun w h => by simp only [h])
  have scale {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) {i : Fin m} (hi : j ≤ i) :
      ((G z.re (late hz)).determination sign j).scale i z = (S sign j).scale i z := by
    simp only [BandDetermination.scale, log hz hi]
  have later {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) :
      ∑ i ∈ Finset.univ.filter (j < ·), (((G z.re (late hz)).determination sign j).scale i z).re =
        ∑ i ∈ Finset.univ.filter (j < ·), ((S sign j).scale i z).re :=
    Finset.sum_congr rfl fun i hi => by rw [scale hz (Finset.mem_filter.mp hi).2.le]
  have barrier {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (B sign j).domain) (A K : ℝ) :
      ((G z.re (late hz)).determination sign j).barrier j A K z = (S sign j).barrier j A K z := by
    have sums : ∑ i ∈ Finset.univ.filter (j < ·), ((G z.re (late hz)).determination sign j).scale i z =
        ∑ i ∈ Finset.univ.filter (j < ·), (S sign j).scale i z :=
      Finset.sum_congr rfl fun i hi => scale hz (Finset.mem_filter.mp hi).2.le
    simp only [BandDetermination.barrier, scale hz le_rfl, log hz le_rfl, sums]
  have hit (sign : Bool) (j : Fin m) {u : ℝ} (hu : s < u) {t : ℝ} (low : (B sign j).lower u < t)
      (high : t < (B sign j).upper u) : atHeight sign u t ∈ (B sign j).domain := by
    change (B sign j).start < (atHeight sign u t).re ∧ (B sign j).lower (atHeight sign u t).re <
      signedHeight sign (atHeight sign u t) ∧ signedHeight sign (atHeight sign u t) < (B sign j).upper (atHeight sign u t).re
    rw [atHeight_re, signedHeight_atHeight, starts]
    exact ⟨hu, low, high⟩
  have shape (sign : Bool) (j : Fin m) {u : ℝ} (hu : s < u) :
      (B sign j).lower u < (B sign j).good u - (B sign j).collarWidth u ∧
        (B sign j).good u + (B sign j).collarWidth u < (B sign j).side u - (B sign j).sideWidth u ∧
        (B sign j).side u + (B sign j).sideWidth u < (B sign j).upper u ∧
        0 < (B sign j).collarWidth u ∧ 0 < (B sign j).sideWidth u ∧ 0 < (B sign j).good u := by
    have h : (B sign j).start < u := (starts sign j).symm ▸ hu
    exact ⟨((B sign j).ordered u h).1, ((B sign j).ordered u h).2.1, ((B sign j).ordered u h).2.2,
      (B sign j).collar_positive u h, (B sign j).side_positive u h, ((B sign j).collar_small u h).1⟩
  have goodHit (sign : Bool) (j : Fin m) {u : ℝ} (hu : s < u) : atHeight sign u ((B sign j).good u) ∈ (B sign j).domain := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := shape sign j hu
    exact hit sign j hu (by linarith) (by linarith)
  have sideHit (sign : Bool) (j : Fin m) {u : ℝ} (hu : s < u) : atHeight sign u ((B sign j).side u) ∈ (B sign j).domain := by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := shape sign j hu
    exact hit sign j hu (by linarith) (by linarith)
  have logAt (sign : Bool) (j : Fin m) {u : ℝ} (hu : s < u) {t : ℝ} (hz : atHeight sign u t ∈ (B sign j).domain) :
      ((G u hu).determination sign j).logarithm j (atHeight sign u t) = (S sign j).logarithm j (atHeight sign u t) := by
    rw [← move u hu _ (late hz) (atHeight_re sign u t)]
    exact log hz le_rfl
  let defining : Bool → Fin m → ℂ → ℂ := fun sign j z =>
    if h : s < z.re then (G z.re h).sideDefining sign j z else 0
  have definingAt {sign : Bool} {j : Fin m} {z : ℂ} (h : s < z.re) : defining sign j z = (G z.re h).sideDefining sign j z :=
    dif_pos h
  have nested (sign : Bool) (j : Fin m) (h : j.val + 1 < m) (u : ℝ) (hu : s < u) :
      (B sign j).side u + (B sign j).sideWidth u <
        (B sign ⟨j.val + 1, h⟩).good u - (B sign ⟨j.val + 1, h⟩).collarWidth u := by
    obtain ⟨_, _, side, _, _, sideWidth⟩ := agrees sign j u hu
    obtain ⟨_, good, _, _, width, _⟩ := agrees sign ⟨j.val + 1, h⟩ u hu
    rw [side, sideWidth, good, width]
    exact (G u hu).contours_nested sign j h u (before u hu)
  have entering (sign : Bool) (j : Fin m) (h : 0 < j.val) (u : ℝ) (hu : s < u) :
      (B sign j).lower u = (B sign ⟨j.val - 1, by omega⟩).good u - (B sign ⟨j.val - 1, by omega⟩).collarWidth u := by
    obtain ⟨_, good, _, _, width, _⟩ := agrees sign ⟨j.val - 1, by omega⟩ u hu
    rw [(lowers sign j u hu).1 h, good, width]
    exact (G u hu).entering_boundary sign j h u (before u hu)
  refine ⟨{
    room := B
    commonStart := s
    common_start := starts
    path_start := pathStart
    determination := S
    domain_inside := inside
    path_domain := fun sign j z hz => (G z.re (late hz)).path_domain sign j (domain hz)
    sideWeight := base.sideWeight
    sideWeight_positive := base.sideWeight_positive
    sideWeight_large := base.sideWeight_large
    dependency_dominance := base.dependency_dominance
    sidePower := base.sidePower
    sidePower_lower := base.sidePower_lower
    sidePower_upper := base.sidePower_upper
    epsilon := base.epsilon
    epsilon_positive := base.epsilon_positive
    constant := base.constant
    constant_positive := base.constant_positive
    bufferPower := base.bufferPower
    error := base.error
    jetOrder := base.jetOrder
    polylogPower := base.polylogPower
    reference_diverges := base.reference_diverges
    rate_diverges := base.rate_diverges
    gap_diverges := base.gap_diverges
    reference_positive := fun sign j i u hu =>
      (G u (after hu)).reference_positive sign j i u (started sign j u (after hu))
    real_rate_bounds := fun sign j i u hu => by
      simpa only [constant, polylog] using (G u (after hu)).real_rate_bounds sign j i u (started sign j u (after hu))
    real_rate_order := fun sign j i l u hu il =>
      (G u (after hu)).real_rate_order sign j i l u (started sign j u (after hu)) il
    real_gap_bounds := fun sign j i l u hu il => by
      simpa only [constant, polylog] using (G u (after hu)).real_gap_bounds sign j i l u (started sign j u (after hu)) il
    relative_gap_speed := fun sign j i h u hu => by
      simpa only [constant] using (G u (after hu)).relative_gap_speed sign j i h u (started sign j u (after hu))
    reference_jet_bounds := fun sign j i r u hr hN hu => by
      simpa only [constant, polylog] using (G u (after hu)).reference_jet_bounds sign j i r u hr
        (by rw [jet]; exact hN) (started sign j u (after hu))
    gap_jet_bounds := fun sign j i l r u il hr hN hu => by
      simpa only [constant, polylog] using (G u (after hu)).gap_jet_bounds sign j i l r u il hr
        (by rw [jet]; exact hN) (started sign j u (after hu))
    second_rate_small := fun sign j i u hu => by
      simpa only [error] using (G u (after hu)).second_rate_small sign j i u (started sign j u (after hu))
    angular_width := fun sign j z hz => by
      simpa only [constant] using (G z.re (late hz)).angular_width sign j z (domain hz)
    angular_real := fun sign j i z ji hz => by
      have h := (G z.re (late hz)).angular_real sign j i z ji (domain hz)
      rwa [log hz ji, error] at h
    angular_imaginary := fun sign j i z ji hz => by
      have h := (G z.re (late hz)).angular_imaginary sign j i z ji (domain hz)
      rwa [log hz ji, error] at h
    angular_gap := fun sign j i l z ji il hz => by
      have h := (G z.re (late hz)).angular_gap sign j i l z ji il (domain hz)
      rwa [log hz ji, log hz (ji.trans il.le), error] at h
    angular_speed := fun sign j i z ji hz => by
      have h := (G z.re (late hz)).angular_speed sign j i z ji (domain hz)
      rwa [imaginary hz ji, error] at h
    vertical_real_speed := fun sign j i z ji hz => by
      have h := (G z.re (late hz)).vertical_real_speed sign j i z ji (domain hz)
      rwa [real hz ji, error] at h
    horizontal_phase := horizontal
    free_path_jets := fun sign j l r z jl hr hz => by
      simpa only [constant] using (G z.re (late hz)).free_path_jets sign j l r z jl (by rw [jet]; exact hr) (domain hz)
    collar_width_lower := fun sign j u hu => by
      rw [(agrees sign j u (after hu)).2.2.2.2.1]
      simpa only [constant, join] using (G u (after hu)).collar_width_lower sign j u (started sign j u (after hu))
    collar_width_upper := fun sign j u hu => by
      rw [(agrees sign j u (after hu)).2.2.2.2.1]
      simpa only [constant, join] using (G u (after hu)).collar_width_upper sign j u (started sign j u (after hu))
    collar_width_quarter := fun sign j u hu => by
      rw [(agrees sign j u (after hu)).2.2.2.2.1]
      simpa only [join] using (G u (after hu)).collar_width_quarter sign j u (started sign j u (after hu))
    side_width_lower := fun sign j u hu => by
      rw [(agrees sign j u (after hu)).2.2.2.2.2]
      simpa only [constant, buffer] using (G u (after hu)).side_width_lower sign j u (started sign j u (after hu))
    rates_positive := fun sign j u hu => (G u (after hu)).rates_positive sign j u (started sign j u (after hu))
    good_equation := fun sign j u hu => by
      have h := (G u (after hu)).good_equation sign j u (started sign j u (after hu))
      rwa [← (agrees sign j u (after hu)).2.1, logAt sign j (after hu) (goodHit sign j (after hu)), join] at h
    good_phase := fun sign j u hu => by
      have h := (G u (after hu)).good_phase sign j u (started sign j u (after hu))
      rwa [← (agrees sign j u (after hu)).2.1, logAt sign j (after hu) (goodHit sign j (after hu))] at h
    sideDefining := defining
    side_equation := fun sign j u hu => by
      have h := (G u (after hu)).side_equation sign j u (started sign j u (after hu))
      rw [← (agrees sign j u (after hu)).2.2.1] at h
      have here := late (sideHit sign j (after hu))
      rw [definingAt here, move u (after hu) _ here (atHeight_re sign u _)]
      exact h
    side_approximation := fun sign j z hz => by
      have h := (G z.re (late hz)).side_approximation sign j z (domain hz)
      rwa [← definingAt (late hz), barrier hz, weight, power, error] at h
    good_cost := fun sign j z hz => by
      have h := (G z.re (late hz.1)).good_cost sign j z (collar hz)
      rwa [scale hz.1 le_rfl, constant, join] at h
    retained_buffer := fun sign j i z ji hz => by
      have h := (G z.re (late hz)).retained_buffer sign j i z ji (domain hz)
      rwa [scale hz ji, buffer] at h
    side_buffer := fun sign j z hz => by
      have h := (G z.re (late hz.1)).side_buffer sign j z (fringe hz)
      rwa [later hz.1, scale hz.1 le_rfl, constant, weight, power] at h
    later_ratio := fun sign j i l z ji il hz => by
      have h := (G z.re (late hz.1)).later_ratio sign j i l z ji il (fringe hz)
      rwa [scale hz.1 ji.le, scale hz.1 (ji.trans il).le, error] at h
    later_join_cost := fun sign j i z ji hz => by
      have h := (G z.re (late hz.1)).later_join_cost sign j i z ji (collar hz)
      rwa [scale hz.1 ji.le, error] at h
    exceptional_speed_bound := fun sign j h z hz => by
      have h' := (G z.re (late hz)).exceptional_speed_bound sign j h z (domain hz)
      rwa [scale hz le_rfl, error, constant] at h'
    exceptional_large_speed := fun sign j h u hu hc => by
      have h' := (G u (after hu)).exceptional_large_speed sign j h u (started sign j u (after hu)) (by rw [constant]; exact hc)
      rwa [constant] at h'
    entering_boundary := entering
    contours_nested := nested
    inward_positive := fun sign j z hz hp => by
      rw [(agrees sign j z.re (late hz)).2.2.1] at hp
      rw [definingAt (late hz)]
      exact (G z.re (late hz)).inward_positive sign j z (domain hz) hp
    inward_buffer := fun sign j z hz hp => by
      rw [(agrees sign j z.re (late hz)).2.2.1] at hp
      have h := (G z.re (late hz)).inward_buffer sign j z (domain hz) hp
      rwa [later hz, scale hz le_rfl, constant, weight, power] at h
    entering_overlap := fun sign j h z hz => ?_
    fringe_overlap := fun sign j h z hz => ?_
    root_ray := fun j root sign u hu => ?_
    first_lower := fun j root sign u hu => by
      have h := (G u hu).first_lower j root sign u (before u hu)
      rw [(agrees (!sign) j u hu).2.1]
      linarith [(agrees sign j u hu).1] }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hz' := late hz.1
    let i : Fin m := ⟨j.val - 1, by omega⟩
    have next : i.val + 1 < m := by dsimp only [i]; omega
    have same : (⟨i.val + 1, next⟩ : Fin m) = j := Fin.ext (by dsimp only [i]; omega)
    have step := nested sign i next z.re hz'
    rw [same] at step
    obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := shape sign i hz'
    obtain ⟨k₁, k₂, k₃, k₄, k₅, _⟩ := shape sign j hz'
    have close := (abs_lt.mp hz.2)
    refine ⟨(starts sign j).symm ▸ hz', ?_, ?_⟩
    · rw [entering sign j h z.re hz']
      linarith [close.1]
    · linarith [close.2]
  · have hz' := late hz.1
    have step := nested sign j h z.re hz'
    obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := shape sign j hz'
    obtain ⟨k₁, k₂, k₃, k₄, k₅, _⟩ := shape sign ⟨j.val + 1, h⟩ hz'
    refine ⟨(starts sign _).symm ▸ hz', ?_, ?_⟩
    · rw [entering sign ⟨j.val + 1, h⟩ (Nat.succ_pos _) z.re hz']
      exact hz.2.1
    · linarith [hz.2.2]
  · have hu' := after hu
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := shape sign j hu'
    have ray := (G u hu').root_ray j root sign u (started sign j u hu')
    have low := ray.2.1
    have zero : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
    refine ⟨hu, ?_, ?_⟩
    · rw [Complex.ofReal_re, zero]
      exact (lowers sign j u hu').2 root
    · rw [zero, Complex.ofReal_re]
      linarith

#print axioms AngularGeometry.exists_glued

end Hilbert16.CleanRoom
