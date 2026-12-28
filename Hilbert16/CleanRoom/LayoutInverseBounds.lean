import Mathlib.Tactic.Linarith
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.InverseScaleBounds
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InverseMargin
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.EliminationNumerics.QuantitativeInverse
/-! # Power-sized inverse neighborhoods of the physical layout -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}

/-- Choose the inverse and image powers from the forward and lower-inverse
powers. Each member then uses its own square map and record map on its
prescribed source ball, starting at its own sufficiently far index. The
inverse gives the correction and inverse-jet bounds on the power-sized image.
Source lines `05-elimination.tex:184–229,383–388,580–588,649–668`. -/
theorem boundsAt_of_forward (order radiusPower jacobianPower : ℕ) (forwardPower recordPower : ℕ → ℕ) :
    ∃ powers : Powers, powers.availableSource = radiusPower ∧
      radiusPower < powers.inverseSource ∧
      ∀ {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
        {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
        {source : RootCertificate P A} {X I E : Endpoint source}
        {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
        (time : ℕ → ℕ) (point : ℕ → Space (X.n + e)) (ρ : ℕ → ℝ)
        (radiusConstant forwardConstant recordConstant : ℝ) (start : ℕ),
      Tendsto ρ atTop (𝓝 0) → (∀ q ≥ start, 0 < ρ q ∧ ρ q ≤ 1) →
      0 < radiusConstant → 0 < forwardConstant →
      (∀ q ≥ start, ball (point q) (radiusConstant * ρ q ^ radiusPower) ⊆ L.domain (time q)) →
      (∀ q ≥ start, ContDiffOn ℝ (max order 2) (L.square (time q))
        (ball (point q) (radiusConstant * ρ q ^ radiusPower))) →
      (∀ q ≥ start, (fderiv ℝ (L.square (time q)) (point q)).IsInvertible) →
      (∀ q ≥ start, ‖(fderiv ℝ (L.square (time q)) (point q)).inverse‖ ≤
        forwardConstant * (ρ q ^ jacobianPower)⁻¹) →
      (∀ q ≥ start, ∀ x ∈ ball (point q) (radiusConstant * ρ q ^ radiusPower),
        ∀ j, 1 ≤ j → j ≤ max order 2 →
          ‖iteratedFDeriv ℝ j (L.square (time q)) x‖ ≤ forwardConstant * (ρ q ^ forwardPower j)⁻¹ ∧
          ‖iteratedFDeriv ℝ j (L.output (time q)) x‖ ≤ recordConstant * (ρ q ^ recordPower j)⁻¹) →
      L.boundsAt time point ρ order powers none := by
  let k := max order 1
  have kPositive : 1 ≤ k := le_max_right _ _
  have smoothOrder : max k 2 = max order 2 := by dsimp only [k]; omega
  have smoothOrderLe : (k : ℕ∞ω) ≤ max (order : ℕ∞ω) 2 := by
    by_cases zero : order = 0
    · have one : k = 1 := by simp [k, zero]
      rw [one]
      exact (show (1 : ℕ∞ω) ≤ 2 by exact_mod_cast (show (1 : ℕ) ≤ 2 by decide)).trans
        (le_max_right _ _)
    · have same : k = order := max_eq_left (by omega)
      rw [same]
      exact le_max_left _ _
  obtain ⟨inversePower, imagePower, derivativePower, inverseExists⟩ :=
    Hilbert16.Blueprint.Packages.quantitative_local_inverse_proof k radiusPower jacobianPower
      forwardPower kPositive
  let p : Powers := ⟨radiusPower, jacobianPower, forwardPower, recordPower, inversePower,
    imagePower, derivativePower⟩
  refine ⟨p.shrink radiusPower, rfl, p.shrink_margin _, ?_⟩
  intro T m freeCount n F b P A source X I E C e r L time point ρ radiusConstant forwardConstant recordConstant start decay unit
    radiusPositive forwardPositive sourceRoom smooth invertible inverseBound forwardBound
  refine boundsAt_shrink (p := p) ?_ (eventually_atTop.mpr ⟨start, unit⟩) le_rfl
  let shift (q : ℕ) := q + start
  have far (q : ℕ) : start ≤ shift q := Nat.le_add_left _ _
  let shifted : NumericalWidth := {
    value := ρ ∘ shift
    positive := fun q => (unit _ (far q)).1
    small := fun q => (unit _ (far q)).2
    tends_zero := decay.comp (tendsto_add_atTop_nat start) }
  let input : InverseScaleBounds shifted ((L.square ∘ time) ∘ shift) (point ∘ shift)
      k radiusPower jacobianPower forwardPower := {
    domain := fun q => ball (point (shift q)) (radiusConstant * ρ (shift q) ^ radiusPower)
    domain_open := fun _ => isOpen_ball
    sourceConstant := radiusConstant
    sourceConstant_positive := radiusPositive
    source_room := fun _ => Set.Subset.rfl
    smooth := fun q => (smooth _ (far q)).of_le (max_le smoothOrderLe (le_max_right _ _))
    linearization := fun q => (invertible _ (far q)).choose
    derivative := fun q => (invertible _ (far q)).choose_spec.symm
    constant := forwardConstant
    constant_positive := forwardPositive
    inverse_bound := fun q => by
      rw [← ContinuousLinearMap.inverse_equiv (invertible _ (far q)).choose,
        (invertible _ (far q)).choose_spec]
      exact inverseBound _ (far q)
    forward_bound := fun q j low high x inside =>
      (forwardBound _ (far q) x inside j low (smoothOrder ▸ high)).1 }
  obtain ⟨sourceConstant, imageConstant, inverseConstant, sourcePositive, imagePositive,
    inversePositive, inverseOnTail⟩ := inverseExists _ shifted ((L.square ∘ time) ∘ shift) (point ∘ shift) input
  let K := max (2 * forwardConstant) (max recordConstant inverseConstant)
  have correctionLe : 2 * forwardConstant ≤ K := le_max_left _ _
  have forwardLe : forwardConstant ≤ K := (by linarith : forwardConstant ≤ 2 * forwardConstant).trans correctionLe
  have recordLe : recordConstant ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have inverseLe : inverseConstant ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have KPositive : 0 < K := inversePositive.trans_le inverseLe
  refine ⟨radiusConstant, sourceConstant, imageConstant, K, radiusPositive, sourcePositive,
    imagePositive, KPositive, ?_⟩
  obtain ⟨offset, after⟩ := eventually_atTop.mp inverseOnTail
  refine eventually_atTop.mpr ⟨offset + start, fun q hq => ?_⟩
  have qFar : start ≤ q := by omega
  have returns : shift (q - start) = q := Nat.sub_add_cancel qFar
  have reindexed := after (q - start) (by omega)
  have inverseAt : ball (point q) (sourceConstant * ρ q ^ inversePower) ⊆
      ball (point q) (radiusConstant * ρ q ^ radiusPower) ∧
      Nonempty (PowerInverse (L.square (time q)) (point q) (ρ q)
        (sourceConstant * ρ q ^ inversePower) (imageConstant * ρ q ^ imagePower)
        (2 * forwardConstant) k jacobianPower derivativePower inverseConstant) := by
    simpa only [shifted, input, Function.comp_apply, returns] using reindexed
  obtain ⟨inverseRoom, ⟨G⟩⟩ := inverseAt
  have invPowNonneg (j : ℕ) : 0 ≤ (ρ q ^ j)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (unit q qFar).1.le _)
  refine ⟨sourceRoom q qFar, inverseRoom.trans (sourceRoom q qFar), ?_, invertible q qFar, ?_, ?_⟩
  · intro x inside j low high
    obtain ⟨f, out⟩ := forwardBound q qFar x inside j low high
    exact ⟨f.trans (mul_le_mul_of_nonneg_right forwardLe (invPowNonneg _)),
      out.trans (mul_le_mul_of_nonneg_right recordLe (invPowNonneg _))⟩
  · exact (inverseBound q qFar).trans (mul_le_mul_of_nonneg_right forwardLe (invPowNonneg _))
  · let retained : PowerInverse (L.square (time q)) (point q) (ρ q)
      (sourceConstant * ρ q ^ inversePower) (imageConstant * ρ q ^ imagePower)
      K order jacobianPower derivativePower K := {
      inverse := G.inverse
      smooth := G.smooth.of_le (by exact_mod_cast (le_max_left order 1))
      maps_to := G.maps_to
      right_inverse := G.right_inverse
      left_inverse := G.left_inverse
      injective := G.injective
      correction := fun y inside => (G.correction y inside).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right correctionLe (invPowNonneg _)) (norm_nonneg _))
      derivative_bound := fun j low high y inside =>
        (G.derivative_bound j low (high.trans (le_max_left order 1)) y inside).trans
          (mul_le_mul_of_nonneg_right inverseLe (invPowNonneg _)) }
    exact ⟨retained, fun _ impossible => by cases impossible⟩

/-- At the final chart the clock and centers are the original ones. -/
theorem bounds_of_forward (order radiusPower jacobianPower : ℕ) (forwardPower recordPower : ℕ → ℕ) :
    ∃ powers : Powers,
      ∀ {I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
        (ρ : NumericalWidth) (radiusConstant forwardConstant recordConstant : ℝ) (start : ℕ),
      0 < radiusConstant → 0 < forwardConstant →
      (∀ q ≥ start, IsOpen (L.domain q)) →
      (∀ q ≥ start, ball (L.anchor q) (radiusConstant * ρ.value q ^ radiusPower) ⊆ L.domain q) →
      (∀ q ≥ start, ContDiffOn ℝ (max order 2) (L.square q) (L.domain q)) →
      (∀ q ≥ start, (fderiv ℝ (L.square q) (L.anchor q)).IsInvertible) →
      (∀ q ≥ start, ‖(fderiv ℝ (L.square q) (L.anchor q)).inverse‖ ≤
        forwardConstant * (ρ.value q ^ jacobianPower)⁻¹) →
      (∀ q ≥ start, ∀ x ∈ ball (L.anchor q) (radiusConstant * ρ.value q ^ radiusPower),
        ∀ j, 1 ≤ j → j ≤ max order 2 →
          ‖iteratedFDeriv ℝ j (L.square q) x‖ ≤ forwardConstant * (ρ.value q ^ forwardPower j)⁻¹ ∧
          ‖iteratedFDeriv ℝ j (L.output q) x‖ ≤ recordConstant * (ρ.value q ^ recordPower j)⁻¹) →
      L.Bounds ρ.value order powers none := by
  obtain ⟨powers, _, _, bound⟩ :=
    boundsAt_of_forward order radiusPower jacobianPower forwardPower recordPower
  refine ⟨powers, ?_⟩
  intro I E C e r L ρ c K D start hc hK _open domain smooth
  exact bound L id L.anchor ρ.value c K D start ρ.tends_zero (fun q _ => ⟨ρ.positive q, ρ.small q⟩)
    hc hK domain (fun q h => (smooth q h).mono (domain q h))

#print axioms boundsAt_of_forward
#print axioms bounds_of_forward

end Hilbert16.CleanRoom.Layout
