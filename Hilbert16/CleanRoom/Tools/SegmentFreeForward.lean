import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JetPrefix
import Hilbert16.CleanRoom.JetsAlong
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.VisibleChart
import Hilbert16.CleanRoom.TrackedRegime
/-! # The forward bound of every calculation in its free inputs

At the anchors of its final chart, the input map of a finite calculation has
bounded derivatives of every positive order in all its inputs: the ordinary
moves are affine or coordinate maps, and a solved graph has the derivative of
the solved formula multiplied by the inverse of its regular Jacobian, which is
uniformly bounded, while the positive equations have bounded jets in all
inputs, free increments included. The physical output is a coordinate
selection of that map. Hence every calculation moves its physical output by at
most a constant multiple of an increment of its free inputs, with no power of
the scale.
Source: `04-calculus.tex:197–220,675–687,943–953`,
`05-elimination.tex:70–83,94–98,120–131,254–269,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I E : Endpoint source}

/-- The anchors of a chart track themselves. -/
theorem Endpoint.tracks_own_anchors (E : Endpoint source) : Tracks E.anchors.point E.b E.anchors.point id :=
  Tracks.of_sub E.anchors.ordinary_converges (by simp only [sub_self]; exact tendsto_const_nhds)

/-- The physical output of a calculation is a coordinate selection of the
input map to its start. -/
theorem Segment.ordinaryInput_eq (C : Segment X I E) :
    (fun y => X.field.ordinaryInput (C.input y)) =
      ⇑(coordinateSelector (𝕜 := ℝ) (fun i : Fin X.n => Fin.castAdd I.k (C.retention.ordinary i))) ∘
        C.atStart := by
  funext y i
  simp [Segment.input, Retention.project, coordinateSelector_apply, RealPacketField.ordinaryInput]

/-- At the anchors of the final chart the physical output of a calculation has
a bounded first derivative in all inputs.
Source: `04-calculus.tex:197–220,675–687,943–953`, `05-elimination.tex:70–83,319–332`. -/
theorem Segment.forward_bounded (C : Segment X I E) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ v : Space (E.n+E.k),
      ‖fderiv ℝ (fun y => X.field.ordinaryInput (C.input y)) (E.anchors.point a) v‖ ≤ K * ‖v‖ := by
  obtain ⟨K,hK,jets⟩ := C.earlier.jets_along E.tracks_own_anchors
    (Eventually.of_forall fun a => E.anchors.admissible a) 1
  refine ⟨K,hK,?_⟩
  filter_upwards [jets] with a ha v
  obtain ⟨smooth,bound⟩ := ha
  have dA : DifferentiableAt ℝ C.atStart (E.anchors.point a) := smooth.differentiableAt (by norm_num)
  have norm1 : ‖fderiv ℝ C.atStart (E.anchors.point a)‖ ≤ K := by
    have b1 := bound 1 le_rfl le_rfl
    rw [norm_iteratedFDeriv_one] at b1
    exact b1
  rw [C.ordinaryInput_eq,fderiv_comp _ (ContinuousLinearMap.differentiableAt _) dA,
    ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  calc _ ≤ ‖fderiv ℝ C.atStart (E.anchors.point a) v‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
        rw [coordinateSelector_apply]
        exact norm_le_pi_norm _ _
    _ ≤ ‖fderiv ℝ C.atStart (E.anchors.point a)‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ K * ‖v‖ := mul_le_mul_of_nonneg_right norm1 (norm_nonneg _)

/-- Every calculation has the forward bound in the free inputs of its start,
with no power of the scale. -/
theorem Segment.freeForward (C : Segment X I E) (ρ : ℕ → ℝ) : C.FreeForward ρ := by
  obtain ⟨K,hK,bound⟩ := C.forward_bounded
  refine ⟨K,0,hK,?_⟩
  filter_upwards [bound] with a ha v _
  rw [pow_zero,inv_one,mul_one]
  exact ha v

#print axioms Endpoint.tracks_own_anchors
#print axioms Segment.ordinaryInput_eq
#print axioms Segment.forward_bounded
#print axioms Segment.freeForward

end Hilbert16.CleanRoom
