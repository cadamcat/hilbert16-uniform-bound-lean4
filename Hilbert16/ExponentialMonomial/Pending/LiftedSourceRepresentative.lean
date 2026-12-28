import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Source defects agree with an actual retained representative -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Filter
open scoped Topology

/-- Independent directions use evaluation_jet_at_representative. For the path
case, intersect the open comparison set with the evaluation's local witness
and the continuous input's inverse image of the chosen representative domain.
Overlap identifies every jet there, hence the two real directional derivatives.
Only the comparison set must be open; an evaluation domain need not be open.
Source: 04-calculus.tex:95–109,356–367,407–452. -/
theorem liftedDefect_at_representative {Tag : Type} {d : ℕ} {g : LiftedFunction Tag d}
    {D : Set ℂ} {input : ℂ → ComplexSpace d} (E : LiftedEvaluation g D input)
    {U : Set ℂ} (hU : IsOpen U) (hUD : U ⊆ D) {z : ℂ} (hz : z ∈ U)
    (hinput : ContinuousAt input z) (r : RepresentativeAt g E.lift (input z))
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) :
    liftedDefect E word direction z =
      evaluatedAmbientSourceDefect input z (g.value r.representative) word direction := by
  have hzD : z ∈ D := hUD hz
  cases direction with
  | independent j =>
      simp only [liftedDefect, evaluatedAmbientSourceDefect, ambientSourceDefect]
      rw [evaluation_jet_at_representative E hzD r ((j, true) :: word),
        evaluation_jet_at_representative E hzD r ((j, false) :: word)]
      rfl
  | path =>
      obtain ⟨W, s, hWopen, hzW, htag, hloc⟩ := E.locally_represented z hzD
      have hV : input ⁻¹' g.domain r.representative ∈ 𝓝 z :=
        hinput.preimage_mem_nhds ((g.domain_open r.representative).mem_nhds r.contains)
      have hjet : E.jet word =ᶠ[𝓝 z]
          fun y => complexIndependentJet word (g.value r.representative) (input y) := by
        filter_upwards [hWopen.mem_nhds hzW, hU.mem_nhds hz, hV] with w hwW hwU hwV
        have hsd : input w ∈ g.domain s := (hloc w ⟨hwW, hUD hwU⟩).1
        exact ((hloc w ⟨hwW, hUD hwU⟩).2 word).trans
          (representative_jet_eq g ⟨s, hsd, htag⟩
            ⟨r.representative, hwV, r.same_lift⟩ word)
      simp only [liftedDefect, evaluatedAmbientSourceDefect, ambientSourceDefect]
      rw [hjet.fderiv_eq]

end Hilbert16.ExponentialMonomial
