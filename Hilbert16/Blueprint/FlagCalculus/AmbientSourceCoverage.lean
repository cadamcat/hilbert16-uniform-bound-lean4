import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Actual evaluations from ambient source coverage -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {d : ℕ}

/-- Local primitive coverage at each independent input, together with its
continuous input path, produces all independent jets of the original source.
There is no trial germ or packet evaluation in the hypotheses.
Source: 04-calculus.tex:90–127,663–674,795–855. -/
def LiftedFunction.evaluationOfPointCoverage (g : LiftedFunction Tag d)
    (D : Set ℂ) (hD : IsOpen D) (input : ℂ → ComplexSpace d)
    (continuous : ContinuousOn input D) (lift : Tag)
    (coverage : ∀ z ∈ D, Nonempty (RepresentativeAt g lift (input z))) :
    LiftedEvaluation g D input :=
  Hilbert16.PacketCalculus.evaluationOfLocalCoverage g D input lift (by
    intro z hz
    let r := (coverage z hz).some
    have hp : input ⁻¹' g.domain r.representative ∈ 𝓝 z :=
      (continuous z hz).continuousAt (hD.mem_nhds hz) |>.preimage_mem_nhds
        ((g.domain_open r.representative).mem_nhds r.contains)
    obtain ⟨W, hW, hopen, hzW⟩ := mem_nhds_iff.mp hp
    exact ⟨W, r.representative, hopen, hzW, r.same_lift, fun w hw => hW hw.1⟩)

/-- Evaluations of the same original local function and determination
have the same independent jets wherever both evaluations are defined. -/
theorem LiftedEvaluation.sameSourceJet {g h : LiftedFunction Tag d} (heq : g = h)
    {D U : Set ℂ} {input : ℂ → ComplexSpace d}
    (E : LiftedEvaluation g D input) (V : LiftedEvaluation h U input)
    (hlift : E.lift = V.lift) {z : ℂ} (hz : z ∈ D) (hu : z ∈ U)
    (word : List (ComplexDerivativeSlot d)) : E.jet word z = V.jet word z := by
  cases heq
  obtain ⟨W', r', hopen', hzr', htag', hlocal'⟩ := E.locally_represented z hz
  let original : RepresentativeAt g V.lift (input z) :=
    ⟨r', (hlocal' z ⟨hzr', hz⟩).1, htag'.trans hlift⟩
  exact ((hlocal' z ⟨hzr', hz⟩).2 word).trans
    (Hilbert16.PacketCalculus.evaluation_jet_at_representative V hu original word).symm

end Hilbert16.Blueprint
