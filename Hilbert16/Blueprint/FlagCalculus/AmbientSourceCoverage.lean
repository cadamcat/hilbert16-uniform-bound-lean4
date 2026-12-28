import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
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

/-- The actual source determination is retained literally. -/
theorem LiftedFunction.evaluationOfPointCoverage_lift (g : LiftedFunction Tag d)
    (D : Set ℂ) (hD : IsOpen D) (input : ℂ → ComplexSpace d)
    (continuous : ContinuousOn input D) (lift : Tag)
    (coverage : ∀ z ∈ D, Nonempty (RepresentativeAt g lift (input z))) :
    (g.evaluationOfPointCoverage D hD input continuous lift coverage).lift = lift := rfl

/-- The constructed jets agree with every original representative at that
same lifted independent input, at every derivative order. -/
theorem LiftedFunction.evaluationOfPointCoverage_jet (g : LiftedFunction Tag d)
    (D : Set ℂ) (hD : IsOpen D) (input : ℂ → ComplexSpace d)
    (continuous : ContinuousOn input D) (lift : Tag)
    (coverage : ∀ z ∈ D, Nonempty (RepresentativeAt g lift (input z)))
    {z : ℂ} (hz : z ∈ D) (r : RepresentativeAt g lift (input z))
    (word : List (ComplexDerivativeSlot d)) :
    (g.evaluationOfPointCoverage D hD input continuous lift coverage).jet word z =
      complexIndependentJet word (g.value r.representative) (input z) :=
  Hilbert16.PacketCalculus.evaluation_jet_at_representative
    (g.evaluationOfPointCoverage D hD input continuous lift coverage) hz r word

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

/-- An ambient smooth function has one original global determination.
This is a literal source model, independent of any packet construction. -/
def globalSourceFunction (f : ComplexSpace d → ℂ) (smooth : ContDiff ℝ ⊤ f) :
    LiftedFunction Unit d where
  Representative := Unit
  tag := id
  domain := fun _ => univ
  domain_open := fun _ => isOpen_univ
  value := fun _ => f
  smooth := fun _ => (smooth.of_le le_top).contDiffOn
  overlap := fun _ _ _ _ _ => rfl

/-- A genuine global source constructs evaluations on every prescribed
input path, with no evaluation or source-coverage premise.
Source: 04-calculus.tex:90–109. -/
def globalSourceEvaluation (f : ComplexSpace d → ℂ) (smooth : ContDiff ℝ ⊤ f)
    (D : Set ℂ) (input : ℂ → ComplexSpace d) :
    LiftedEvaluation (globalSourceFunction f smooth) D input :=
  Hilbert16.PacketCalculus.evaluationOfLocalCoverage _ D input () (by
    intro z hz
    exact ⟨univ, (), isOpen_univ, mem_univ _, rfl, by intros; trivial⟩)

/-- The entire source computes the original function on the actual input. -/
theorem globalSourceEvaluation_value (f : ComplexSpace d → ℂ) (smooth : ContDiff ℝ ⊤ f)
    (D : Set ℂ) (input : ℂ → ComplexSpace d) {z : ℂ} (hz : z ∈ D) :
    (globalSourceEvaluation f smooth D input).jet [] z = f (input z) := by
  exact Hilbert16.PacketCalculus.evaluation_jet_at_representative _ hz
    (⟨(), mem_univ _, rfl⟩ : RepresentativeAt (globalSourceFunction f smooth) () (input z)) []

/-- The source construction has an actual nonzero value at a nonempty
input in positive dimension. No source output is assumed. -/
theorem globalSourceEvaluation_nonvacuity :
    ∃ E : LiftedEvaluation (globalSourceFunction (fun x : ComplexSpace 1 => x 0)
      (contDiff_apply ℝ ℂ 0)) univ (fun _ => fun _ => 1), E.jet [] 0 = 1 := by
  exact ⟨globalSourceEvaluation _ _ _ _, globalSourceEvaluation_value _ _ _ _ (mem_univ _)⟩

#print axioms LiftedFunction.evaluationOfPointCoverage
#print axioms LiftedFunction.evaluationOfPointCoverage_jet
#print axioms LiftedEvaluation.sameSourceJet
#print axioms globalSourceEvaluation
#print axioms globalSourceEvaluation_value
#print axioms globalSourceEvaluation_nonvacuity

end Hilbert16.Blueprint
