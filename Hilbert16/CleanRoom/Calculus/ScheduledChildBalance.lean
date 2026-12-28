import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticOwningParts
import Hilbert16.CleanRoom.Calculus.PositiveCleanedCut
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # The uncleaned transition at a single point

Keep the selected negative exponent on the left of the identity.
All siblings, of either sign, remain on the right, with their
full differentiated weights.
Source: `03-separation.tex:132–147`, `04-calculus.tex:291–313,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b R ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
  {z : ℂ}

theorem childBalance (O : FlagPacketResponse A seed) (t : TransitionRequest m) (ht : t ∈ R.transitions)
    (a : ℝ) (ha : a ∈ (O.bounds.transition t ht).truncation.terms)
    (w) (hw : w ∈ R.derivatives) (i : ι)
    (hit : z ∈ (O.family.test i).admittedRegion O.bounds.threshold t.sign t.band .fringe) :
    let E := O.evaluation i
    let x := (((O.family.test i).geometry.determination t.sign t.band).scale t.band z).re
    let I := (O.bounds.transition t ht).truncation.terms
    ‖transitionChildJet E t a w z‖ ≤
      ‖(E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet w z‖ + O.bounds.constant * Real.exp (-t.budget * x) +
        ∑ c ∈ I.erase a, ‖transitionChildJet E t c w z‖ := by
  classical
  intro E x I
  let L := (O.bounds.transition t ht).evaluation i
  obtain ⟨parent, child⟩ := PositiveAnalytic.transition_paid_domains t _ L hit
  let one := Hilbert16.ExponentialMonomial.transitionFormulaEvaluationOn E t I (D := {z})
    (fun _ h => h ▸ hit.1) (fun _ h => h ▸ parent) (fun c hc _ h => h ▸ child c hc)
  have eq : Hilbert16.ExponentialMonomial.transitionRemainderJet E t I w z = L.jet w z :=
    SourceAlgebra.formulaEvaluation_jet_unique one L w (mem_singleton z) hit
  let v (c : ℝ) := transitionChildJet E t c w z
  change (E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet w z -
      ∑ c ∈ I, explicitChildJet E t c w z = _ at eq
  have same (c) := explicitChildJet_eq E t c w hit.1.1
  simp only [same] at eq
  have rest : v a = (E.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩).jet w z -
      L.jet w z - ∑ c ∈ I.erase a, v c := by
    rw [← eq, ← Finset.add_sum_erase I v ha]
    ring
  change ‖v a‖ ≤ _
  rw [rest]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add le_rfl ((O.bounds.transition t ht).estimate i w hw z hit)))
    (norm_sum_le _ _))

#print axioms childBalance

end Hilbert16.CleanRoom.Route
