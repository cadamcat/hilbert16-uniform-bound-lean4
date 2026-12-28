import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget1
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget2
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate.ScalarBudget3
/-!
# ScalarBudget

Source: 03-separation.tex:1065–1102; 02-flags.tex:581–597,672–690,735–760.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
open Classical Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {P : FreePath F}

theorem childIsolation_of_uniform_transition {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} (sign : Bool) (p : Fin m) (ell : Space m)
    (a budget K : ℝ) {H : RateThreshold m}
    (Tr : UniformTransition A E
      (⟨sign, p, prefixCoefficients ell p, budget⟩ : TransitionRequest m) H K)
    (i : ι)
    {D : Set ℂ} (S : FormulaEvaluation (E i) (childIsolationFormula C sign p ell a) D)
    {z : ℂ} (hz : z ∈ ((A.test i).geometry.room sign p).collar) (hzD : z ∈ D)
    (hthin : (1 + (A.test i).geometry.error.value z.re) * (A.test i).path.rate p z.re *
        ((A.test i).geometry.room sign p).collarWidth z.re ≤
          (A.test i).geometry.epsilon p / (2 * (A.test i).path.rate p z.re))
    (ha : a ∈ Tr.truncation.terms) (hderiv : [] ∈ R.derivatives)
    (hwin : (A.test i).InWindow H z.re) (hbudget : a ≤ budget) (hK : 0 ≤ K) :
    ‖S.jet [] z‖ ≤
      K * Real.exp (-(budget - a) *
          (Real.exp (-(A.test i).geometry.error.value z.re) *
            (A.test i).geometry.epsilon p / 2) *
          (A.test i).path.joinCost p z.re) +
        ((Tr.truncation.terms.toList.filter (· ≠ a)).map fun (t : ℝ) =>
          ‖Complex.exp (((a - t : ℝ) : ℂ) *
              ((A.test i).geometry.determination sign p).scale p z) *
            ((E i).raw sign (PacketLabel.child p (prefixCoefficients ell p) t)).jet [] z‖).sum := by
  let Scollar := formulaEvaluation_subset S
    (fun w (hw : w ∈ D ∩ (A.test i).admittedRegion H sign p .collar) => hw.1)
  let Ucollar := formulaEvaluation_subset (Tr.evaluation i)
    (fun w (hw : w ∈ D ∩ (A.test i).admittedRegion H sign p .collar) =>
      (⟨BandRoom.collar_subset_fringe ((A.test i).geometry.room sign p) hw.2.1, hw.2.2⟩ :
        w ∈ (A.test i).admittedRegion H sign p .fringe))
  have htail := uniformTransition_collar_jet Tr i hderiv hz hwin
  exact childIsolation_empty_collar_norm sign p ell a Tr.truncation.terms.toList Scollar Ucollar
    (⟨hzD, hz, hwin⟩ : z ∈ D ∩ (A.test i).admittedRegion H sign p .collar) hz hthin
    (Finset.nodup_toList _) (Finset.mem_toList.mpr ha) budget K hbudget hK htail

end Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
