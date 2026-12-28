import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.JetBoundDef
import Hilbert16.ExponentialMonomial.Pending.JetBoundConst
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Band approximation of the zero function

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. The zero series has empty support, so `reps` and `coef_growth` are vacuous and every
`terms` set is empty; the remainder is the zero function, whose jets vanish
(`jetBound_const 0`), so `K = 0` and the empty threshold work. `smooth`: `Set.univ`.
Tools: `Re Z_{i,i} ≥ 1` at ready fringe points from `displayedGrowth_point A a
(BandRoom.fringe_subset_belowSide _ hz) hr` with `displayedGrowthThreshold A`
(ExponentialMonomial/DisplayedFamilyGrowth.lean; provenance
`displayedGrowthThreshold_expressions`); thresholds are concatenations of comparison
lists; jet algebra `jetBound_add`, `jetBound_mul`, `jetBound_exp`, `jetBound_const_mul`
(ExponentialMonomial/Pending/JetBound*.lean), `JetBound.mono/of_le`; germ equality of jets
`complexIndependentJet_congr` (ImplicitRoots/Defects.lean) and `representative_jet_eq`
(PacketCalculus/LiftedEvaluation.lean); representatives of sums and products are
`AddRep`s (`liftedAdd`, PacketCalculus/ArithmeticCore.lean; `liftedMul`,
OwningSymbols/LiftedConstants.lean); jets of `W^a` with any loss `δ > 0`:
`transitionWeightJet_family_small_loss` (PacketCalculus/Pending/PolySourceAlgebra.lean),
after identifying `bandWeight` jets with `transitionWeightJet` (ExponentialMonomial/
MonomialEstimates.lean) through `representative_jet_eq` on the band logarithm (both
read `C.logarithm sign i i` at the lift of band `i`, `(E a).logarithm_lift`); a coefficient
outside the support vanishes on its domains (`TailSeries.absent_value`). -/
/-- The zero series approximates the zero function. -/
theorem bandApprox_zero {N : ℕ} {η c : ℝ} :
    BandApprox A E (fun _ _ _ _ => (0 : ℂ)) (TailSeries.zero C D i hi) N η c := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a sign z hz
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
    exact contDiffOn_const
  · intro a ha hcut a' sign z hz
    simp [TailSeries.zero] at ha
  · intro a ha hcut
    simp [TailSeries.zero] at ha
  · intro c' hc'
    have hterms : (TailSeries.zero C D i hi).terms c' = ∅ := by
      ext a
      rw [TailSeries.mem_terms]
      simp [TailSeries.zero]
    refine ⟨0, ⟨⟨[]⟩, ?_⟩⟩
    refine ⟨?_, ?_⟩
    · intro e he
      simp at he
    · intro a sign z hz hready ρ r
      have hsum (y : ComplexSpace (n + k)) :
          (∑ c' ∈ ((TailSeries.zero C D i hi).terms c').attach,
            bandWeight ρ c'.1 y *
              (((TailSeries.zero C D i hi).coef c'.1).fn sign).value
                (r c'.1 c'.2).representative y) = 0 := by
        apply Finset.sum_eq_zero
        intro q hq
        have hqFalse : False := by
          simpa [hterms] using q.2
        exact False.elim hqFalse
      simpa [hsum] using (jetBound_const (0 : ℂ) ((A.test a).input z) N)

end Hilbert16.OwningSymbols
