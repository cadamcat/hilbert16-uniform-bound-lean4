import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# Completeness in representatives of scaled and positive parts

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

/- Proof sketch. `scale`: outside the support the coefficient is `CoefTail.zero`, function
`liftedConstant _ _ 0` (representatives = lifts, domain everywhere). `posPart`: at `0` the
coefficient is `CoefTail.zero`; elsewhere outside the support it is the coefficient of `s`, complete
by hypothesis. `zero`: `CoefTail.zero` everywhere. `listSum` of scaled series: induction, the
coefficient of `add` is `liftedAdd`, whose representative is the `AddRep` of two representatives at
the same lift.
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
/-- Scaled series, positive parts of complete series, the zero series and finite sums of scaled
series are complete in representatives. -/
private theorem liftedConstant_repAt (c : ℂ) (t : Tag) (x : ComplexSpace (n + k)) :
    Nonempty (RepresentativeAt (liftedConstant Tag (n + k) c) t x) := by
  exact ⟨⟨t, by simp [liftedConstant], rfl⟩⟩

private theorem coefTail_zero_repAt (p : Fin m) (π : Space p.val) (sign : Bool)
    (t : Tag) (x : ComplexSpace (n + k)) :
    Nonempty (RepresentativeAt ((CoefTail.zero C D p π).fn sign) t x) := by
  change Nonempty (RepresentativeAt (liftedConstant Tag (n + k) 0) t x)
  exact liftedConstant_repAt 0 t x

private theorem tailSeries_zero_repComplete (i : Fin m) (hi : i.val + 1 < m) :
    (TailSeries.zero C D i hi).RepComplete := by
  intro a ha sign t x
  exact coefTail_zero_repAt ⟨i.val + 1, hi⟩ (childPrefix i a) sign t x

private theorem tailSeries_scale_repComplete (κ : ℂ) (s : TailSeries C D i hi) :
    (s.scale κ).RepComplete := by
  classical
  intro a ha sign t x
  have ha' : a ∉ s.support := by simpa only [TailSeries.scale] using ha
  simpa [TailSeries.scale, ha'] using
    coefTail_zero_repAt ⟨i.val + 1, hi⟩ (childPrefix i a) sign t x

private theorem tailSeries_add_repComplete {s₁ s₂ : TailSeries C D i hi}
    (h₁ : s₁.RepComplete) (h₂ : s₂.RepComplete) :
    (s₁.add s₂).RepComplete := by
  intro a ha sign t x
  have ha₁ : a ∉ s₁.support := fun h => ha (Or.inl h)
  have ha₂ : a ∉ s₂.support := fun h => ha (Or.inr h)
  obtain ⟨r₁⟩ := h₁ a ha₁ sign t x
  obtain ⟨r₂⟩ := h₂ a ha₂ sign t x
  change Nonempty (RepresentativeAt
    (liftedAdd ((s₁.coef a).fn sign) ((s₂.coef a).fn sign)) t x)
  let r : AddRep ((s₁.coef a).fn sign) ((s₂.coef a).fn sign) :=
    ⟨t, r₁.representative, r₂.representative, r₁.same_lift, r₂.same_lift⟩
  refine ⟨⟨r, ?_, rfl⟩⟩
  change x ∈ ((s₁.coef a).fn sign).domain r₁.representative ∩
    ((s₂.coef a).fn sign).domain r₂.representative
  exact ⟨r₁.contains, r₂.contains⟩

private theorem tailSeries_listSum_scale_repComplete (L : List (Fin m))
    (κ : Fin m → ℂ) (s : Fin m → TailSeries C D i hi) :
    (TailSeries.listSum C D i hi (L.map fun q => (s q).scale (κ q))).RepComplete := by
  induction L with
  | nil =>
      change (TailSeries.zero C D i hi).RepComplete
      exact tailSeries_zero_repComplete i hi
  | cons q L ih =>
      change (((s q).scale (κ q)).add
        (TailSeries.listSum C D i hi (L.map fun q => (s q).scale (κ q)))).RepComplete
      exact tailSeries_add_repComplete (tailSeries_scale_repComplete (κ q) (s q)) ih

theorem tailSeries_repComplete_parts :
    (∀ (κ : ℂ) (s : TailSeries C D i hi), (s.scale κ).RepComplete) ∧
    (∀ s : TailSeries C D i hi, s.RepComplete → s.posPart.RepComplete) ∧
    (TailSeries.zero C D i hi).RepComplete ∧
    (∀ (L : List (Fin m)) (κ : Fin m → ℂ) (s : Fin m → TailSeries C D i hi),
      (TailSeries.listSum C D i hi (L.map fun q => (s q).scale (κ q))).RepComplete) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro κ s
    exact tailSeries_scale_repComplete κ s
  · intro s hs a ha sign t x
    by_cases hzero : a = 0
    · change Nonempty (RepresentativeAt
        ((s.posPart.coef a).fn sign) t x)
      simpa [TailSeries.posPart, hzero] using
        coefTail_zero_repAt ⟨i.val + 1, hi⟩ (childPrefix i a) sign t x
    · have hasupport : a ∉ s.support := by
        intro hmem
        exact ha ⟨hmem, hzero⟩
      simpa [TailSeries.posPart, hzero] using hs a hasupport sign t x
  · exact tailSeries_zero_repComplete i hi
  · intro L κ s
    exact tailSeries_listSum_scale_repComplete L κ s

end Hilbert16.OwningSymbols
