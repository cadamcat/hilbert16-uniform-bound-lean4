import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ResponseBand
/-! # Rate-ready old packet growth on the original forward targets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {flags : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Numerical comparisons use only the retained reference logarithms
and the original clock. Source: `04-calculus.tex:46–77,795–812`. -/
theorem PacketTest.SameInputs.ready_iff {T : PacketTest F n b R} {U : PacketTest F n b Q}
    (same : T.SameInputs U) (far : RateThreshold m) (t : ℝ) :
    far.Ready U.path t ↔ far.Ready T.path t := by
  have eval (e : RateExpression m) : e.eval T.path t = e.eval U.path t := by
    have logs := same.2.1
    have anchor := same.2.2.2.2.1
    induction e <;> simp_all [RateExpression.eval, FreePath.rate, FreePath.scale]
  simp only [RateThreshold.Ready, eval]

/-- On the prescribed forward portion above the preceding good
contour, the selected evaluation has its request-level bound as soon
as the two common rate thresholds hold in the selected member’s window.
The original backstep keeps the sample inside the response band.
Source: `04-calculus.tex:46–77,288–304,542–558`. -/
theorem response_growth_fromBackstep (response : FlagPacketResponse A flags)
    {rates : RateThreshold m} {K : ℝ}
    (growth : PacketLabelGrowthAt response.family response.evaluation Q rates K)
    (i : ι) (sign : Bool) (band : Fin m) (α : Space band.val)
    (requested : (sign, (⟨band.castSucc, α⟩ : PacketLabel m)) ∈ Q.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (derivative : word ∈ Q.derivatives)
    {z : ℂ} (original : z ∈ ((A.test i).geometry.room sign band).belowSide)
    (positive : 0 < signedHeight sign z)
    (entering : ∀ h : 0 < band.val,
      ((A.test i).geometry.room sign ⟨band.val - 1, by omega⟩).good z.re ≤ signedHeight sign z)
    (keptJoins : ∀ j : Fin m, j.val + 1 = band.val → j ∈ R.retainedJoins)
    (anchor : (A.test i).workingAnchor - R.backstep ≤ z.re)
    (far : response.threshold.Ready (A.test i).path z.re)
    (ready : rates.Ready (A.test i).path z.re)
    (floor : (response.family.test i).workingAnchor - R.backstep ≤ z.re) :
    logPlusNorm (((response.evaluation i).raw sign ⟨band.castSucc, α⟩).jet word z) ≤
      K * (((A.test i).geometry.determination sign band).scale band z).re +
        K * (A.test i).path.enteringExceptional band := by
  have inside := response_belowSide_fromBackstep response i sign band z original positive entering keptJoins anchor far
  have atRates := (PacketTest.SameInputs.ready_iff (response.same_inputs i) rates z.re).mpr ready
  have out := growth.raw_growth i sign band α word derivative z
    ⟨⟨inside,floor,atRates⟩,Or.inl ⟨band,α,rfl,requested,inside⟩⟩
  have scale : ((response.family.test i).geometry.determination sign band).scale band z =
      ((A.test i).geometry.determination sign band).scale band z := by
    unfold BandDetermination.scale
    rw [response.family_logarithm i sign band z inside.1]
  have uncapped := (response.same_inputs i).2.2.2.1
  simpa only [scale, FreePath.enteringExceptional, FreePath.exceptional, ← uncapped] using out

/-- The original post-anchor estimate where the response window also holds.
Source: `04-calculus.tex:46–77,288–304,542–558`. -/
theorem response_growth_at_ready_input (response : FlagPacketResponse A flags)
    {rates : RateThreshold m} {K : ℝ}
    (growth : PacketLabelGrowthAt response.family response.evaluation Q rates K)
    (i : ι) (sign : Bool) (band : Fin m) (α : Space band.val)
    (requested : (sign, (⟨band.castSucc, α⟩ : PacketLabel m)) ∈ Q.labels)
    (word : List (ComplexDerivativeSlot (n + k))) (derivative : word ∈ Q.derivatives)
    {z : ℂ} (original : z ∈ ((A.test i).geometry.room sign band).belowSide)
    (positive : 0 < signedHeight sign z)
    (entering : ∀ h : 0 < band.val,
      ((A.test i).geometry.room sign ⟨band.val - 1, by omega⟩).good z.re ≤ signedHeight sign z)
    (keptJoins : ∀ j : Fin m, j.val + 1 = band.val → j ∈ R.retainedJoins)
    (anchor : (A.test i).workingAnchor ≤ z.re)
    (far : response.threshold.Ready (A.test i).path z.re)
    (ready : rates.Ready (A.test i).path z.re)
    (floor : (response.family.test i).workingAnchor - R.backstep ≤ z.re) :
    logPlusNorm (((response.evaluation i).raw sign ⟨band.castSucc, α⟩).jet word z) ≤
      K * (((A.test i).geometry.determination sign band).scale band z).re +
        K * (A.test i).path.enteringExceptional band :=
  response_growth_fromBackstep response growth i sign band α requested word derivative original positive
    entering keptJoins ((sub_le_self _ R.backstep_nonnegative).trans anchor) far ready floor

#print axioms response_growth_fromBackstep
#print axioms PacketTest.SameInputs.ready_iff
#print axioms response_growth_at_ready_input

end Hilbert16.CleanRoom
