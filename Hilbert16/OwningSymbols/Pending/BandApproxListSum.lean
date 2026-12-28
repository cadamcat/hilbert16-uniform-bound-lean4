import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BandApprox
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.BandApproxAdd
import Hilbert16.OwningSymbols.Pending.BandApproxCongr
import Hilbert16.OwningSymbols.Pending.BandApproxScale
import Hilbert16.OwningSymbols.Pending.BandApproxZero
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailSeries
import Hilbert16.PacketCalculus.ArithmeticCore
/-!
# Finite sums of scaled band approximations

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m} {hi : i.val + 1 < m}
  {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}

private theorem zero_repComplete : (TailSeries.zero C D i hi).RepComplete := by
  intro a ha sign t x
  change Nonempty (RepresentativeAt (liftedConstant Tag (n + k) 0) t x)
  exact ⟨⟨t, Set.mem_univ _, rfl⟩⟩

private theorem scale_repComplete (s : TailSeries C D i hi) (κ : ℂ) :
    (s.scale κ).RepComplete := by
  intro a ha sign t x
  have ha' : a ∉ s.support := by simpa [TailSeries.scale] using ha
  have hcoef : (s.scale κ).coef a = CoefTail.zero C D ⟨i.val + 1, hi⟩
      (childPrefix i a) := by
    simp [TailSeries.scale, ha']
  rw [hcoef]
  change Nonempty (RepresentativeAt (liftedConstant Tag (n + k) 0) t x)
  exact ⟨⟨t, Set.mem_univ _, rfl⟩⟩

private theorem add_repComplete {s₁ s₂ : TailSeries C D i hi}
    (h₁ : s₁.RepComplete) (h₂ : s₂.RepComplete) : (s₁.add s₂).RepComplete := by
  intro a ha sign t x
  have ha₁ : a ∉ s₁.support := fun h => ha (Or.inl h)
  have ha₂ : a ∉ s₂.support := fun h => ha (Or.inr h)
  obtain ⟨r₁⟩ := h₁ a ha₁ sign t x
  obtain ⟨r₂⟩ := h₂ a ha₂ sign t x
  change Nonempty (RepresentativeAt
    (liftedAdd ((s₁.coef a).fn sign) ((s₂.coef a).fn sign)) t x)
  exact ⟨⟨⟨t, r₁.representative, r₂.representative,
    r₁.same_lift, r₂.same_lift⟩, ⟨r₁.contains, r₂.contains⟩, rfl⟩⟩

private theorem listSum_scale_repComplete (L : List (Fin m)) (κ : Fin m → ℂ)
    (s : Fin m → TailSeries C D i hi) :
    (TailSeries.listSum C D i hi (L.map fun q => (s q).scale (κ q))).RepComplete := by
  induction L with
  | nil =>
      simpa [TailSeries.listSum] using (zero_repComplete (C := C) (D := D) (i := i) (hi := hi))
  | cons q L ih =>
      simpa [TailSeries.listSum, List.map_cons] using
        (add_repComplete (scale_repComplete (s q) (κ q)) ih)

/- Proof sketch. Induction on `L`. Nil: `listSum [] = zero`, the function is `0` (`bandApprox_zero`).
Cons: `listSum (s.scale κ :: rest) = (s.scale κ).add (listSum rest)` (`List.foldr`), so
`BandApprox.add` of `BandApprox.scale` and the induction hypothesis, then `BandApprox.congr`
for the function `κ g + Σ` (pointwise equal, `List.map_cons`, `List.sum_cons`; `CoefAgree.refl`
style for the series). `RepComplete` of a scaled series: outside the support its coefficient is
`CoefTail.zero` (definition of `TailSeries.scale`), whose function `liftedConstant _ _ 0` has a
representative at every lift with domain everywhere; of a `listSum` of scaled series by induction
(`add` of two complete series: an `AddRep` of the two global representatives; `zero` likewise).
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
/-- A finite sum of constant multiples of band approximations approximates the finite sum of
the scaled series. -/
theorem bandApprox_listSum_scale {N : ℕ} {η c : ℝ} (L : List (Fin m)) (κ : Fin m → ℂ)
    (g : Fin m → ι → Bool → ℂ → ComplexSpace (n + k) → ℂ) (s : Fin m → TailSeries C D i hi)
    (h : ∀ q ∈ L, BandApprox A E (g q) (s q) N η c) :
    BandApprox A E (fun a sign z y => (L.map fun q => κ q * g q a sign z y).sum)
      (TailSeries.listSum C D i hi (L.map fun q => (s q).scale (κ q))) N η c := by
  induction L with
  | nil =>
      simpa [TailSeries.listSum] using
        (bandApprox_zero (A := A) (E := E) (N := N) (η := η) (c := c))
  | cons q L ih =>
      have hq : BandApprox A E
          (fun a sign z y => κ q * g q a sign z y) ((s q).scale (κ q)) N η c :=
        BandApprox.scale (h q (by simp) : BandApprox A E (g q) (s q) N η c) (κ q)
      have hrest : BandApprox A E
          (fun a sign z y => (L.map fun q' => κ q' * g q' a sign z y).sum)
          (TailSeries.listSum C D i hi (L.map fun q' => (s q').scale (κ q'))) N η c :=
        ih (fun q' hq' => h q' (by simp [hq']))
      have hadd := BandApprox.add hq hrest
        (scale_repComplete (s q) (κ q))
        (listSum_scale_repComplete L κ s)
      simpa [TailSeries.listSum, List.map_cons, List.sum_cons] using hadd

end Hilbert16.OwningSymbols
