import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.PrefixJetIdentity
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.PrefixDomainOpen
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Prefix raw jets of a re-evaluated stable jet

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S} {E : FlagChartExtension D}

private theorem liftedEvaluation_cast_jet {Tag : Type} {d : ℕ}
    {g h : LiftedFunction Tag d} (hgh : g = h) {D' : Set ℂ}
    {input : ℂ → ComplexSpace d} (V : LiftedEvaluation g D' input)
    (word : List (ComplexDerivativeSlot d)) (z : ℂ) :
    (hgh ▸ V).jet word z = V.jet word z := by
  cases hgh
  rfl

/- Proof sketch. As `stableCentral_jet_eq` (Pending/CentralJetIdentity.lean). `hz' : z ∈ Ev.domain sign ⟨j.castSucc, α⟩` from `hz`; `(Ev.raw sign _).locally_represented z hz'` gives a representative `r` with `T.input z ∈ ((stableCore …).raw sign _).domain r` and the jet identity at `w = z`. The core's raw function is `stableRaw Φ (stableChartData A) word (stableTree X C A word) (stablePrefixRaw …) sign ⟨j.castSucc, α⟩` (definitional). By `hp`: `j.val ≠ 0` (so `j.castSucc ≠ 0`), not absent, `j.castSucc ≠ Fin.last m`, so it is `stablePrefixRaw … sign ⟨j.castSucc, α⟩`, whose second branch (`dif_neg`: `¬ j.val ≤ lead`) has domain `stablePrefixDomain X C word (stableChartData A) j.val` and value `stablePrefixValue X C word (stableChartData A) j.val _ α` for every representative (proof irrelevance for the bound `j.val ≤ m`). -/
/-- On a room of a requested present label after the leading node, the raw jets of every evaluation are the independent jets of the prefix function at the test input, which lies in the prefix domain. -/
theorem stablePrefix_jet_eq (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} (Ev : PacketEvaluation (stableCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : stableLabelPrefix X C A word sign j α) {z : ℂ} (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ stablePrefixDomain X C word (stableChartData A) j.val ∧ ∀ word',
      (Ev.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word' (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
          (T.input z) := by
  classical
  let label : PacketLabel m := ⟨j.castSucc, α⟩
  have hroot : label.1 ≠ 0 := by
    intro h
    apply hp.1
    have hv := congrArg Fin.val h
    simpa [label] using hv
  have habsent : ¬ labelAbsent (stableTree X C A word) sign label := hp.2.1
  have hlast : label.1 ≠ Fin.last m := by
    apply ne_of_lt
    simpa [label] using Fin.castSucc_lt_last j
  have hlate : ¬ j.val ≤ (stableLeadNode A).val := Nat.not_le_of_gt hp.2.2
  have hraw : (stableCore X C hC A word).raw sign label =
      stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A) sign label := by
    change stableRaw Φ (stableChartData A) word (stableTree X C A word)
      (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A)) sign label = _
    unfold stableRaw
    rw [if_neg hroot, if_neg habsent, dif_neg hlast]
  have hzEv : z ∈ Ev.domain sign label := by
    exact hz
  let prefixBranch : LiftedFunction (FlagLift F) (n + k) :=
    { Representative := FlagLift F
      tag := id
      domain := fun _ => stablePrefixDomain X C word (stableChartData A) j.val
      domain_open := fun _ => isOpen_stablePrefixDomain X C word (stableChartData A) j.val
      value := fun _ => stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α
      smooth := fun _ =>
        (stablePrefixSmooth_chartData X C word A j.val j.isLt.le α hp.2.2).of_le le_top
      overlap := fun _ _ _ _ _ => rfl }
  have hprefixRaw : stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
      (stablePrefixSmooth_chartData X C word A) sign label = prefixBranch := by
    simp [stablePrefixRaw, label, prefixBranch, Fin.val_castSucc, hlate]
  have hcoreBranch : (stableCore X C hC A word).raw sign label = prefixBranch :=
    hraw.trans hprefixRaw
  let evBranch : LiftedEvaluation prefixBranch (Ev.domain sign label) T.input :=
    hcoreBranch ▸ (Ev.raw sign label)
  obtain ⟨W, r, hW, hzW, htag, hrep⟩ := evBranch.locally_represented z hzEv
  have hlocal := hrep z ⟨hzW, hzEv⟩
  have hdom : T.input z ∈ stablePrefixDomain X C word (stableChartData A) j.val := by
    simpa [prefixBranch] using hlocal.1
  refine ⟨hdom, ?_⟩
  intro word'
  have hjet := hlocal.2 word'
  have hjetPrefix : evBranch.jet word' z =
      complexIndependentJet word' (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α)
        (T.input z) := by
    simpa [prefixBranch] using hjet
  have hjetTransport : evBranch.jet word' z = (Ev.raw sign label).jet word' z := by
    simpa only [evBranch] using liftedEvaluation_cast_jet hcoreBranch (Ev.raw sign label) word' z
  exact hjetTransport.symm.trans hjetPrefix

end Hilbert16.OneRateLayers
