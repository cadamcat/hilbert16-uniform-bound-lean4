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
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableCoverageAssembly
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Prefix raw jets on their evaluation domains -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Transport of a lifted evaluation along an equality of lifted functions leaves its jet unchanged. -/
private theorem stablePrefixDomainJet_cast_jet {Tag : Type} {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D' : Set ℂ} {input : ℂ → ComplexSpace d}
    (h : g₁ = g₂) (E : LiftedEvaluation g₁ D' input) :
    (h ▸ E).jet = E.jet := by
  cases h
  rfl

/-- Transport of a representative along an equality of lifted functions keeps its domain. -/
private theorem stablePrefixDomainJet_cast_domain {Tag : Type} {d : ℕ} {g₁ g₂ : LiftedFunction Tag d}
    (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.domain r = g₂.domain (h ▸ r) := by
  cases h
  rfl

/-- Transport of a representative along an equality of lifted functions keeps its value. -/
private theorem stablePrefixDomainJet_cast_value {Tag : Type} {d : ℕ} {g₁ g₂ : LiftedFunction Tag d}
    (h : g₁ = g₂) (r : g₁.Representative) :
    g₁.value r = g₂.value (h ▸ r) := by
  cases h
  rfl

/-- Repeat stablePrefix_jet_eq, replacing requested_band by the supplied domain membership.
The stableLabelPrefix hypotheses select the non-root, present, nonterminal prefix branch.
Cast the raw evaluation along the resulting equality, use locally_represented at z,
and unfold the prefix representative's domain and value.
Source: `07-regular.tex:459–509,528–557`; `04-calculus.tex:90–109`. -/
theorem stablePrefix_jet_eq_of_mem_domain (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (stableCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hp : stableLabelPrefix X C A word sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ stablePrefixDomain X C word (stableChartData A) j.val ∧
      ∀ wd, (Ev.raw sign ⟨j.castSucc, α⟩).jet wd z =
        complexIndependentJet wd
          (stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α) (T.input z) := by
  have hle : ¬((⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ (stableLeadNode A).val) :=
    not_le.mpr hp.2.2
  have hraw : (stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩ := by
    change stableRaw Φ (stableChartData A) word (stableTree X C A word)
        (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
          (stablePrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ = _
    unfold stableRaw
    have hidx : j.castSucc ≠ 0 := by
      intro h
      apply hp.1
      simpa using congrArg Fin.val h
    have hlast : j.castSucc ≠ Fin.last m := ne_of_lt (Fin.castSucc_lt_last j)
    rw [if_neg hidx, if_neg hp.2.1, dif_neg hlast]
  let EvPrefix : LiftedEvaluation (stablePrefixRaw X C hC A word (stableChartExtension A)
      (stableChartData A) (stablePrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩)
      (Ev.domain sign ⟨j.castSucc, α⟩) T.input :=
    hraw ▸ (Ev.raw sign ⟨j.castSucc, α⟩)
  have hjetCast : EvPrefix.jet = (Ev.raw sign ⟨j.castSucc, α⟩).jet :=
    stablePrefixDomainJet_cast_jet hraw (Ev.raw sign ⟨j.castSucc, α⟩)
  obtain ⟨W, r, hWopen, hWz, htag, hlocal⟩ := EvPrefix.locally_represented z hz
  have hlocalAt := hlocal z ⟨hWz, hz⟩
  have hfun := (stablePrefixRaw.eq_1 X C hC A word (stableChartExtension A) (stableChartData A)
    (stablePrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).trans (dite_eq_right hle)
  refine ⟨?_, fun wd => ?_⟩
  · have hdom : (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).domain r =
        stablePrefixDomain X C word (stableChartData A) j.val :=
      (stablePrefixDomainJet_cast_domain hfun r).trans rfl
    rw [← hdom]
    exact hlocalAt.1
  · have hval : (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
        (stablePrefixSmooth_chartData X C word A) sign ⟨j.castSucc, α⟩).value r =
        stablePrefixValue X C word (stableChartData A) j.val j.isLt.le α :=
      (stablePrefixDomainJet_cast_value hfun r).trans rfl
    have hjet := hlocalAt.2 wd
    rw [hjetCast, hval] at hjet
    exact hjet

end Hilbert16.OneRateLayers
