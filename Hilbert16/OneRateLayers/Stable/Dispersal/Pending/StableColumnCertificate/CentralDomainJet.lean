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
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableDispersal
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-! # Central raw jets on their evaluation domains -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At a central label the raw function of the stable atlas is the central function. -/
private theorem stableRaw_central (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : stableLabelCentral X C A word sign j α) :
    stableRaw Φ (stableChartData A) word (stableTree X C A word)
        (stablePrefixRaw X C hC A word (stableChartExtension A) (stableChartData A)
          (stablePrefixSmooth_chartData X C word A)) sign ⟨j.castSucc, α⟩ =
      stableCentral Φ (stableChartData A) word := by
  unfold stableRaw
  by_cases h0 : j.val = 0
  · rw [ite_eq_left (show (⟨j.castSucc, α⟩ : PacketLabel m).1 = 0 from
      Fin.ext (by simpa using h0))]
  · have hc' : ¬ labelAbsent (stableTree X C A word) sign ⟨j.castSucc, α⟩ ∧
        j.val ≤ (stableLeadNode A).val := by
      rcases hc with h | h
      · exact absurd h h0
      · exact h
    obtain ⟨ha, hlead⟩ := hc'
    have hne : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ 0 := by
      intro h
      exact h0 (by simpa using congrArg Fin.val h)
    have hlast : (⟨j.castSucc, α⟩ : PacketLabel m).1 ≠ Fin.last m := by
      intro h
      have hv : j.val = m := by simpa using congrArg Fin.val h
      omega
    rw [ite_eq_right hne, ite_eq_right ha, dite_eq_right hlast]
    unfold stablePrefixRaw
    rw [dite_eq_left (show ((⟨j.castSucc, α⟩ : PacketLabel m).1).val ≤ (stableLeadNode A).val from
      hlead)]

/-- Membership in the domain of a lifted function that equals the central function. -/
private theorem mem_domain_of_eq_central {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {word : List (Fin a)}
    {g : LiftedFunction (FlagLift F) (n + k)}
    (hg : g = stableCentral Φ (stableChartData A) word) (r : g.Representative)
    (x : ComplexSpace (n + k)) :
    x ∈ g.domain r ↔ x ∈ stableCentralDomain Φ (stableChartData A) := by
  subst hg
  exact Iff.rfl

/-- The value of a lifted function that equals the central function. -/
private theorem value_of_eq_central {C : StableCertificate K S}
    {A : PrimitiveFlagMap (.stable S C) D} {word : List (Fin a)}
    {g : LiftedFunction (FlagLift F) (n + k)}
    (hg : g = stableCentral Φ (stableChartData A) word) (r : g.Representative) :
    g.value r = fun x => stableComplexJet Φ C word ((stableChartData A).point x) := by
  subst hg
  rfl

/-- Repeat stableCentral_jet_eq with Ev directly and the given raw-domain membership.
The proof of equality with stableCentral depends only on stableLabelCentral. Cast the
raw evaluation along that equality, use locally_represented at z, and read its
single-valued domain and value. No requested label or room hypothesis is needed.
Source: `07-regular.tex:449–451,528–557`; `04-calculus.tex:90–109`. -/
theorem stableCentral_jet_eq_of_mem_domain (X : StableChargeDescription Φ)
    (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a))
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (stableCore X C hC A word) T)
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : stableLabelCentral X C A word sign j α) {z : ℂ}
    (hz : z ∈ Ev.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ stableCentralDomain Φ (stableChartData A) ∧
      ∀ wd, (Ev.raw sign ⟨j.castSucc, α⟩).jet wd z =
        complexIndependentJet wd
          (fun x => stableComplexJet Φ C word ((stableChartData A).point x)) (T.input z) := by
  have hcentral : (stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      stableCentral Φ (stableChartData A) word :=
    stableRaw_central X C hC A word hc
  obtain ⟨W, r, _hW, hzW, _htag, hrep⟩ :=
    (Ev.raw sign ⟨j.castSucc, α⟩).locally_represented z hz
  obtain ⟨hdom, hjet⟩ := hrep z ⟨hzW, hz⟩
  have hdom' : T.input z ∈ stableCentralDomain Φ (stableChartData A) :=
    (mem_domain_of_eq_central hcentral r (T.input z)).mp hdom
  have hval : ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r =
      fun x => stableComplexJet Φ C word ((stableChartData A).point x) :=
    value_of_eq_central hcentral r
  refine ⟨hdom', fun wd => ?_⟩
  rw [hjet wd, hval]

end Hilbert16.OneRateLayers
