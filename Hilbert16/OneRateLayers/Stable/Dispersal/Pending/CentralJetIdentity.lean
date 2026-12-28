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
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.Pending.CentralJetIdentity
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.StableNodesPos
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixRaw
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePrefixSmooth
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawLabels
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Central raw jets of a re-evaluated stable jet

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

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

/- Proof sketch. `hz' : z ∈ seed.domain sign ⟨j.castSucc, α⟩` from `hE.domain` and the domain hypothesis. `hE.raw_jet sign _ word' z hz'` replaces `E'` by `seed`. `(seed.raw sign _).locally_represented z hz'` gives `W, r` with `T.input z ∈ ((stableCore X C hC A word).raw sign _).domain r` and the jet identity at `w = z`. The core's raw function is `stableRaw Φ (stableChartData A) word (stableTree X C A word) (stablePrefixRaw …) sign ⟨j.castSucc, α⟩` (`FlagRawJet.toCore`, `stableRawJet`, definitional). Unfold `stableRaw`: if `j.val = 0` the first branch is `stableCentral`; otherwise `hc` gives `¬ labelAbsent …` and `j.val ≤ lead`; the label is not terminal (`j.castSucc ≠ Fin.last m`, `Fin.castSucc_lt_last`), so the value is `stablePrefixRaw … sign ⟨j.castSucc, α⟩`, whose first branch (`dif_pos`, `Fin.coe_castSucc`) is `stableCentral`. `stableCentral` is `ExactZeroCharts.holomorphicLiftedFunction` with domain `stableCentralDomain Φ (stableChartData A)` and value `fun x => stableComplexJet Φ C word ((stableChartData A).point x)` for every representative. -/
/-- On a room of a requested central label, the re-evaluated raw jets are the independent jets of the central function at the test input, which lies in the central domain. -/
theorem stableCentral_jet_eq (X : StableChargeDescription Φ) (C : StableCertificate K S) (hC : B.Compatible C)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) {R' : PacketRequest m n k b}
    {T : PacketTest F n b R'} {seed E' : PacketEvaluation (stableCore X C hC A word) T}
    (hE : ChartReevaluation (stableJet X C hC A word) (stableMap_nodes_pos A) T seed E')
    {sign : Bool} {j : Fin m} {α : Space j.val}
    (hc : stableLabelCentral X C A word sign j α) {z : ℂ} (hz : z ∈ E'.domain sign ⟨j.castSucc, α⟩) :
    T.input z ∈ stableCentralDomain Φ (stableChartData A) ∧ ∀ word',
      (E'.raw sign ⟨j.castSucc, α⟩).jet word' z =
        complexIndependentJet word' (fun x => stableComplexJet Φ C word ((stableChartData A).point x))
          (T.input z) := by
  have hz' : z ∈ seed.domain sign ⟨j.castSucc, α⟩ :=
    by rwa [← hE.domain]
  have hcentral : (stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩ =
      stableCentral Φ (stableChartData A) word :=
    stableRaw_central X C hC A word hc
  obtain ⟨W, r, _hW, hzW, _htag, hrep⟩ :=
    (seed.raw sign ⟨j.castSucc, α⟩).locally_represented z hz'
  obtain ⟨hdom, hjet⟩ := hrep z ⟨hzW, hz'⟩
  have hdom' : T.input z ∈ stableCentralDomain Φ (stableChartData A) :=
    (mem_domain_of_eq_central hcentral r (T.input z)).mp hdom
  have hval : ((stableCore X C hC A word).raw sign ⟨j.castSucc, α⟩).value r =
      fun x => stableComplexJet Φ C word ((stableChartData A).point x) :=
    value_of_eq_central hcentral r
  refine ⟨hdom', fun word' => ?_⟩
  rw [hE.raw_jet sign ⟨j.castSucc, α⟩ word' z hz', hjet word', hval]

end Hilbert16.OneRateLayers
