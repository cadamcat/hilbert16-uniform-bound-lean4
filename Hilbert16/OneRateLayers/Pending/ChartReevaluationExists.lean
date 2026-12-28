import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
/-!
# Chart re-evaluations exist
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

/- Proof sketch. Let `U := chartPreimage T E.domain`. Define `E'` as `seed` with the fields
`background`, `backgroundRawDomain := fun _ _ _ => U ∪ seed.backgroundRawDomain …` (or just `U` together
with the seed's domain), `backgroundRaw`, `cutoffDomain := fun c => U ∪ seed.cutoffDomain c`, `cutoff`
replaced by global-formula evaluations: `lift := seed.lift sign j` (resp. `seed.cutoff c` lift),
`jet := fun w z => complexIndependentJet w (g.value r) (T.input z)` with `r := lift` for the chart packets
(representatives are `FlagLift F`, tag `id`, `ExactZeroCharts.holomorphicLiftedFunction`) and `r` from
`hrep` for cutoffs. `locally_represented`: on `U` take `W := U`-neighbourhood (`T.ordinary.domain` open,
`T.ordinary.holomorphic` continuous) and use `complexOrdinaryPart (T.input w) = T.ordinary.value w ∈ E.domain`
(`Fin.append_left`); on the seed part of the union use the seed's representatives, whose values agree with
the global formula (`hval`, chart packets have one value). All identities required by `PacketEvaluation`
(`background_identity`, `background_zero_prefix`, `background_zero_value`, `requested_domains`) follow from
the seed's, since the old and new jets agree wherever the seed's are constrained (same functions, same
inputs). The listed properties are then `rfl` or these agreements. -/
private theorem isOpen_chartPreimage_extension {R : PacketRequest m n k b}
    (T : PacketTest F n b R) :
    IsOpen (chartPreimage T E.domain) := by
  have h : chartPreimage T E.domain = T.ordinary.domain ∩ T.ordinary.value ⁻¹' E.domain := rfl
  rw [h]
  exact T.ordinary.holomorphic.continuousOn.isOpen_inter_preimage T.ordinary.domain_open E.domain_open

private theorem complexOrdinaryPart_input {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext l
  simp [complexOrdinaryPart, PacketTest.input]

/-- Re-evaluation retains the full seed's terminal determination. Cutoff
representatives need only cover the chart preimage, so the construction also
applies inside a smaller chart with the original cutoff functions.
Source: 04-calculus.tex:90–109,141–158. -/
theorem exists_chartReevaluation_with_terminalLift (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (seed : PacketEvaluation (J.toCore hm) T)
    (hcut : ∀ c r, {x | complexOrdinaryPart x ∈ E.domain} ⊆ (J.cutoff c).domain r)
    (hrep : ∀ c (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t)
    (hval : ∀ c r s, (J.cutoff c).value r = (J.cutoff c).value s) :
    ∃ E' : PacketEvaluation (J.toCore hm) T,
      ChartReevaluation J hm T seed E' ∧ E'.terminalLift = seed.terminalLift := by
  have hr₀ : ∀ c, ∃ r, (J.cutoff c).tag r = (seed.cutoff c).lift := fun c => hrep c (seed.cutoff c).lift
  let r₀ : ∀ c, (J.cutoff c).Representative := fun c => Classical.choose (hr₀ c)
  have htag₀ : ∀ c, (J.cutoff c).tag (r₀ c) = (seed.cutoff c).lift := fun c => Classical.choose_spec (hr₀ c)
  let E' : PacketEvaluation (J.toCore hm) T := {
    domain := seed.domain
    domain_open := seed.domain_open
    raw := seed.raw
    coverageThreshold := seed.coverageThreshold
    coverage_ready := seed.coverage_ready
    requested_band := seed.requested_band
    lift := seed.lift
    root_lifts := seed.root_lifts
    raw_lift := seed.raw_lift
    background := fun sign j l => {
      lift := seed.lift sign j
      jet := fun word z => complexIndependentJet word (fun x => E.background (complexOrdinaryPart x) l) (T.input z)
      locally_represented := fun z hz => by
        obtain ⟨W, r, hW, hzW, htag, hrep'⟩ := (seed.background sign j l).locally_represented z hz
        refine ⟨W, r, hW, hzW, ?_, fun w hw => ⟨(hrep' w hw).1, fun word => ?_⟩⟩
        · rw [htag, seed.background_lift]
        · have hval' : (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value r =
              fun x => E.background (complexOrdinaryPart x) l := by
            funext x
            exact FlagRawJet.flagBackgroundRaw_zero l j.castSucc r x
          rw [← hval']
          rfl
    }
    logarithm := seed.logarithm
    background_lift := fun _ _ _ => rfl
    logarithm_lift := seed.logarithm_lift
    background_identity := fun sign j l z hz => by
      obtain ⟨W, r, hW, hzW, -, hrep'⟩ := (seed.background sign j l).locally_represented z hz
      have h := (hrep' z ⟨hzW, hz⟩).2 []
      change (seed.background sign j l).jet [] z =
        ((J.toCore hm).background sign j l).value r (T.input z) at h
      have hval' : ((J.toCore hm).background sign j l).value r (T.input z) =
          E.background (complexOrdinaryPart (T.input z)) l :=
        FlagRawJet.flagBackgroundRaw_zero l j.castSucc r (T.input z)
      show E.background (complexOrdinaryPart (T.input z)) l = (T.geometry.determination sign j).background z l
      rw [← hval', ← h]
      exact seed.background_identity sign j l z hz
    logarithm_identity := seed.logarithm_identity
    backgroundRawDomain := fun l sign α => chartPreimage T E.domain ∪ seed.backgroundRawDomain l sign α
    backgroundRawDomain_open := fun l sign α =>
      (isOpen_chartPreimage_extension T).union (seed.backgroundRawDomain_open l sign α)
    backgroundRaw := fun l sign α => {
      lift := (seed.backgroundRaw l sign α).lift
      jet := fun word z => complexIndependentJet word ((flagBackgroundRaw E l α).value none) (T.input z)
      locally_represented := fun z hz => by
        rcases hz with hzU | hzSeed
        · refine ⟨chartPreimage T E.domain, (seed.backgroundRaw l sign α).lift,
            isOpen_chartPreimage_extension T, hzU, rfl, fun w hw => ⟨?_, fun word => rfl⟩⟩
          change complexOrdinaryPart (T.input w) ∈ E.domain
          rw [complexOrdinaryPart_input]
          exact hw.1.2
        · obtain ⟨W, r, hW, hzW, htag, hrep'⟩ :=
            (seed.backgroundRaw l sign α).locally_represented z hzSeed
          refine ⟨W, r, hW, hzW, htag, fun w hw => ⟨?_, fun word => rfl⟩⟩
          rcases hw.2 with hwU | hwSeed
          · change complexOrdinaryPart (T.input w) ∈ E.domain
            rw [complexOrdinaryPart_input]
            exact hwU.2
          · exact (hrep' w ⟨hw.1, hwSeed⟩).1
    }
    backgroundRaw_lift := fun l sign j α => seed.backgroundRaw_lift l sign j α
    terminalLift := seed.terminalLift
    raw_terminal_lift := seed.raw_terminal_lift
    backgroundRaw_terminal_lift := fun l sign ν => seed.backgroundRaw_terminal_lift l sign ν
    background_zero_prefix := fun l sign j =>
      (seed.background_zero_prefix l sign j).trans subset_union_right
    background_zero_value := fun l sign j word z hz => by
      have hval' : (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value none =
          fun x => E.background (complexOrdinaryPart x) l := by
        funext x
        exact FlagRawJet.flagBackgroundRaw_zero l j.castSucc none x
      dsimp only
      rw [hval']
    requested_domains := fun u hu => by
      dsimp only
      cases huNode : u.backgroundNode with
      | none =>
        have hseed := seed.requested_domains u hu
        dsimp only at hseed ⊢
        rw [huNode] at hseed
        exact hseed
      | some l =>
        have hseed := seed.requested_domains u hu
        dsimp only at hseed ⊢
        rw [huNode] at hseed
        exact fun valid => (hseed valid).trans subset_union_right
    cutoffDomain := fun c => chartPreimage T E.domain ∪ seed.cutoffDomain c
    cutoff := fun c => {
      lift := (seed.cutoff c).lift
      jet := fun word z => complexIndependentJet word ((J.cutoff c).value (r₀ c)) (T.input z)
      locally_represented := fun z hz => by
        rcases hz with hzU | hzSeed
        · refine ⟨chartPreimage T E.domain, r₀ c, isOpen_chartPreimage_extension T, hzU, htag₀ c,
            fun w hw => ⟨?_, fun word => rfl⟩⟩
          change T.input w ∈ (J.cutoff c).domain (r₀ c)
          apply hcut c (r₀ c)
          change complexOrdinaryPart (T.input w) ∈ E.domain
          rw [complexOrdinaryPart_input]
          exact hw.1.2
        · obtain ⟨W, r, hW, hzW, htag, hrep'⟩ :=
            (seed.cutoff c).locally_represented z hzSeed
          refine ⟨W, r, hW, hzW, htag, fun w hw => ⟨?_, fun word => ?_⟩⟩
          · rcases hw.2 with hwU | hwSeed
            · change T.input w ∈ (J.cutoff c).domain r
              apply hcut c r
              change complexOrdinaryPart (T.input w) ∈ E.domain
              rw [complexOrdinaryPart_input]
              exact hwU.2
            · exact (hrep' w ⟨hw.1, hwSeed⟩).1
          · have heq : (J.cutoff c).value (r₀ c) = (J.cutoff c).value r := hval c (r₀ c) r
            rw [heq]
            rfl
    }
  }
  refine ⟨E', ⟨{
    lift := rfl
    domain := rfl
    raw_jet := fun _ _ _ _ _ => rfl
    background_jet := fun _ _ _ _ _ _ => rfl
    backgroundRaw_domain := fun _ _ _ => subset_union_left
    backgroundRaw_jet := fun _ _ _ _ _ _ => rfl
    cutoff_domain := fun _ => subset_union_left
    cutoff_jet := fun c r word z hz => by
      have hjet : (E'.cutoff c).jet =
          fun word z => complexIndependentJet word ((J.cutoff c).value (r₀ c)) (T.input z) := rfl
      rw [hjet]
      have heq : (J.cutoff c).value (r₀ c) = (J.cutoff c).value r := hval c (r₀ c) r
      rw [heq]
    cutoff_overlap := fun c word z hzE' hzSeed => by
      obtain ⟨W, r, hW, hzW, -, hrep'⟩ := (seed.cutoff c).locally_represented z hzSeed
      have h := (hrep' z ⟨hzW, hzSeed⟩).2 word
      have hjet : (E'.cutoff c).jet =
          fun word z => complexIndependentJet word ((J.cutoff c).value (r₀ c)) (T.input z) := rfl
      rw [hjet, h]
      have heq : (J.cutoff c).value (r₀ c) = (J.cutoff c).value r := hval c (r₀ c) r
      change complexIndependentJet word ((J.cutoff c).value (r₀ c)) (T.input z) =
        complexIndependentJet word ((J.cutoff c).value r) (T.input z)
      rw [heq]
  }, rfl⟩⟩

/-- Re-evaluation with the original cutoff-domain hypothesis.
Source: 04-calculus.tex:90–158. -/
theorem exists_chartReevaluation (J : FlagRawJet A word array E) (hm : 0 < m)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (seed : PacketEvaluation (J.toCore hm) T)
    (hcut : ∀ c r, (J.cutoff c).domain r = {x | complexOrdinaryPart x ∈ E.domain})
    (hrep : ∀ c (t : FlagLift F), ∃ r, (J.cutoff c).tag r = t)
    (hval : ∀ c r s, (J.cutoff c).value r = (J.cutoff c).value s) :
    ∃ E' : PacketEvaluation (J.toCore hm) T, ChartReevaluation J hm T seed E' := by
  obtain ⟨E', retained, _⟩ := exists_chartReevaluation_with_terminalLift J hm T seed
    (fun c r => (hcut c r).symm.subset) hrep hval
  exact ⟨E', retained⟩

end Hilbert16.OneRateLayers
