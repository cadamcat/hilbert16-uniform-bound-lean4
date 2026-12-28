import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.TerminalAtlas.InitialChartCore
/-! # Evaluation of the constant atlas on chart tests -/

noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

private def rawLift {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (α : PacketLabel m) : FlagLift F :=
  if h : α.1.val < m then seed.lift sign ⟨α.1.val, h⟩ else seed.lift sign ⟨0, hm⟩

private theorem rawLift_prefix {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (j : Fin m) (α : Space j.val) :
    rawLift seed sign ⟨j.castSucc, α⟩ = seed.lift sign j := by
  simp [rawLift]

/-- The fixed constant atlas evaluates at the lifts of any retained chart
determinations, once the ordinary room lies in the chart extension.
See 04-calculus.tex:46–77,95–109. -/
def initialChartRetainedRawEvaluation {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T) :
    PacketRawEvaluation seed := by
  classical
  let D := T.ordinary.domain ∩ T.ordinary.value ⁻¹' E.domain
  have hD : IsOpen D := T.ordinary.holomorphic.continuousOn.isOpen_inter_preimage
    T.ordinary.domain_open E.domain_open
  have hord : ∀ z, complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    intro z
    funext j
    simp [complexOrdinaryPart, PacketTest.input]
  have hroom : ∀ sign j, (T.geometry.room sign j).domain ⊆ D := by
    intro sign j z hz
    exact ⟨(T.room_ordinary_range hz).1,
      hchart (T.room_ordinary_range hz).2⟩
  let main : ∀ sign α, LiftedEvaluation (initialChartRaw F n α) univ T.input :=
    fun sign α =>
    { lift := rawLift seed sign α
      jet := fun word z => complexIndependentJet word
        ((initialChartRaw F n α).value (rawLift seed sign α)) (T.input z)
      locally_represented := fun z _ =>
        ⟨univ, rawLift seed sign α, isOpen_univ, mem_univ _, rfl,
          fun _ _ => ⟨mem_univ _, fun _ => rfl⟩⟩ }
  let bg : ∀ l sign α, LiftedEvaluation (flagBackgroundRaw E l α) D T.input :=
    fun l sign α =>
    { lift := rawLift seed sign α
      jet := fun word z => complexIndependentJet word
        ((flagBackgroundRaw E l α).value (rawLift seed sign α)) (T.input z)
      locally_represented := fun z _ =>
        ⟨univ, rawLift seed sign α, isOpen_univ, mem_univ _, rfl,
          fun w hw => ⟨by change complexOrdinaryPart (T.input w) ∈ E.domain
                          rw [hord]; exact hw.2.2,
            fun _ => rfl⟩⟩ }
  refine
    { domain := fun _ _ => univ
      domain_open := fun _ _ => isOpen_univ
      raw := main
      coverageThreshold := ⟨[]⟩
      coverage_ready := Filter.Eventually.of_forall fun _ e he => by cases he
      requested_band := fun _ _ _ _ => subset_univ _
      raw_lift := rawLift_prefix seed
      backgroundRawDomain := fun _ _ _ => D
      backgroundRawDomain_open := fun _ _ _ => hD
      backgroundRaw := bg
      backgroundRaw_lift := fun _ => rawLift_prefix seed
      terminalLift := fun sign => seed.lift sign ⟨0, hm⟩
      raw_terminal_lift := ?_
      backgroundRaw_terminal_lift := ?_
      background_zero_prefix := fun _ => hroom
      background_zero_value := ?_
      requested_domains := ?_ }
  · intro sign ν
    simp [main, rawLift, PacketLabel.leaf]
  · intro l sign ν
    simp [bg, rawLift, PacketLabel.leaf]
  · intro l sign j word z hz
    obtain ⟨W, r, _, hzW, _, hlocal⟩ :=
      (seed.background sign j l).locally_represented z hz
    exact ((hlocal z ⟨hzW, hz⟩).2 word).symm
  · intro u _
    dsimp only
    cases hn : u.backgroundNode with
    | none => exact fun _ => subset_univ _
    | some l =>
      intro _ z hz
      exact hroom u.sign u.owner (T.ownerRegion_subset_domain u.sign u.owner u.region hz.1)

end Hilbert16.TerminalAtlas
