import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.ChartFrameRealized
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.JointChartFramePacket.Transfers
set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets

open Set Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Cr : RealFlagCoordinates F n b} {E : FlagChartExtension Cr}

/-- A finite collection of chart packets shares an ordinary box and a jet-order
floor. Its side-weight floor is chosen with the request, before the room and
controlled family; one comparison threshold then covers all original cores.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–70,90–158`. -/
theorem finiteChartFrame_coverage {β : Type} [Finite β]
    (member : β → PacketCore (FlagLift F) F n b) {V : Set (Space k)}
    (realized : ∀ c, ChartFrameRealized E V (member c)) :
    ∃ B : Set (ComplexSpace n), IsOpen B ∧ (fun j => (b j : ℂ)) ∈ B ∧ ∃ p : ℕ,
      ∀ R : PacketRequest m n k b, ∃ w : ℝ,
        ∀ O : OrdinaryRoom n b, O.larger ⊆ B →
          (∀ c, OrdinaryRoomFits (member c) (PacketRequest.empty O)
            { R with ordinaryDomainRequirements := [] }) →
          ∀ R' : PacketRequest m n k b, R'.labels ⊆ R.labels →
            (∀ u ∈ R'.domainUses, u ∈ R.domainUses) → R'.derivatives ⊆ R.derivatives →
            p ≤ R'.jetOrder →
            ∀ {ι : Type} (T : ControlledPacketTests F b R' ι),
              (∀ i, ChartTestRooms E (T.test i)) →
              (∀ i sign j, ((T.test i).geometry.room sign j).domain ⊆
                chartFramePreimage (T.test i) O.larger) →
              (∀ i, w ≤ (T.test i).geometry.sideWeight) →
              ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
                ∀ c i, ChartRawCovered (member c).toPacketAtlas (T.test i) H := by
  classical
  letI := Fintype.ofFinite β
  choose a K model A word Q hcore _ _ _ _ using realized
  choose B hB hb hcoverage using fun c => (Q c).coverage_chart
  choose p hcoverage' using hcoverage
  choose w hw using hcoverage'
  let p₀ := listMaxNat 0 p (Finset.univ : Finset β).toList
  refine ⟨⋂ c, B c, isOpen_iInter_of_finite hB, Set.mem_iInter.2 hb, p₀, ?_⟩
  intro R
  let w₀ := listMax 0 (fun c => w c R) (Finset.univ : Finset β).toList
  refine ⟨w₀, ?_⟩
  intro O hO hfits R' hlabels huses hderivatives hp ι T hrooms hpre hside
  have hmember : ∀ c, ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ChartComparison e) ∧
        ∀ i, ChartRawCovered (member c).toPacketAtlas (T.test i) H := by
    intro c
    have hc : c ∈ (Finset.univ : Finset β).toList :=
      Finset.mem_toList.2 (Finset.mem_univ c)
    have hfit : OrdinaryRoomFits (Q c).core (PacketRequest.empty O)
        { R with ordinaryDomainRequirements := [] } := by
      rw [hcore c]
      exact hfits c
    obtain ⟨H, hH, hcov⟩ := hw c R O
      (fun x hx => Set.mem_iInter.1 (hO hx) c) hfit R'
      hlabels huses hderivatives
      ((le_listMaxNat_of_mem 0 p hc).trans hp) T hrooms hpre
      (fun i => (le_listMax_of_mem 0 (fun c => w c R) hc).trans (hside i))
    refine ⟨H, hH, ?_⟩
    rw [hcore c] at hcov
    exact hcov
  choose H hH hcov using hmember
  refine ⟨⟨((Finset.univ : Finset β).toList.map (fun c => (H c).comparisons)).flatten⟩,
    ?_, ?_⟩
  · intro e he
    obtain ⟨l, hl, hel⟩ := List.mem_flatten.1 he
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hl
    exact hH c e hel
  · intro c i
    refine chartRawCovered_mono (fun e he => ?_) (hcov c i)
    exact List.mem_flatten.2 ⟨(H c).comparisons,
      List.mem_map.2 ⟨c, Finset.mem_toList.2 (Finset.mem_univ c), rfl⟩, he⟩

/-- Join context and member coverage on the same supplied family before a
response chooses its room restriction.
Source: `03-separation.tex:91–112`; `04-calculus.tex:46–70,90–158`. -/
theorem chartRawCoverage_with_context
    {β : Type} (context : PacketCore (FlagLift F) F n b)
    (member : β → PacketCore (FlagLift F) F n b)
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (hcontext : ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ i, ChartRawCovered context.toPacketAtlas (T.test i) H)
    (hmembers : ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ c i, ChartRawCovered (member c).toPacketAtlas (T.test i) H) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      (∀ i, ChartRawCovered context.toPacketAtlas (T.test i) H) ∧
      ∀ c i, ChartRawCovered (member c).toPacketAtlas (T.test i) H := by
  obtain ⟨H₀, hH₀, hcov₀⟩ := hcontext
  obtain ⟨H₁, hH₁, hcov₁⟩ := hmembers
  refine ⟨⟨H₀.comparisons ++ H₁.comparisons⟩, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact hH₀ e he
    · exact hH₁ e he
  · intro i
    exact chartRawCovered_mono (fun _ he => List.mem_append_left _ he) (hcov₀ i)
  · intro c i
    exact chartRawCovered_mono (fun _ he => List.mem_append_right _ he) (hcov₁ c i)

end Hilbert16.RawPackets
