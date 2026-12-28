import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Comparison thresholds for estimates on a selected response -/

noncomputable section

namespace Hilbert16.Blueprint.FlagPacketResponse

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {ι : Type} {A : ControlledPacketTests F b R ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)}

/-- Join the comparisons of the seed response, its forward interval and
the new estimate on that same response. Both the original forward ray
and the selected evaluation are available at the resulting times.
Source: 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–158,245–313. -/
theorem jointWindow (N : FlagPacketResponse A seed) (kept : N.CoversSeedWindow)
    (K : RateThreshold m)
    (ex : ∀ e ∈ K.comparisons, ∃ t ∈ N.family.threshold.comparisons, e.1 = t.1) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ i u, H.Ready (A.test i).path u → N.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).InWindow H u → (N.family.test i).InWindow K u := by
  obtain ⟨J, provenance, starts⟩ := kept
  refine ⟨⟨N.threshold.comparisons ++ (J.comparisons ++ K.comparisons)⟩, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with hn | hjk
    · exact N.threshold_expressions e hn
    rcases List.mem_append.mp hjk with hj | hk
    · exact provenance e hj
    obtain ⟨f, hf, first⟩ := ex e hk
    obtain ⟨g, hg, second⟩ := N.family_threshold_expressions f hf
    exact ⟨g, hg, first.trans second⟩
  · exact fun _ _ ht e he => ht e (List.mem_append_left _ he)
  · intro i u time
    refine ⟨starts i u ⟨time.1, fun e he =>
      time.2 e (List.mem_append_right _ (List.mem_append_left _ he))⟩, ?_⟩
    exact RateThreshold.ready_congr (N.same_inputs i).2.1 (N.same_inputs i).2.2.2.2.1
      (fun e he => time.2 e (List.mem_append_right _ (List.mem_append_right _ he)))

end Hilbert16.Blueprint.FlagPacketResponse
