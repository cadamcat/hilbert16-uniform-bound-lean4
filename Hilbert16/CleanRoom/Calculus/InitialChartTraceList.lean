import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.CleanRoom.Calculus.ChartLeaf
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.TraceChartCopies
import Hilbert16.CleanRoom.Calculus.StartCertificate
/-! # The initial list on the rooms of a primitive replay

The constant chart on the common ordinary and free rooms has a regime
on the reference tail. A primitive with plans and column estimates on
that chart is appended on those rooms and read at the same marks.
Source: `04-calculus.tex:90–158,223–241,1107–1137`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {G : PrimitiveFlagMap model D} {word : List (Fin a)} {E : FlagChartExtension D} {V : Set (Space k)}
  (hm : 0 < m) (opened : IsOpen V) (free : V ⊆ D.freeDomain)

local notation "L" => initialChartCore D hm E V opened free

/-- A packet of the same chart frame is an atom on the constant chart. -/
def initialChartAtom (U : ChartFramePacket G word E V) : FrameAtom L where
  core := U.core
  backgroundAtlas_frame := U.backgroundAtlas_frame
  background_frame := by
    funext sign j i
    rw [U.core.background_raw_identity, U.backgroundAtlas_frame] <;> rfl
  logarithm_frame := U.logarithm_frame
  realLift_frame := U.realLift_frame
  freeDomain_frame := U.freeDomain_frame

/-- The selected primitive has precisely the real points of the initial chart. -/
theorem initialChartAtom_realDomain (U : ChartFramePacket G word E V) :
    (initialChartAtom hm opened free U).core.realDomain = (L).realDomain := by
  ext x
  change x ∈ U.core.realDomain ↔ x ∈ (L).realDomain
  rw [U.core.real_domain_product, (L).real_domain_product, U.ordinaryDomain_frame, U.freeDomain_frame]; rfl

/-- The selected reference tail gives a regime of the common constant chart. -/
theorem initialChartTrace_regime
    (tail : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd n j)) ∈ V) :
    ∃ N : ℕ, ∃ A : PacketRegimeWitness L, ∀ q, A.point q = D.reference (q + N) := by
  obtain ⟨N, covered⟩ := eventually_atTop.mp (flagReference_covered E tail)
  exact ⟨N, referencesRegime L D (fun _ _ => ⟨rfl, rfl⟩) N
    (fun q => covered (q + N) (Nat.le_add_left N q)), fun _ => rfl⟩

end Hilbert16.CleanRoom.JointGrowth
