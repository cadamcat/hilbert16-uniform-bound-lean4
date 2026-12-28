import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
/-!
# The same packet sources and transitions at a higher readiness threshold

Readiness implications restrict the points where estimates are requested.
The source functions, costs, decompositions and transition evaluations stay fixed.
Source: 03-separation.tex:91–112,132–147; 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

def packetSourceRaiseThreshold {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H H' : RateThreshold m}
    (s : PacketSource E sign j H)
    (hReady : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    PacketSource E sign j H' where
  mechanism := s.mechanism
  value := s.value
  support := s.support
  cost := s.cost
  costLower := s.costLower
  costLower_positive := s.costLower_positive
  cost_comparison := fun z hz hr hv => s.cost_comparison z hz (hReady z.re hr) hv
  cost_positive := fun z hz hr hv => s.cost_positive z hz (hReady z.re hr) hv
  prefactor := s.prefactor
  prefactor_positive := s.prefactor_positive
  precision := s.precision
  precision_positive := s.precision_positive
  estimate := fun z hz hr => s.estimate z hz (hReady z.re hr)

def sourceDecompositionRaiseThreshold {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m}
    {a : PacketAtom C} {word : List (ComplexDerivativeSlot (n + k))}
    {direction : DefectDirection (n + k)} {H H' : RateThreshold m}
    (D : SourceDecomposition E sign j a word direction H)
    (hReady : ∀ u, H'.Ready T.path u → H.Ready T.path u) :
    SourceDecomposition E sign j a word direction H' where
  count := D.count
  source := fun q => packetSourceRaiseThreshold (D.source q) hReady
  atom_domain := fun _ hz =>
    D.atom_domain (PacketTest.sourceRegion_mono (fun _ _ _ _ h => h) le_rfl hReady hz)
  exact_sum := fun z hz =>
    D.exact_sum z (PacketTest.sourceRegion_mono (fun _ _ _ _ h => h) le_rfl hReady hz)
  root_count := D.root_count

theorem safeColumnRaiseThreshold {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H H' : RateThreshold m} {K u : ℝ}
    (sc : SafeColumn E H K u)
    (hReady : ∀ v, H'.Ready T.path v → H.Ready T.path v) :
    SafeColumn E H' K u where
  growth := fun sign j α word hw z hz hzu hwin hdem =>
    sc.growth sign j α word hw z hz hzu ⟨hwin.1, hReady z.re hwin.2⟩ hdem
  entering := fun sign j hj α hex word hw z hzcollar hzdom hwin hdem hlog =>
    sc.entering sign j hj α hex word hw z hzcollar hzdom ⟨hwin.1, hReady z.re hwin.2⟩ hdem hlog
  background_growth := fun sign j α l hl word hw z hz hzu hwin hdem =>
    sc.background_growth sign j α l hl word hw z hz hzu ⟨hwin.1, hReady z.re hwin.2⟩ hdem
  background_entering := fun sign j hj α l hl hex word hw z hzcollar hzdom hwin hdem hlog =>
    sc.background_entering sign j hj α l hl hex word hw z hzcollar hzdom
      ⟨hwin.1, hReady z.re hwin.2⟩ hdem hlog

def uniformTransitionRaiseThreshold {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {t : TransitionRequest m} {H H' : RateThreshold m} {K : ℝ}
    (tr : UniformTransition A E t H K)
    (hAbove : ThresholdAbove A H' H) :
    UniformTransition A E t H' K where
  truncation := tr.truncation
  truncation_terms := tr.truncation_terms
  evaluation := fun i => (tr.evaluation i).restrict
    (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hAbove i))
  estimate := fun i word hw z hz =>
    tr.estimate i word hw z (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hAbove i) hz)

def uniformBackgroundTransitionRaiseThreshold {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {M : ℝ} {H H' : RateThreshold m} {K : ℝ}
    (tr : UniformBackgroundTransition A E l sign j M H K)
    (hAbove : ThresholdAbove A H' H) :
    UniformBackgroundTransition A E l sign j M H' K where
  truncation := tr.truncation
  cutoff_positive := tr.cutoff_positive
  truncation_terms := tr.truncation_terms
  evaluation := fun i => (tr.evaluation i).restrict
    (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hAbove i))
  estimate := fun i word hw z hz =>
    tr.estimate i word hw z (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hAbove i) hz)
  zero_child := fun i h word hw z hz =>
    tr.zero_child i h word hw z (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hAbove i) hz)

def uniformBackgroundLabelTransitionRaiseThreshold {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {l : Fin m} {sign : Bool} {j : Fin m} {α : Space j.val} {M : ℝ} {H H' : RateThreshold m} {K : ℝ}
    (tr : UniformBackgroundLabelTransition A E l sign j α M H K)
    (hAbove : ThresholdAbove A H' H) :
    UniformBackgroundLabelTransition A E l sign j α M H' K where
  truncation := tr.truncation
  truncation_terms := tr.truncation_terms
  evaluation := fun i => (tr.evaluation i).restrict
    (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hAbove i))
  estimate := fun i word hw z hz =>
    tr.estimate i word hw z (PacketTest.admittedRegion_mono (fun _ h => h) le_rfl (hAbove i) hz)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
