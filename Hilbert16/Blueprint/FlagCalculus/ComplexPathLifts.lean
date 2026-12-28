import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.InterpolationTests
import Hilbert16.Blueprint.FlagCalculus.ProbeFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Complete-path lifts through complex independent inputs

Finite lower-jet interpolation preserves the actual complex input and the
primitive determination. Only the interpolated paths must support all later
finite requests. The original finite-order tests keep their own functions.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Bounds for the interpolated complete paths are chosen before the actual
complex samples. Source: 03-separation.tex:91–112; 04-calculus.tex:704–794. -/
structure ComplexPathLiftControl where
  constant : ℝ
  constant_positive : 0 < constant
  smallJets : ℝ → VanishingModulus
  geometryError : VanishingModulus
  polylogPower : ℕ
  bufferPower : ℕ

/-- Actual complete paths through the old complex independent inputs. Both
families use full planned packet evaluations. Interpolation changes the ordinary
input, keeping the complex target and the identifying real jets on the same
free path. The finite atom representatives have the same local germ, including
when their tags differ. The common quantitative controls precede all samples.
Source: 03-separation.tex:78–112; 04-calculus.tex:225–227,239–241,692–705. -/
structure ComplexPacketLiftFamily {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b (D.plan R).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (atoms : List (PacketAtom C))
    (points : ι → ℂ) (K : ComplexPathLiftControl) where
  request : PacketRequest m n k b
  family : ControlledPacketTests F b (D.plan request).working ι
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  covers : family.Covers (D.plan request).comparisons
  order : D.coherenceOrder ≤ (D.plan request).working.jetOrder
  supply : PacketPathSupply C D
  history : ι → supply.History
  history_request : ∀ i, (supply.state (history i)).request = (D.plan request).working
  history_test : ∀ i, HEq ((supply.state (history i)).family.test ()) (family.test i)
  history_lifts : ∀ i, ((supply.state (history i)).evaluation ()).lift = (evaluation i).lift
  freeLog : ∀ i, (family.test i).path.freeLog = (A.test i).path.freeLog
  jets : ∀ i, TestsJetEquivalent D.coherenceOrder (A.test i) (family.test i) (points i)
  input : ∀ i, (family.test i).input (points i) = (A.test i).input (points i)
  anchor : ∀ i, (family.test i).workingAnchor ≤ (points i).re
  ready : ∀ i, family.threshold.Ready (family.test i).path (points i).re
  common_bound : family.commonBound ≤ K.constant
  small_jets : ∀ L u, (family.smallJets L).value u ≤ (K.smallJets L).value u
  geometry_error : ∀ u, family.geometry_error.value u ≤ K.geometryError.value u
  polylog_bound : ∀ i, (family.test i).geometry.polylogPower ≤ K.polylogPower
  buffer_bound : ∀ i, (family.test i).geometry.bufferPower ≤ K.bufferPower
  domains : ∀ i a, a ∈ atoms → points i ∈ a.domain (evaluation i)
  germs : ∀ i a, a ∈ atoms →
    ∀ (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input (points i)))
      (r' : RepresentativeAt a.function ((a.evaluation (evaluation i)).lift)
        ((family.test i).input (points i))),
      a.function.value r.representative =ᶠ[𝓝 ((A.test i).input (points i))]
        a.function.value r'.representative

/-- Complex-point continuation of the independent-test requirement. A finite
plan and a common far threshold precede all sample points; only the selected
interpolants, rather than arbitrary finite-order tests, are prolonged to
every later request. This retains actual local functions and primitive lifts.
Source: 03-separation.tex:78–112; 04-calculus.tex:223–241,663–794. -/
structure PacketComplexPathSupply (C : PacketCore Tag F n b) (D : PacketData C) where
  prepare : PacketRequest m n k b → PacketRequest m n k b
  refines : ∀ R : PacketRequest m n k b, R.Refines (D.plan (prepare R)).working
  retained_joins : ∀ R, (D.plan (prepare R)).working.retainedJoins = R.retainedJoins
  buffer_requests : ∀ R p, p ∈ R.angularBufferPowers →
    p ∈ (D.plan (prepare R)).working.angularBufferPowers
  safe_interval : ∀ R, (D.plan (prepare R)).working.safeIntervalLength ≤ R.safeIntervalLength
  collar_window : ∀ R, R.collarWindowConstant ≤ (D.plan (prepare R)).working.collarWindowConstant
  order : ∀ R, D.coherenceOrder ≤ (D.plan (prepare R)).working.jetOrder
  lifts : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (D.plan (prepare R)).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)),
    A.Covers (D.plan (prepare R)).comparisons → ∀ atoms : List (PacketAtom C),
      ∃ K : ComplexPathLiftControl, ∃ H : RateThreshold m,
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ points : ι → ℂ,
          (∀ i, (A.test i).workingAnchor ≤ (points i).re) →
          (∀ i, H.Ready (A.test i).path (points i).re) →
          (∀ i, points i ∈ (A.test i).ordinary.domain ∧ points i ∈ (A.test i).path.domain) →
          (∀ i a, a ∈ atoms → points i ∈ a.domain (E i)) →
            Nonempty (ComplexPacketLiftFamily A E atoms points K)

/-- Complex-point continuation at every actual packet, including packets
formed by independent differentiation. -/
def PacketComplexPathSupplyTheorem : Prop :=
  ∀ (Tag : Type) (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : PacketCore Tag F n b) (D : PacketData C), Nonempty (PacketComplexPathSupply C D)

/-- A path evaluation supplies an actual ambient representative at its point,
with every jet taken before path substitution. -/
theorem LiftedEvaluation.sample_representative {s : ℕ} {g : LiftedFunction Tag s}
    {domain : Set ℂ} {input : ℂ → ComplexSpace s} (E : LiftedEvaluation g domain input)
    {z : ℂ} (hz : z ∈ domain) :
    ∃ r : RepresentativeAt g E.lift (input z),
      ∀ word, E.jet word z = complexIndependentJet word (g.value r.representative) (input z) := by
  obtain ⟨W, r, _, hW, hlift, hrep⟩ := E.locally_represented z hz
  exact ⟨⟨r, (hrep z ⟨hW, hz⟩).1, hlift⟩, (hrep z ⟨hW, hz⟩).2⟩

/-- The local germ identity compares values at the exact original input. -/
theorem ComplexPacketLiftFamily.representative_values
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (D.plan R).working ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {atoms : List (PacketAtom C)}
    {points : ι → ℂ} {K : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily A E atoms points K) (i : ι) (a : PacketAtom C)
    (ha : a ∈ atoms)
    (r : RepresentativeAt a.function ((a.evaluation (E i)).lift) ((A.test i).input (points i)))
    (r' : RepresentativeAt a.function ((a.evaluation (L.evaluation i)).lift)
      ((L.family.test i).input (points i))) : r.value = r'.value := by
  change a.function.value r.representative ((A.test i).input (points i)) =
    a.function.value r'.representative ((L.family.test i).input (points i))
  exact (L.germs i a ha r r').eq_of_nhds.trans
    (congrArg (a.function.value r'.representative) (L.input i).symm)

/-- Exact zeroth independent jets transport through the chosen finite-jet
interpolants, with no inference from formal arrays or pointwise bounds. -/
theorem ComplexPacketLiftFamily.zeroth_jet
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (D.plan R).working ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {atoms : List (PacketAtom C)}
    {points : ι → ℂ} {K : ComplexPathLiftControl}
    (L : ComplexPacketLiftFamily A E atoms points K) (i : ι) (a : PacketAtom C)
    (ha : a ∈ atoms) (hz : points i ∈ a.domain (E i)) :
    (a.evaluation (E i)).jet [] (points i) =
      (a.evaluation (L.evaluation i)).jet [] (points i) := by
  obtain ⟨r, hr⟩ := (a.evaluation (E i)).sample_representative hz
  obtain ⟨r', hr'⟩ := (a.evaluation (L.evaluation i)).sample_representative (L.domains i a ha)
  exact (hr []).trans ((L.representative_values i a ha r r').trans (hr' []).symm)

#print axioms LiftedEvaluation.sample_representative
#print axioms ComplexPacketLiftFamily.representative_values
#print axioms ComplexPacketLiftFamily.zeroth_jet

end Hilbert16.Blueprint
