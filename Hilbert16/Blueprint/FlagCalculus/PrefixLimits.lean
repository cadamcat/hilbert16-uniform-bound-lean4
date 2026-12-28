import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Cleanup.RawZeroFringeEstimateOn
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Uniform leading limits for actual selected prefixes

The remaining normalization is evaluated in the current band background.
The usable part of a band ends at its buffered side. A finite request fixes
the required prefixes before common estimates are obtained on a family.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open Hilbert16.InversePackets.DatumEstimates (RawZeroFringeEstimateOn)
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The positive-real-part portion used for packet limits, including the
owning fringe and the buffered side. Source: 03-separation.tex:237–253. -/
def usablePacketBand (T : PacketTest F n b R) (sign : Bool) (j : Fin m) : Set ℂ :=
  {z ∈ (T.geometry.room sign j).domain |
    signedHeight sign z ≤ (T.geometry.room sign j).side z.re}

/-- A first paired leaf, with zero meaning the full analytic germ. -/
def FirstPairedExponent (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m) : Prop :=
  (∃ sign, (C.tree.array sign).coeff ν ≠ 0) ∧
    ∀ sign μ, μ < ν → (C.tree.array sign).coeff μ = 0

/-- The actual raw selected prefix with only its remaining exponents
normalized, all at the current background. Source: 03-separation.tex:237–244. -/
def prefixLeadingFormula (C : PacketCore Tag F n b) (ν : Retest.FlagExponent m)
    (sign : Bool) (j : Fin m) : PacketFormula C :=
  .mul (.atom (.raw sign ⟨j.castSucc, PacketLabel.takePrefix (exponentCoordinates m ν) j⟩))
    (PacketFormula.normalization sign j (fun l => if j ≤ l then exponentCoordinates m ν l else 0))

/-- Zeroth-order leading estimates on the actual raw prefixes. The numerical
threshold for each accuracy is common to the full controlled family; it
does not impose a common return time to deeper ordinary rooms.
Source: 03-separation.tex:237–253,1288–1326,1409–1427. -/
structure UniformPrefixLeadingFamily (C : PacketCore Tag F n b)
    (ν : Retest.FlagExponent m) (A : ControlledPacketTests F b R ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) where
  constant : ℝ
  constant_positive : 0 < constant
  threshold : RateThreshold m
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ A.threshold.comparisons, e.1 = t.1
  /-- The common threshold supplies the leading formula on each usable band.
  Source: 03-separation.tex:1335–1354 and 04-calculus.tex:46–77,569–586. -/
  evaluation : ∀ i sign j, FormulaEvaluation (E i) (prefixLeadingFormula C ν sign j)
    ((A.test i).admittedRegion threshold sign j .band)
  bound : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j →
    (A.test i).workingAnchor ≤ z.re → threshold.Ready (A.test i).path z.re →
      ‖(evaluation i sign j).jet [] z‖ ≤ constant
  convergence : ∀ η : ℝ, 0 < η → ∃ H : RateThreshold m,
    (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j →
      (A.test i).workingAnchor ≤ z.re → H.Ready (A.test i).path z.re →
        ‖(evaluation i sign j).jet [] z -
          (C.coefficient true (exponentCoordinates m ν)).value ((A.test i).ordinary.value z)‖ ≤ η

/-- Finite, nonvacuous leading-prefix constructions for one first leaf.
The actual prefix labels and representative room are explicitly retained.
Source: 03-separation.tex:1288–1326,1335–1427. -/
structure PrefixLeadingSeparation (C : PacketCore Tag F n b) (D : PacketData C)
    (ν : Retest.FlagExponent m) where
  coefficient_equal : (C.tree.array true).coeff ν = (C.tree.array false).coeff ν
  plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R
  prefix_labels : ∀ R sign j,
    (sign, ⟨j.castSucc, PacketLabel.takePrefix (exponentCoordinates m ν) j⟩) ∈
      (plan R).working.labels
  ordinary_domain : ∀ R, (plan R).working.ordinary.larger ⊆
    (C.coefficient true (exponentCoordinates m ν)).domain
  lateral_values : ∀ R sign x, x ∈ (plan R).working.ordinary.larger →
    (C.coefficient sign (exponentCoordinates m ν)).value x =
      (C.coefficient true (exponentCoordinates m ν)).value x
  estimates : ∀ (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (plan R).working ι),
    A.Covers (plan R).comparisons → ∀ E : ∀ i, PacketEvaluation C (A.test i),
      ∃ response : PacketResponse A E,
        Nonempty (UniformPrefixLeadingFamily C ν response.family response.evaluation)

/-- The angular leading conclusion required by differentiated positive
calculus, including derivative packets. It concerns actual current-band
normalized functions, rather than only real-locus leading alternatives. -/
def PacketPrefixLeadingSeparationTheorem : Prop :=
  ∀ (Tag : Type) (m n k : ℕ) (F : FlagSignature m k) (b : Space n)
    (C : PacketCore Tag F n b) (D : PacketData C) (ν : Retest.FlagExponent m),
    FirstPairedExponent C ν → Nonempty (PrefixLeadingSeparation C D ν)

/-- The working request is the one actually planned by the datum. Readiness
is indexed by the strengthened input and by the request paying for it.
Source: 03-separation.tex:91–112,1335–1374; 04-calculus.tex:46–77. -/
structure PreparedPrefixRequest (D : PacketData C)
    (Ready : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (R : PacketRequest m n k b) where
  input : PacketRequest m n k b
  paying : PacketRequest m n k b
  refines : R.Refines input
  ready : Ready input paying
  working_refines : input.Refines (D.plan paying).working

/-- The formal parameters for admission keep the Blueprint independent of
any particular construction of the continuation. -/
abbrev PrefixResponseAdmission (D : PacketData C) :=
  ∀ (Q : PacketRequest m n k b) (ι : Type) (A : ControlledPacketTests F b (D.plan Q).working ι)
    (E : ∀ i, PacketEvaluation C (A.test i)), PacketResponse A E → Prop

/-- A single finite preparation and its common response on a controlled family.
The chosen transition and background cuts and both estimates are read on the
family and the evaluations of that response.
Source: 03-separation.tex:1288–1374; 04-calculus.tex:46–77,108–122. -/
structure PreparedPrefixSeparation (D : PacketData C)
    (Ready : PacketRequest m n k b → PacketRequest m n k b → Prop)
    (Admits : PrefixResponseAdmission D) where
  prepare : ∀ R, PreparedPrefixRequest D Ready R
  coefficient_equal : ∀ ν, FirstPairedExponent C ν →
    (C.tree.array true).coeff ν = (C.tree.array false).coeff ν
  prefix_labels : ∀ R ν, FirstPairedExponent C ν → ∀ sign (j : Fin m),
    (sign, ⟨j.castSucc, PacketLabel.takePrefix (exponentCoordinates m ν) j⟩) ∈
      (D.plan (prepare R).paying).working.labels
  ordinary_domain : ∀ R ν, FirstPairedExponent C ν →
    (D.plan (prepare R).paying).working.ordinary.larger ⊆
      (C.coefficient true (exponentCoordinates m ν)).domain
  lateral_values : ∀ R ν, FirstPairedExponent C ν → ∀ sign x,
    x ∈ (D.plan (prepare R).paying).working.ordinary.larger →
      (C.coefficient sign (exponentCoordinates m ν)).value x =
        (C.coefficient true (exponentCoordinates m ν)).value x
  /-- Select one response on the paying family with the planned main and background
  truncations.
  See 03-separation.tex:1288–1307,1335–1354 and 04-calculus.tex:46–77,141–158. -/
  response : ∀ R (ι : Type) (A : ControlledPacketTests F b (D.plan (prepare R).paying).working ι),
    A.Covers (D.plan (prepare R).paying).comparisons → D.familyRooms (prepare R).paying ι A →
    OrdinaryTaylorControl A (D.plan (prepare R).paying).working.taylorOrder →
    ∀ E : ∀ i, PacketEvaluation C (A.test i),
      ∃ response : PacketResponse A E,
        Admits (prepare R).paying ι A E response ∧
        (∀ i, (response.family.test i).ordinary = (A.test i).ordinary) ∧
        (∀ i, (A.test i).workingAnchor ≤ (response.family.test i).workingAnchor) ∧
        (∀ t ht, (response.bounds.transition t ht).truncation =
          (D.plan (prepare R).paying).truncation t ht) ∧
        (∀ l sign j t ht matchAt, (response.bounds.background_transition l sign j t ht matchAt).truncation =
          (D.plan (prepare R).paying).backgroundTruncation l sign j t ht matchAt) ∧
        Nonempty (RawZeroFringeEstimateOn (prepare R).input.domainUses
          response.family response.evaluation) ∧
        ∀ ν, FirstPairedExponent C ν →
          Nonempty (UniformPrefixLeadingFamily C ν response.family response.evaluation)

/-- The support theorem supplies exactly the first-leaf input of the
angular prefix construction. Source: 03-separation.tex:214–220,1288–1294. -/
theorem first_paired_exponent (C : PacketCore Tag F n b) (h : ¬ C.tree.array.IsZero) :
    ∃ ν, FirstPairedExponent C ν := by
  exact first_paired_coefficient C.tree.array h

#print axioms first_paired_exponent

end Hilbert16.Blueprint
