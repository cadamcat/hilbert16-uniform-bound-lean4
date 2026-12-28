import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationPoint
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.InterpolationFamily.ControlledOrdinaryInterpolants
import Hilbert16.Blueprint.FlagCalculus.OldTrialConstruction
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.RealImplicitPathFamily
import Hilbert16.Blueprint.FlagCalculus.RealImplicitJets.SlowRealBranchJets
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.RealTrialInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.TrialReference
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Finite raw child access at actual trial inputs

The old response retains a prescribed owning-fringe sample and its actual
independent inputs. Requested children have one outer determination, also
at the terminal level. These are evaluation data before a new root or a
common numerical coefficient room is constructed.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Retaining the actual free logarithms and ordinary test functions
retains every independent path input. -/
theorem PacketTest.SameInputs.input_eq {d : ℕ} {c : Space d}
    {R R' : PacketRequest m d k c} {T : PacketTest F d c R} {U : PacketTest F d c R'}
    (h : T.SameInputs U) (z : ℂ) : T.input z = U.input z := by
  rcases h with ⟨hf, _, _, _, _, ho⟩
  simp only [PacketTest.input, hf, ho]

/-- A selected old child is evaluated on its parent's owning fringe. -/
def owningChildUse (sign : Bool) (band : Fin m) (a : ℝ) : PacketDomainUse m where
  sign := sign
  label := PacketLabel.child band 0 a
  backgroundNode := none
  owner := band
  region := .fringe

/-- Actual finite old responses at the prescribed trial inputs. Their
owning fringes and readiness still contain the original samples after
narrowing. Finite labels use the already selected old request; no raw
coefficient tube or numerical Jacobian estimate is assumed.
Source: 04-calculus.tex:795–855,1006–1031,1080–1087. -/
structure FiniteOldTrialResponse (S : RealSquarePacketSystem P)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {points : ι → ℂ} {target : ι → ComplexSpace q} {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    (V : OldTrialEvaluations G O unknown) where
  response : ∀ i, PacketResponse (V.family i) (V.evaluation i)
  fringe : ∀ i j, points j ∈
    (((response i).family.test j).geometry.room (G.sign j) (G.band j)).fringe
  anchor : ∀ i j, ((response i).family.test j).workingAnchor ≤ (points j).re
  family_ready : ∀ i j, (response i).family.threshold.Ready
    ((response i).family.test j).path (points j).re
  bounds_ready : ∀ i j, (response i).bounds.threshold.Ready
    ((response i).family.test j).path (points j).re
  outerLift : ι → Tag
  child_lift : ∀ i j a,
    (G.sign j, PacketLabel.child (G.band j) 0 a) ∈ ((P.data i).plan O).working.labels →
    (((response i).evaluation j).raw (G.sign j) (PacketLabel.child (G.band j) 0 a)).lift =
      outerLift j
  logarithm : ∀ j l, RepresentativeAt (S.context.logarithm (G.sign j) (G.band j) l)
    (G.lift j) (ordinaryGraphInput ((A.test j).input (points j)) (target j))
  background : ∀ j l, RepresentativeAt (S.context.background (G.sign j) (G.band j) l)
    (G.lift j) (ordinaryGraphInput ((A.test j).input (points j)) (target j))

/-- The post-response functions are exactly the original trial inputs,
throughout the path and before any root graph has been imposed. -/
theorem FiniteOldTrialResponse.input {S : RealSquarePacketSystem P}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {points : ι → ℂ} {target : ι → ComplexSpace q} {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    {V : OldTrialEvaluations G O unknown} (L : FiniteOldTrialResponse S V)
    (i : Fin q) (j : ι) (z : ℂ) :
    ((L.response i).family.test j).input z =
      ordinaryGraphInput ((A.test j).input z) (unknown j z) :=
  ((L.response i).same_inputs j).input_eq z |>.symm.trans (V.input i j z)

/-- The actual requested owning-fringe use gives the child's domain at
the retained sample, including when its label is terminal. -/
theorem FiniteOldTrialResponse.child_domain {S : RealSquarePacketSystem P}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {points : ι → ℂ} {target : ι → ComplexSpace q} {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    {V : OldTrialEvaluations G O unknown} (L : FiniteOldTrialResponse S V)
    (i : Fin q) (j : ι) (a : ℝ)
    (hu : owningChildUse (G.sign j) (G.band j) a ∈
        ((P.data i).plan O).working.domainUses) :
    points j ∈ ((L.response i).evaluation j).domain (G.sign j)
      (PacketLabel.child (G.band j) 0 a) :=
  ((L.response i).bounds.coverage j (points j)
    ⟨(sub_le_self _ ((P.data i).plan O).working.backstep_nonnegative).trans (L.anchor i j),
      L.bounds_ready i j⟩).1 _ _
    (Or.inr ⟨owningChildUse (G.sign j) (G.band j) a, hu, rfl, rfl, rfl,
      Or.inr (Or.inl ⟨rfl, rfl⟩), L.fringe i j⟩)

/-- Every finite requested child supplies all independent jets of its
original representative at the exact trial target and common outer lift. -/
theorem FiniteOldTrialResponse.child_representative {S : RealSquarePacketSystem P}
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {points : ι → ℂ} {target : ι → ComplexSpace q} {G : OldTrialGerms P A points target}
    {O : PacketRequest m (n + q) k (Fin.append b root)} {unknown : ι → ℂ → ComplexSpace q}
    {V : OldTrialEvaluations G O unknown} (L : FiniteOldTrialResponse S V)
    (i : Fin q) (j : ι) (a : ℝ)
    (hl : (G.sign j, PacketLabel.child (G.band j) 0 a) ∈
      ((P.data i).plan O).working.labels)
    (hu : owningChildUse (G.sign j) (G.band j) a ∈
        ((P.data i).plan O).working.domainUses) :
    ∃ r : RepresentativeAt ((P.equation i).raw (G.sign j) (PacketLabel.child (G.band j) 0 a))
        (L.outerLift j) (ordinaryGraphInput ((A.test j).input (points j)) (target j)),
      ∀ word, (((L.response i).evaluation j).raw (G.sign j)
        (PacketLabel.child (G.band j) 0 a)).jet word (points j) =
          complexIndependentJet word (((P.equation i).raw (G.sign j)
            (PacketLabel.child (G.band j) 0 a)).value r.representative)
              (ordinaryGraphInput ((A.test j).input (points j)) (target j)) := by
  obtain ⟨r, hr⟩ := (((L.response i).evaluation j).raw (G.sign j)
    (PacketLabel.child (G.band j) 0 a)).sample_representative (L.child_domain i j a hu)
  have hi : ((L.response i).family.test j).input (points j) =
      ordinaryGraphInput ((A.test j).input (points j)) (target j) := by
    rw [L.input, V.target]
  refine ⟨⟨r.representative, ?_, r.same_lift.trans (L.child_lift i j a hl)⟩, ?_⟩
  · rw [← hi]
    exact r.contains
  · intro word
    simpa only [hi] using hr word

/-- The old primitive or previous-chart construction supplies finite raw
child evaluations, rather than only zero-prefix trial germs. Source
preparation, finite requests and interpolation orders precede families;
far thresholds and individual starts precede every target. The resulting
response retains each actual sample in its ready owning fringe.

This is a source-data obligation for a chart stack. It neither prescribes
a common coefficient tube nor assumes a new root or its estimates.
The responses are asked on controlled families of the prepared request: each
test in the rooms the old chart asks (`OldChartTrialConstruction.rooms`, which contain
the request's angular rooms, `OldChartTrialConstruction.angular`), with
common Taylor-error bounds at the working Taylor order (04-calculus.tex:46–70,
663–673).
Source: 04-calculus.tex:46–70,663–694,795–855,1006–1087. -/
structure OldFiniteChartTrialConstruction (S : RealSquarePacketSystem P)
    (R₀ : RealRegularImplicitProblem (n + k) q) (B : RealOrdinaryBranch R₀) where
  old : OldChartTrialConstruction P R₀ B
  prepare : (R : PacketRequest m n k b) →
    PacketRequest m (n + q) k (Fin.append b root) →
    OrdinaryInterpolationRequest q R₀.root → PacketRequest m n k b
  refines : ∀ (R : PacketRequest m n k b) O Q,
    R.Refines (old.access.prepare (prepare R O Q) O Q).working
  source_family : ∀ (R : PacketRequest m n k b)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (Q : OrdinaryInterpolationRequest q R₀.root),
      ∃ A : ControlledPacketTests F b (old.access.prepare (prepare R O Q) O Q).working Unit,
        A.Covers (old.access.prepare (prepare R O Q) O Q).comparisons ∧
        Nonempty (RealImplicitReferenceFamily S R₀ B A)
  construct : ∀ (R : PacketRequest m n k b)
    (O : PacketRequest m (n + q) k (Fin.append b root))
    (Q : OrdinaryInterpolationRequest q R₀.root) (scheme : OrdinaryInterpolationScheme Q)
    (ι : Type) (A : ControlledPacketTests F b
      (old.access.prepare (prepare R O Q) O Q).working ι),
    A.Covers (old.access.prepare (prepare R O Q) O Q).comparisons →
    RealImplicitReferenceFamily S R₀ B A →
    (∀ j, old.rooms (prepare R O Q) O Q (A.test j)) →
    OrdinaryTaylorControl A (old.access.prepare (prepare R O Q) O Q).working.taylorOrder →
    old.access.previousOrder ≤ Q.lowerOrder →
    ∀ (d : ℕ) (M : ℝ) (T : RealImplicitPathFamily R₀ d M ι),
    (∀ j u, T.start j < u → T.path j u = packetRealSourcePath (A.test j) u) →
    ∀ J : SlowRealBranchJets B T,
      ∃ (H : RateThreshold m) (start : ι → ℝ),
        (∀ j, T.start j ≤ start j) ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
        ∀ (D : RealBranchTrialData B T scheme)
          (U : ControlledOrdinaryInterpolants (realBranchInterpolationInput J D))
          (sign : ι → Bool) (band : ι → Fin m),
          (∀ j, interpolationPoint (D.datum j) ∈
            ((A.test j).geometry.room (sign j) (band j)).fringe) →
          (∀ j, (A.test j).workingAnchor ≤ (D.datum j).anchor) →
          (∀ j, A.threshold.Ready (A.test j).path (D.datum j).anchor) →
          (∀ j, H.Ready (A.test j).path (D.datum j).anchor) →
          (∀ j, start j < (D.datum j).anchor) →
          ∃ G : OldTrialGerms P A (fun j => interpolationPoint (D.datum j))
              (fun j => (D.datum j).target),
            G.sign = sign ∧ G.band = band ∧
            ∃ V : OldTrialEvaluations G O (fun j => (U.family.test j).value),
              Nonempty (OldTrialRealAnchoring V (fun j => (D.datum j).anchor)) ∧
              Nonempty (FiniteOldTrialResponse S V)

#print axioms PacketTest.SameInputs.input_eq
#print axioms owningChildUse
#print axioms FiniteOldTrialResponse.input
#print axioms FiniteOldTrialResponse.child_domain
#print axioms FiniteOldTrialResponse.child_representative

end Hilbert16.Blueprint
