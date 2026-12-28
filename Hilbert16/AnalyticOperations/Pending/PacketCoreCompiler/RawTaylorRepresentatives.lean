import Hilbert16.AnalyticOperations.LiftedComposition
import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.RawPrefixSupport
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-! # Actual representatives of finite raw Taylor coefficients -/

noncomputable section

namespace Hilbert16.AnalyticOperations

open Hilbert16.Blueprint Set
open scoped Topology BigOperators

private theorem jet_analyticAt {s : ℕ} (word : List (Fin s))
    {f : ComplexSpace s → ℂ} {z : ComplexSpace s} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (analyticCoordinateJet word f) z := by
  induction word with
  | nil => exact hf
  | cons i rest ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single i 1)).analyticAt _).comp ih.fderiv

/-- Every finite coordinate derivative of the operation is holomorphic
on the same argument domain. -/
theorem analyticCoordinateJet_on {s : ℕ} (word : List (Fin s))
    {f : ComplexSpace s → ℂ} {U : Set (ComplexSpace s)} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (analyticCoordinateJet word f) U :=
  fun z hz => jet_analyticAt word (hf z hz)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- All base and increment representatives retain one determination.
Only finitely many reachable colored words occur at a fixed prefix. -/
structure RawTaylorRepresentative (A : PacketTuple C s) (sign : Bool)
    (d : Fin (m + 1)) (μ : Space d.val) where
  base : AnalyticLiftedRepresentative (fun i => (A.core i).raw sign ⟨d, 0⟩)
  factor : ∀ (p : RawPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
    ((A.core (p.2.val q)).raw sign
      ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).Representative
  factor_lift : ∀ p q, ((A.core (p.2.val q)).raw sign
    ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).tag (factor p q) = base.lift

namespace RawTaylorRepresentative

variable {A : PacketTuple C s} {sign : Bool} {d : Fin (m + 1)} {μ : Space d.val}
  (R : RawTaylorRepresentative A sign d μ)

/-- The actual finite intersection of original rooms, cut by argument
admission of the zero-prefix tuple. -/
def domain (U : Set (ComplexSpace s)) : Set (ComplexSpace (n + k)) :=
  R.base.room U ∩ ⋂ (p : RawPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
    ((A.core (p.2.val q)).raw sign
      ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).domain (R.factor p q)

theorem mem_domain (U : Set (ComplexSpace s)) (x : ComplexSpace (n + k)) :
    x ∈ R.domain U ↔ x ∈ R.base.room U ∧
      ∀ (p : RawPrefixTaylorIndex A sign d μ) (q : Fin p.1.val.length),
        x ∈ ((A.core (p.2.val q)).raw sign
          ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).domain (R.factor p q) := by
  simp only [domain, mem_inter_iff, mem_iInter]

theorem domain_open (U : Set (ComplexSpace s)) : IsOpen (R.domain U) :=
  isOpen_interior.inter (isOpen_iInter_of_finite fun p =>
    isOpen_iInter_of_finite fun q =>
      ((A.core (p.2.val q)).raw sign
        ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).domain_open (R.factor p q))

/-- The coefficient is a finite sum of actual raw products and derivatives
of the operation at the actual zero-prefix input tuple. -/
def value (f : ComplexSpace s → ℂ) (x : ComplexSpace (n + k)) : ℂ :=
  ∑ p : RawPrefixTaylorIndex A sign d μ,
    (1 / (p.1.val.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn p.2.val) f (R.base.tuple x) *
      ∏ q : Fin p.1.val.length,
        ((A.core (p.2.val q)).raw sign
          ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).value (R.factor p q) x

/-- Smoothness is proved on the actual finite room from the original raw
smoothness and holomorphy of the finite operation derivatives. -/
theorem smooth (U : Set (ComplexSpace s)) (f : ComplexSpace s → ℂ)
    (hf : AnalyticOnNhd ℂ f U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (R.value f) (R.domain U) := by
  classical
  have htuple : ContDiffOn ℝ (⊤ : ℕ∞) R.base.tuple (R.domain U) := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((A.core i).raw sign ⟨d, 0⟩).smooth (R.base.input i) |>.mono
      (fun x hx => mem_iInter.mp (interior_subset ((R.mem_domain U x).mp hx).1).1 i)
  apply ContDiffOn.sum
  intro p _
  apply ContDiffOn.mul
  · apply ContDiffOn.mul
    · exact contDiffOn_const
    · have hj := analyticCoordinateJet_on (List.ofFn p.2.val) hf
      exact (AnalyticOnNhd.contDiffOn_of_completeSpace
        (AnalyticOnNhd.restrictScalars (𝕜 := ℝ) hj)).comp htuple
          (fun x hx => (interior_subset ((R.mem_domain U x).mp hx).1).2)
  · apply contDiffOn_prod
    intro q _
    exact (((A.core (p.2.val q)).raw sign
      ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).smooth (R.factor p q)).mono
        (fun x hx => ((R.mem_domain U x).mp hx).2 p q)

/-- Coincident determinations give identical finite formulas on their
actual common room, with no extension of an original raw function. -/
theorem overlap (S : RawTaylorRepresentative A sign d μ)
    (htag : R.base.lift = S.base.lift) (U : Set (ComplexSpace s))
    (f : ComplexSpace s → ℂ) : EqOn (R.value f) (S.value f) (R.domain U ∩ S.domain U) := by
  classical
  intro x hx
  have hR := (R.mem_domain U x).mp hx.1
  have hS := (S.mem_domain U x).mp hx.2
  have htuple : R.base.tuple x = S.base.tuple x := by
    funext i
    exact ((A.core i).raw sign ⟨d, 0⟩).overlap (R.base.input i) (S.base.input i)
      ((R.base.same_lift i).trans (htag.trans (S.base.same_lift i).symm))
      ⟨mem_iInter.mp (interior_subset hR.1).1 i,
        mem_iInter.mp (interior_subset hS.1).1 i⟩
  apply Finset.sum_congr rfl
  intro p _
  apply congrArg₂ (· * ·)
  · exact congrArg (fun z => (1 / (p.1.val.length.factorial : ℂ)) *
      analyticCoordinateJet (List.ofFn p.2.val) f z) htuple
  · apply Finset.prod_congr rfl
    intro q _
    exact ((A.core (p.2.val q)).raw sign
      ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).overlap (R.factor p q) (S.factor p q)
        ((R.factor_lift p q).trans (htag.trans (S.factor_lift p q).symm))
        ⟨hR.2 p q, hS.2 p q⟩

end RawTaylorRepresentative

end Hilbert16.AnalyticOperations
