import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.OrdinaryProducers.SectionJet
import Hilbert16.OrdinaryProducers.SectionPullback
import Hilbert16.OrdinaryProducers.SectionRequest
import Hilbert16.OrdinaryProducers.SectionTest
/-!
# Lifted evaluations along the ordinary zero section

A raw representative is smooth on its own open domain. On any open set
whose image under the zero section stays in that domain, each lower
independent jet equals the old jet of the embedded word. A lifted
evaluation of the old function along the thickened input therefore pulls
back to an evaluation of the pulled function along the lower input.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {n k : ℕ}

/-- Every independent jet of a function smooth at one point stays smooth there. -/
theorem complexIndependentJet_contDiffAt {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) {f : ComplexSpace d → ℂ} {x : ComplexSpace d}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) :
    ContDiffAt ℝ (⊤ : ℕ∞) (complexIndependentJet word f) x := by
  induction word with
  | nil =>
    simpa [complexIndependentJet] using hf
  | cons s rest ih =>
    obtain ⟨j, imag⟩ := s
    simpa [complexIndependentJet] using
      ((ih.fderiv_right (by simp)).clm_apply
        (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞)
          (fun _ : ComplexSpace d =>
            Pi.single j (if imag then Complex.I else (1 : ℂ))) x))

/-- On an open set carried into the domain by the section, lower jets match
the old jets of the embedded words. -/
theorem complexIndependentJet_zeroSection_on
    (word : List (ComplexDerivativeSlot (n + k)))
    {f : ComplexSpace ((n + 1) + k) → ℂ}
    {U : Set (ComplexSpace ((n + 1) + k))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    {V : Set (ComplexSpace (n + k))} (hV : IsOpen V)
    (hsec : MapsTo (complexZeroSection n k) V U) :
    EqOn (complexIndependentJet word (fun y => f (complexZeroSection n k y)))
      (fun x => complexIndependentJet (word.map (embedZeroSectionSlot n k)) f
        (complexZeroSection n k x)) V := by
  induction word with
  | nil =>
    intro x hx
    rfl
  | cons s rest ih =>
    intro x hx
    obtain ⟨j, imag⟩ := s
    let L := complexZeroSection n k
    let LR := L.restrictScalars ℝ
    let dir : ℂ := if imag then Complex.I else 1
    let g := complexIndependentJet rest (fun y => f (L y))
    let h := complexIndependentJet (rest.map (embedZeroSectionSlot n k)) f
    have hgh : EqOn g (fun y => h (L y)) V := ih
    have hxU : L x ∈ U := hsec hx
    have hdiff : DifferentiableAt ℝ h (LR x) := by
      rw [show LR x = L x from (congrFun (ContinuousLinearMap.coe_restrictScalars' L) x).symm]
      exact (complexIndependentJet_contDiffAt _
        (hf.contDiffAt (hU.mem_nhds hxU))).differentiableAt (by decide)
    have hfun : g =ᶠ[𝓝 x] fun y => h (LR y) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      rw [show LR y = L y from (congrFun (ContinuousLinearMap.coe_restrictScalars' L) y).symm]
      exact hgh hy
    have hchain : fderiv ℝ g x = (fderiv ℝ h (LR x)).comp LR := by
      rw [Filter.EventuallyEq.fderiv_eq hfun]
      have hcomp : (fun y => h (LR y)) = h ∘ LR := funext fun _ => rfl
      rw [hcomp]
      rw [fderiv_comp (f := LR) (g := h) (x := x) hdiff LR.differentiableAt]
      rw [ContinuousLinearMap.fderiv]
    simp only [complexIndependentJet, List.map_cons, embedZeroSectionSlot]
    change fderiv ℝ g x (Pi.single j dir) =
      fderiv ℝ h (L x) (Pi.single (embedZeroSectionIndex n k j) dir)
    rw [show L x = LR x from congrFun (ContinuousLinearMap.coe_restrictScalars' L) x]
    rw [hchain, ContinuousLinearMap.comp_apply]
    refine congrArg (fderiv ℝ h (LR x)) ?_
    exact (congrFun (ContinuousLinearMap.coe_restrictScalars' L) (Pi.single j dir)).trans
      (complexZeroSection_pi_single n k j dir)

/-- Pull a lifted evaluation back along the zero section.
The recorded jets are the old jets of the embedded words. -/
def pullbackLiftedEvaluation {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {input : ℂ → ComplexSpace (n + k)}
    (E : LiftedEvaluation g D (fun z => complexZeroSection n k (input z))) :
    LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D input where
  lift := E.lift
  jet word z := E.jet (word.map (embedZeroSectionSlot n k)) z
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hjet⟩ := E.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, ?_⟩
    intro w hw
    obtain ⟨hdom, hval⟩ := hjet w hw
    refine ⟨?_, ?_⟩
    · simpa [LiftedFunction.linearPullback] using hdom
    · intro word
      rw [hval (word.map (embedZeroSectionSlot n k))]
      exact (complexIndependentJet_zeroSection_on word (g.domain_open r) (g.smooth r)
        ((g.domain_open r).preimage (complexZeroSection n k).continuous)
        (mapsTo_preimage (complexZeroSection n k) (g.domain r)) hdom).symm

/-- Read a lifted evaluation along an equal input path. The jets stay put. -/
def realignLiftedEvaluation {Tag : Type} {d : ℕ}
    {g : LiftedFunction Tag d} {D : Set ℂ}
    {input input' : ℂ → ComplexSpace d}
    (h : input = input') (E : LiftedEvaluation g D input) :
    LiftedEvaluation g D input' where
  lift := E.lift
  jet := E.jet
  locally_represented := by
    intro z hz
    obtain ⟨W, r, hW, hzW, htag, hjet⟩ := E.locally_represented z hz
    refine ⟨W, r, hW, hzW, htag, ?_⟩
    intro w hw
    obtain ⟨hdom, hval⟩ := hjet w hw
    refine ⟨?_, ?_⟩
    · simpa [h] using hdom
    · intro word
      simpa [h] using hval word

/-- Pull an evaluation of the old function along a thickened input back to
the lower input. -/
def sectionLiftedEvaluation {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {base : ℂ → ComplexSpace (n + k)}
    {input : ℂ → ComplexSpace ((n + 1) + k)}
    (h : input = fun z => complexZeroSection n k (base z))
    (E : LiftedEvaluation g D input) :
    LiftedEvaluation (g.linearPullback (complexZeroSection n k)) D base :=
  pullbackLiftedEvaluation (realignLiftedEvaluation h E)

theorem sectionLiftedEvaluation_jet {Tag : Type}
    {g : LiftedFunction Tag ((n + 1) + k)}
    {D : Set ℂ} {base : ℂ → ComplexSpace (n + k)}
    {input : ℂ → ComplexSpace ((n + 1) + k)}
    (h : input = fun z => complexZeroSection n k (base z))
    (E : LiftedEvaluation g D input)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    (sectionLiftedEvaluation h E).jet word z =
      E.jet (word.map (embedZeroSectionSlot n k)) z :=
  rfl

/-- The thickened test's evaluation pulls back to the lower test. -/
def pullbackPacketEvaluation {Tag : Type} {m : ℕ} {F : FlagSignature m k}
    {C : PacketCore Tag F (n + 1) 0}
    {R : PacketRequest m n k (0 : Space n)}
    {T : PacketTest F n (0 : Space n) R}
    (E : PacketEvaluation C (thickenPacketTest T)) :
    PacketEvaluation (pullbackCore C) T where
  domain := E.domain
  domain_open := E.domain_open
  raw sign α :=
    sectionLiftedEvaluation (funext (thickenPacketTest_input T)) (E.raw sign α)
  coverageThreshold := E.coverageThreshold
  coverage_ready := E.coverage_ready
  requested_band := fun sign j α hmem => E.requested_band sign j α hmem
  lift := E.lift
  root_lifts := E.root_lifts
  raw_lift := by
    intro sign j α
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.raw_lift sign j α
  background sign j l :=
    sectionLiftedEvaluation (funext (thickenPacketTest_input T))
      (show LiftedEvaluation (C.background sign j l) (T.geometry.room sign j).domain
          (thickenPacketTest T).input from E.background sign j l)
  logarithm sign j l :=
    sectionLiftedEvaluation (funext (thickenPacketTest_input T))
      (show LiftedEvaluation (C.logarithm sign j l) (T.geometry.room sign j).domain
          (thickenPacketTest T).input from E.logarithm sign j l)
  background_lift := by
    intro sign j l
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.background_lift sign j l
  logarithm_lift := by
    intro sign j l
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.logarithm_lift sign j l
  background_identity := by
    intro sign j l z hz
    rw [sectionLiftedEvaluation_jet]
    exact E.background_identity sign j l z (by simpa [thickenPacketTest] using hz)
  logarithm_identity := by
    intro sign j l z hz
    rw [sectionLiftedEvaluation_jet]
    exact E.logarithm_identity sign j l z (by simpa [thickenPacketTest] using hz)
  backgroundRawDomain := E.backgroundRawDomain
  backgroundRawDomain_open := E.backgroundRawDomain_open
  backgroundRaw l sign α :=
    sectionLiftedEvaluation (funext (thickenPacketTest_input T)) (E.backgroundRaw l sign α)
  backgroundRaw_lift := by
    intro l sign j α
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.backgroundRaw_lift l sign j α
  terminalLift := E.terminalLift
  raw_terminal_lift := by
    intro sign ν
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.raw_terminal_lift sign ν
  backgroundRaw_terminal_lift := by
    intro l sign ν
    simpa [sectionLiftedEvaluation, pullbackLiftedEvaluation, realignLiftedEvaluation] using
      E.backgroundRaw_terminal_lift l sign ν
  background_zero_prefix := by
    intro l sign j
    simpa [thickenPacketTest] using E.background_zero_prefix l sign j
  background_zero_value := by
    intro l sign j word z hz
    rw [sectionLiftedEvaluation_jet, sectionLiftedEvaluation_jet]
    exact E.background_zero_value l sign j (word.map (embedZeroSectionSlot n k)) z
      (by simpa [thickenPacketTest] using hz)
  requested_domains := fun u hu => E.requested_domains u hu
  cutoffDomain := E.cutoffDomain
  cutoff c :=
    sectionLiftedEvaluation (funext (thickenPacketTest_input T)) (E.cutoff c)

#print axioms complexIndependentJet_contDiffAt
#print axioms complexIndependentJet_zeroSection_on
#print axioms pullbackLiftedEvaluation
#print axioms realignLiftedEvaluation
#print axioms sectionLiftedEvaluation
#print axioms sectionLiftedEvaluation_jet
#print axioms pullbackPacketEvaluation

end Hilbert16.OrdinaryProducers
