import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.Calculus.ComparisonInterpolation
import Hilbert16.CleanRoom.Calculus.CompositeJets
import Hilbert16.CleanRoom.Calculus.RealBackstep
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
/-! # Trials of the old chart along a family of the solved chart

A family of the solved chart takes its reference backgrounds from the old backgrounds on the real
branch. A strip test which keeps the lower real jets of the ordinary input and of the branch
therefore has the reference jets of the old backgrounds at its point. Such tests are trials of the
old chart over the given family.
Source: `04-calculus.tex:46–77,223–241,663–709,795–855,927–939`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff Topology

open private composition_jet from Hilbert16.CleanRoom.Calculus.CompositeJets

/-- Two curves with the same coordinate jets have the same jets after a smooth map. -/
theorem realJet_comp_eq {p : ℕ} {f f' : ℝ → Space p} {g : Space p → ℂ} {t : ℝ} {r : ℕ}
    (smooth : ContDiffAt ℝ r f t) (smooth' : ContDiffAt ℝ r f' t) (outer : ContDiffAt ℝ r g (f t))
    (jets : ∀ a ≤ r, ∀ j, realJet a (fun x => (f x j : ℂ)) t = realJet a (fun x => (f' x j : ℂ)) t) :
    ∀ a ≤ r, realJet a (fun x => g (f x)) t = realJet a (fun x => g (f' x)) t := by
  refine composition_jet smooth smooth' outer fun a ha => ?_
  have ord : (a : ℕ∞ω) ≤ r := by exact_mod_cast ha
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  congr 1
  funext j
  let L : Space p →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have observe : iteratedDeriv a (L ∘ f) t = iteratedDeriv a (L ∘ f') t := by
    change iteratedDeriv a (fun x => (f x j : ℂ)) t = iteratedDeriv a (fun x => (f' x j : ℂ)) t
    simpa only [iteratedDeriv_eq_iterate, realJet] using jets a ha j
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left smooth ord, L.iteratedFDeriv_comp_left smooth' ord] at observe
  exact Complex.ofReal_injective observe

/-- The real reference of a strip test is smooth.
Source: `04-calculus.tex:46–57`. -/
theorem StripTests.reference_contDiffAt {n : ℕ} {b : Space n} {ι : Type} (O : StripTests n b ι) (i : ι)
    (r : ℕ) (t : ℝ) : ContDiffAt ℝ r (O.reference i) t := by
  refine contDiffAt_pi.mpr fun j => ?_
  have h := (O.reference_smooth i j).contDiffAt (x := t)
  have read : (fun v : ℝ => O.reference i v j) = fun v : ℝ => ((O.reference i v j : ℂ)).re := rfl
  rw [read]
  exact (Complex.reCLM.contDiff.contDiffAt.comp t h).of_le (by exact_mod_cast le_top)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S}

/-- The composite reference over the free path is the input of the old chart on the real branch.
Source: `04-calculus.tex:831–855`. -/
theorem freePathInput_composite {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (branch : Space (n + k) → Space q) (t : ℝ) :
    freePathInput T.path (compositeOldReference T branch) t =
      realOrdinaryGraphInput (packetRealSourcePath T t) (branch (packetRealSourcePath T t)) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;>
      simp only [freePathInput, compositeOldReference, realOrdinaryGraphInput, packetOrdinaryInput,
        packetRealSourcePath, Fin.append_left, Fin.append_right]
  · simp only [freePathInput, realOrdinaryGraphInput, packetFreeInput, packetRealSourcePath,
      Fin.append_right]

/-- Strip tests which carry the lower jets of the composite references are trials of the old chart
along a family of the solved chart. All data are at points of usable bands of the family, past its
cut, with real inputs in the source room of the branch.
Source: `04-calculus.tex:46–77,223–241,663–709,795–855,927–939`. -/
def graphFrameTrials (B : RealOrdinaryBranch R.problem) {W : PacketRequest m n k b} {ι κ : Type}
    {A : ControlledPacketTests F b W ι} (references : ChartReferences B A)
    (free : OldFreePaths (system := S) A) (member : κ → ι) (sign : κ → Bool) (band : κ → Fin m)
    (point : κ → ℂ) (usable : ∀ a, point a ∈ usablePacketBand (A.test (member a)) (sign a) (band a))
    (upward : ∀ a, 0 ≤ signedHeight (sign a) (point a))
    (source : ∀ a, packetRealSourcePath (A.test (member a)) (point a).re ∈ R.problem.sourceDomain)
    (O : StripTests (n + q) (Fin.append b u) κ) (before : ∀ a, O.start a < (point a).re)
    {order : ℕ} (jets : ∀ a c, c ≤ order → ∀ j, realJet c (fun t => (O.reference a t j : ℂ)) (point a).re =
      realJet c (fun t => (compositeOldReference (A.test (member a)) B.value t j : ℂ)) (point a).re)
    (slow : O.SlowAfter O.start)
    {near box : Set (ComplexSpace (n + q))} (compact : IsCompact box) (fit : box ⊆ near)
    (range : ∀ a, MapsTo (O.value a) (interpolationStrip O.width) box)
    (chart : ∀ x ∈ box, (fun j => (x j).re) ∈ S.context.ordinaryDomain) :
    FrameTrials S.context near order (A.reindex member) :=
  have room (a : κ) (t : ℝ) (past : (A.test (member a)).workingAnchor - W.backstep ≤ t) :
      freePathInput (A.test (member a)).path (O.reference a) t ∈ S.context.realDomain := by
    have placed := chart _ (range a (O.onStrip t))
    rw [O.real_value a t] at placed
    refine (S.context.real_domain_product _).mpr ⟨?_, ?_⟩
    · simpa only [freePathInput, Fin.append_left, Complex.ofReal_re] using placed
    · have old := free (member a) t past
      have read : packetFreeInput (packetRealSourcePath (A.test (member a)) t) =
          fun j => (Complex.exp ((A.test (member a)).path.freeLog t j)).re := by
        funext j
        simp only [packetFreeInput, packetRealSourcePath, Fin.append_right]
      rw [read] at old
      simpa only [freePathInput, Fin.append_right] using old
  { tests := O
    box := box
    box_compact := compact
    box_near := fit
    range := range
    sign := sign
    band := band
    point := point
    usable := usable
    upward := upward
    start := fun a => max ((A.test (member a)).workingAnchor - W.backstep) (O.start a)
    start_before := fun a => max_lt ((A.test (member a)).cut_lt_re_of_mem_room (usable a).1) (before a)
    start_after := fun a => le_max_left _ _
    tests_started := fun a => le_max_right _ _
    slow := slow.later fun a => le_max_right _ _
    real_room := fun a t past => room a t ((le_max_left _ _).trans past.le)
    background_jets := fun a l c hc => by
      let T := A.test (member a)
      have cut : T.workingAnchor - W.backstep < (point a).re := T.cut_lt_re_of_mem_room (usable a).1
      have path : AnalyticAt ℝ (packetRealSourcePath T) (point a).re :=
        realTestPath_analyticAt_backstep T S.context.firstBand S.context.firstBand_zero cut
      have branch : AnalyticAt ℝ (fun t => B.value (packetRealSourcePath T t)) (point a).re :=
        (B.analytic _ (source a)).comp path
      have freeSmooth (e : Fin k) :
          AnalyticAt ℝ (fun t : ℝ => (Complex.exp (T.path.freeLog t e)).re) (point a).re := by
        have read := (analyticAt_pi_iff.mp path) (Fin.natAdd n e)
        simpa only [packetRealSourcePath, Fin.append_right] using read
      have composite : AnalyticAt ℝ (compositeOldReference T B.value) (point a).re := by
        refine analyticAt_pi_iff.mpr fun j => ?_
        refine Fin.addCases (fun e => ?_) (fun e => ?_) j
        · have read := (analyticAt_pi_iff.mp path) (Fin.castAdd k e)
          simpa only [compositeOldReference, packetRealSourcePath, Fin.append_left] using read
        · simpa only [compositeOldReference, Fin.append_right] using (analyticAt_pi_iff.mp branch) e
      have input (x : ℝ → Space (n + q)) (smooth : ContDiffAt ℝ order x (point a).re) :
          ContDiffAt ℝ order (freePathInput T.path x) (point a).re := by
        refine contDiffAt_pi.mpr fun j => ?_
        refine Fin.addCases (fun e => ?_) (fun e => ?_) j
        · simpa only [freePathInput, Fin.append_left] using (contDiffAt_pi.mp smooth) e
        · simpa only [freePathInput, Fin.append_right] using (freeSmooth e).contDiffAt
      have curves (d : ℕ) (hd : d ≤ order) (j : Fin ((n + q) + k)) :
          realJet d (fun t => (freePathInput T.path (O.reference a) t j : ℂ)) (point a).re =
            realJet d (fun t => (freePathInput T.path (compositeOldReference T B.value) t j : ℂ))
              (point a).re := by
        refine Fin.addCases (fun e => ?_) (fun e => ?_) j
        · simpa only [freePathInput, Fin.append_left] using jets a d hd e
        · simp only [freePathInput, Fin.append_right]
      have near : ∀ᶠ t in 𝓝 (point a).re, packetRealSourcePath T t ∈ R.problem.sourceDomain :=
        path.continuousAt.eventually (R.problem.source_open.mem_nhds (source a))
      have reference : (fun t : ℝ => (T.path.referenceBackground t l : ℂ)) =ᶠ[𝓝 (point a).re]
          fun t => (S.context.realBackgroundFunction
            (freePathInput T.path (compositeOldReference T B.value) t) l : ℂ) := by
        filter_upwards [near, eventually_gt_nhds cut] with t inside past
        rw [freePathInput_composite, references (member a) t past.le inside]
      let L : Space m →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj l)
      have outer : ContDiffAt ℝ order (fun x => L (S.context.realBackgroundFunction x))
          (freePathInput T.path (O.reference a) (point a).re) :=
        L.contDiff.comp_contDiffAt _ (S.context.realBackground_analytic _ (room a _ cut.le)).contDiffAt
      have compare := realJet_comp_eq (input _ (O.reference_contDiffAt a order (point a).re))
        (input _ composite.contDiffAt) outer curves c hc
      refine compare.trans ?_
      simp only [realJet, ← iteratedDeriv_eq_iterate]
      exact (reference.iteratedDeriv_eq c).symm }

#print axioms realJet_comp_eq
#print axioms StripTests.reference_contDiffAt
#print axioms freePathInput_composite
#print axioms graphFrameTrials

end Hilbert16.CleanRoom
