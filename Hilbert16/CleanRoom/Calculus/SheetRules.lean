import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartBarrier
import Hilbert16.CleanRoom.Calculus.PathMarkedGraph
import Hilbert16.CleanRoom.Calculus.RecordedGraph
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
/-! # The rule of the recorded sheets

In the first band a recorded sheet carries the real determination of the chart and names no path. In a later
band it carries the determination of a tuned free path, and all its free inputs lie extremely near to those of
the path at one time. In every band the logarithms of the chart at the root lie inside one side contour. So the
marks, the free paths and the side power of a family with sheets on whole rays are those of the chart.
Source: `02-flags.tex:288–336,581–634`; `03-separation.tex:36–54,114–147`; `04-calculus.tex:95–109,223–241,889–939,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u}

/-- The size of the free logarithms of a path near one time. -/
def pathSize (path : ℂ → Fin k → ℂ) (z : ℂ) : ℝ :=
  sSup ((fun x => ∑ l, ‖path x l‖) '' closedBall z 2)

/-- The free inputs lie extremely near to those of a path at one time, compared with every fixed expression in
the free logarithms of the path. Source: `02-flags.tex:288–336`; `04-calculus.tex:223–231,998–1004`. -/
def NearPath (path : ℂ → Fin k → ℂ) (z : ℂ) (w : ComplexSpace (n + k)) : Prop :=
  ∀ l, ‖w (Fin.natAdd n l) - Complex.exp (path z l)‖ <
    ‖Complex.exp (path z l)‖ * Real.exp (-Real.exp (Real.exp (pathSize path z)))

/-- The inputs of a path are near to it. -/
theorem nearPath_self {path : ℂ → Fin k → ℂ} {z : ℂ} {w : ComplexSpace (n + k)}
    (input : ∀ l, w (Fin.natAdd n l) = Complex.exp (path z l)) : NearPath path z w := fun l => by
  rw [input, sub_self, norm_zero]
  exact mul_pos (norm_pos_iff.mpr (Complex.exp_ne_zero _)) (Real.exp_pos _)

theorem NearPath.eventually {path : ℂ → Fin k → ℂ} {z : ℂ} {w : ComplexSpace (n + k)} (h : NearPath path z w) :
    ∀ᶠ w' in 𝓝 w, NearPath path z w' :=
  eventually_all.mpr fun l => by
    have c : ContinuousAt (fun w' : ComplexSpace (n + k) => ‖w' (Fin.natAdd n l) - Complex.exp (path z l)‖) w :=
      ((continuous_apply (Fin.natAdd n l)).continuousAt.sub continuousAt_const).norm
    exact c.eventually (gt_mem_nhds (h l))

/-- The mark and the free inputs of a recorded sheet. In the first band the mark is the one real determination of
the chart over the far region. Source: `04-calculus.tex:95–109,223–241,675–687,998–1004`. -/
def MarkRule (S : RealSquarePacketSystem P) (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (tag : Tag) (sign : Bool)
    (band : Fin m) (mark : PathLift Tag k) (w : ComplexSpace (n + k)) : Prop :=
  match mark.2 with
  | none => band = S.context.firstBand ∧ mark.1 = tag
  | some path => band ≠ S.context.firstBand ∧ mark.1 = old path sign band ∧
      (∃ Q : FreePath F, Q.freeLog = path ∧ TunedFreeRules Q) ∧
        ∃ z : ℂ, |z.im| < Real.pi ∧ |(Complex.exp z).im| < Real.pi ∧ NearPath path z w

/-- The rule of the recorded sheets: the mark, the free inputs and the side contour.
Source: `02-flags.tex:581–634`; `03-separation.tex:36–54,114–147`; `04-calculus.tex:95–109,223–241,889–939,998–1004`. -/
def pathRule (S : RealSquarePacketSystem P) (old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) (tag : Tag) (weight power : ℝ) :
    SheetRule Tag m n k q := fun sign band mark w x =>
  MarkRule S old tag sign band mark w ∧ InsideSide S.context weight power sign band mark.1 (ordinaryGraphInput w x)

theorem ordinaryGraphInput_continuous (n q k : ℕ) :
    Continuous fun v : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput v.1 v.2 := by
  refine continuous_pi fun l => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [ordinaryGraphInput, Fin.append_left]
      exact (continuous_apply _).comp continuous_fst
    · simp only [ordinaryGraphInput, Fin.append_left, Fin.append_right]
      exact (continuous_apply _).comp continuous_snd
  · simp only [ordinaryGraphInput, Fin.append_right]
    exact (continuous_apply _).comp continuous_fst

/-- The rule persists at near inputs and roots. -/
theorem pathRule_eventually {S : RealSquarePacketSystem P} {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {tag : Tag} {weight power : ℝ}
    {sign : Bool} {band : Fin m} {mark : PathLift Tag k} {w : ComplexSpace (n + k)} {x : ComplexSpace q}
    (h : pathRule S old tag weight power sign band mark w x) :
    ∀ᶠ v in 𝓝 (w, x), pathRule S old tag weight power sign band mark v.1 v.2 := by
  have input : ContinuousAt (fun v : ComplexSpace (n + k) × ComplexSpace q => ordinaryGraphInput v.1 v.2) (w, x) :=
    (ordinaryGraphInput_continuous n q k).continuousAt
  have side := input.eventually h.2.eventually
  have first : ∀ᶠ v : ComplexSpace (n + k) × ComplexSpace q in 𝓝 (w, x), MarkRule S old tag sign band mark v.1 := by
    have fst : ContinuousAt (Prod.fst : ComplexSpace (n + k) × ComplexSpace q → ComplexSpace (n + k)) (w, x) :=
      continuous_fst.continuousAt
    refine fst.eventually (p := fun w' => MarkRule S old tag sign band mark w') ?_
    have rule := h.1
    rcases mark with ⟨t, _ | path⟩
    · exact Eventually.of_forall fun _ => rule
    · obtain ⟨later, same, tuned, z, low, inner, near⟩ := rule
      exact near.eventually.mono fun w' h => ⟨later, same, tuned, z, low, inner, h⟩
  filter_upwards [first, side] with v h₁ h₂
  exact ⟨h₁, h₂⟩

/-- The recorded root of a test obeys the rule near its input, at the mark of its free path.
Source: `04-calculus.tex:95–109,223–241,889–939,998–1004`. -/
theorem pathRule_of_test {S : RealSquarePacketSystem P} {old : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag} {tag : Tag} {weight power : ℝ}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (tuned : TunedFreeRules T.path) {sign : Bool} {band : Fin m}
    {z : ℂ} (low : |z.im| < Real.pi) (inner : |(Complex.exp z).im| < Real.pi)
    (real : ∀ sign, old T.path.freeLog sign S.context.firstBand = tag)
    {g : ComplexSpace (n + k) → ComplexSpace q} (continuous : ContinuousAt g (T.input z))
    (side : InsideSide S.context weight power sign band (old T.path.freeLog sign band)
      (ordinaryGraphInput (T.input z) (g (T.input z)))) :
    ∀ᶠ w in 𝓝 (T.input z), pathRule S old tag weight power sign band
      (pathMark old S.context.firstBand T.path.freeLog sign band) w (g w) := by
  have here : pathRule S old tag weight power sign band (pathMark old S.context.firstBand T.path.freeLog sign band)
      (T.input z) (g (T.input z)) := by
    refine ⟨?_, side⟩
    unfold pathMark
    by_cases first : band = S.context.firstBand
    · subst first
      simp only [if_true]
      exact ⟨rfl, real sign⟩
    · simp only [if_neg first]
      exact ⟨first, rfl, ⟨T.path, rfl, tuned⟩, z, low, inner,
        nearPath_self fun l => by simp only [PacketTest.input, Fin.append_right]⟩
  exact (continuousAt_id.prodMk continuous).eventually (p := fun v => pathRule S old tag weight power sign band
    (pathMark old S.context.firstBand T.path.freeLog sign band) v.1 v.2) (pathRule_eventually here)

#print axioms pathRule_eventually
#print axioms pathRule_of_test

end Hilbert16.CleanRoom
