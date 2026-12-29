import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.PaidBounds
import Hilbert16.CleanRoom.Calculus.TrialSheetReads
/-! # The sheets at the real ray are read

At a real point of the first band the evaluated logarithms of the new test give a sheet of the graph. Above it the sheets have trials
through them. The served tests over one real point have one real value there, and they drift from it at most linearly in the height.
So this value is the value of the sheet at the real point, and the served tests run through it. The bounds of the sheets and the
closeness of the equations pass to the real point.
Source: `03-separation.tex:276–277`; `04-calculus.tex:46–77,95–127,233–241,675–687,839–869,905–977`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}
  {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

/-- The derivatives of a sheet are continuous on its domain. -/
theorem sheet_jet_continuous {H : LiftedVectorFunction G.Lift (n + k) q} {r : H.Representative} {y : ComplexSpace (n + k)}
    (hy : y ∈ H.domain r) (w : List (ComplexDerivativeSlot (n + k))) : ContinuousAt (complexVectorJet w (H.value r)) y := by
  refine continuousAt_pi.mpr fun l => ?_
  have smooth : SmoothAt (fun y => H.value r y l) y := contDiffAt_pi.mp ((H.smooth r).contDiffAt ((H.domain_open r).mem_nhds hy)) l
  exact (smooth.jet w).continuousAt

/-- The closeness of the equations passes to a limit point. Source: `04-calculus.tex:839–869`. -/
theorem EquationsClose.limit {sign : Bool} {j : Fin m} {L : Tag} {x : ComplexSpace ((n + q) + k)} {l : Filter ℝ} [l.NeBot]
    {f : ℝ → ComplexSpace ((n + q) + k)} (tends : Tendsto f l (𝓝 x)) (close : ∀ᶠ ε in l, EquationsClose P J sign j L (f ε)) :
    EquationsClose P J sign j L x := by
  intro e
  let Φ : ComplexSpace ((n + q) + k) → ComplexSpace q := fun X c => ((P.equation c).raw sign ⟨j.castSucc, 0⟩).value (e c).representative X
  have smooth : ContDiffAt ℝ (⊤ : ℕ∞) Φ x := contDiffAt_pi.mpr fun c => LiftedBound.smooth_value _ (e c)
  have deriv : ContinuousAt (fderiv ℝ Φ) x := (smooth.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).continuousAt
  have cont : ContinuousAt (fun X => ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp
      ((fderiv ℝ Φ X).comp (unknownInclusion n k q))‖) x :=
    (continuousAt_const.sub (continuousAt_const.clm_comp (deriv.clm_comp continuousAt_const))).norm
  have inside : ∀ᶠ X in 𝓝 x, ∀ c, X ∈ ((P.equation c).raw sign ⟨j.castSucc, 0⟩).domain (e c).representative :=
    eventually_all.mpr fun c => (((P.equation c).raw sign ⟨j.castSucc, 0⟩).domain_open _).mem_nhds (e c).contains
  refine le_of_tendsto (cont.tendsto.comp tends) ?_
  filter_upwards [close, tends.eventually inside] with ε near dom
  exact near fun c => ⟨(e c).representative, dom c, (e c).same_lift⟩

namespace SheetService

variable {symbols : OwningDerivativeSymbols S.context} {A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)} {clean : Bool}

end SheetService

end Hilbert16.CleanRoom.Series
