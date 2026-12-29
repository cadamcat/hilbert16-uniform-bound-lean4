import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Calculus.SegmentTaylor
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.SheetPlaceReads
/-! # The sheets above the real ray are read

A served trial through a point of a sheet carries the payments of the old answers to the sheet: the old raw functions are bounded there
in the sizes of the new bands. With the closeness of the equations and their small defects the sheet is read.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,223–241,839–869,905–977`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.ScaleLoss
open Hilbert16.Retest (FlagExponent)
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem} {G : LiftedImplicitGraph S R B}

variable (S) in
/-- The Jacobian of the equations is above a number where their real derivative is within one half of an isomorphism and their
conjugate derivatives are below another number. Source: `04-calculus.tex:210–220,839–869,943–977`. -/
def RegularBelow (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (c η : ℝ) : Prop :=
  ∀ (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) (sign : Bool)
    (p : Fin (m + 1)) (ρ : Reading (sourceAtlas symbols A) sign p) (x : ComplexSpace ((n + q) + k))
    (f : ComplexSpace ((n + q) + k) → ComplexSpace q), (∀ r, Reading.value (.equation r) 0 ρ =ᶠ[𝓝 x] fun x => f x r) →
    DifferentiableAt ℝ f x →
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp ((fderiv ℝ f x).comp (unknownInclusion n k q))‖ ≤ 1 / 2 →
    (∀ r l, ‖wirtBar (unknownCoordinate n k l) (Reading.value (.equation r) 0 ρ) x‖ ≤ η) →
    c ≤ ‖zeroJacobian symbols A sign p ρ x‖

variable (S) in
theorem exists_regularBelow (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) : ∃ c > 0, ∃ η > 0, RegularBelow S J c η := exists_regular S J

/-- The Jacobian at a point where the equations are close to an isomorphism and have small defects.
Source: `04-calculus.tex:839–869,943–977`. -/
theorem RegularBelow.at_point {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {c η : ℝ} (h : RegularBelow S J c η)
    (symbols : OwningDerivativeSymbols S.context) (A : PacketAtlas Tag F (n + q) (Fin.append b u)) {sign : Bool} {j : Fin m} {L : Tag}
    {x : ComplexSpace ((n + q) + k)} (e : ∀ r, RepresentativeAt ((P.equation r).raw sign ⟨j.castSucc, 0⟩) L x)
    (close : EquationsClose P J sign j L x) (small : ∀ r l, ‖wirtBar (unknownCoordinate n k l)
      (Reading.value (At := sourceAtlas symbols A) (sign := sign) (p := j.castSucc) (.equation r) 0 (.full L)) x‖ ≤ η) :
    c ≤ ‖zeroJacobian symbols A sign j.castSucc (.full L) x‖ := by
  refine h symbols A sign j.castSucc (.full L) x (fun X c => ((P.equation c).raw sign ⟨j.castSucc, 0⟩).value (e c).representative X)
    (fun r => ?_) ?_ (close e) small
  · exact Reading.value_packet (symbols := symbols) (A := A) (s := .equation r) (α := (0 : Space j.castSucc.val)) (e r)
  · exact differentiableAt_pi.mpr fun r => (LiftedBound.smooth_value _ (e r)).differentiableAt (by simp)

section Service

variable {V : ServedChart S.context} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
  {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
  {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}

namespace SheetService

section Place

variable (X : SheetService G V mark branch J ρ O A N) {a : X.Index} {z : ℂ}

end Place

variable (symbols : OwningDerivativeSymbols S.context) (A₀ : PacketAtlas Tag F (n + q) (Fin.append b u)) (clean : Bool)

variable {symbols A₀ clean}

end SheetService

end Service

end Hilbert16.CleanRoom.Series
