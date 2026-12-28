import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
/-! # The completed lower map before transverse inversion -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r e' r' : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)
  {V : Segment X I E}

/-- Assemble the lower variables, the transverse parameter and
the remaining exogenous block in the order of the actual layout.
Source: `05-elimination.tex:233–245,334–352`. -/
def withParameter (q : Space Y.n) (u : ℝ) (z : Space e') : Space (X.n + e') :=
  Fin.append (fun j => (Fin.snoc q u : Space (Y.n + 1)) (Fin.cast R.center.1 j)) z

def lowerVariables (z : Space (X.n + e')) : Space Y.n :=
  fun j => z (Fin.castAdd e' (Fin.cast R.center.1.symm j.castSucc))

def parameter (z : Space (X.n + e')) : ℝ :=
  z (Fin.castAdd e' (Fin.cast R.center.1.symm (Fin.last Y.n)))

theorem withParameter_recovers (z : Space (X.n + e')) :
    R.withParameter (R.lowerVariables z) (R.parameter z) (unknownBlock z) = z := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [withParameter,Fin.append_left]
    obtain ⟨j,rfl⟩ := (finCongr R.center.1.symm).surjective j
    simp only [finCongr_apply,Fin.cast_cast,Fin.cast_refl,id_eq]
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      rfl
  · exact Fin.append_right _ _ _

/-- Eliminate only the lower physical variables. The derivative
of the completed record vector with respect to the fresh parameter
then has the prescribed power precision. This estimates the full
feedback through the solved transverse equation.
Source: `05-elimination.tex:334–352,912–929,943–963`. -/
def lowerRecords (M : Layout V e' r') (ρ : ℕ → ℝ) (power loss accuracy : ℕ) : Prop :=
  R.mode.fresh = 1 →
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ a in atTop,
    let w := ρ (I.indexAt E V.earlier a)
    ∀ z ∈ ball (M.anchor a) (c * w ^ power),
      let q := R.lowerVariables z
      let u := R.parameter z
      let source := fun y v => R.withParameter y v (unknownBlock z)
      let physical := fun y v (j : Fin Y.n) =>
        M.physical a (source y v) (Fin.cast R.center.1.symm j.castSucc)
      let record := fun y v => M.output a (source y v)
      let Yq := fderiv ℝ (fun y => physical y u) q
      let Rq := fderiv ℝ (fun y => record y u) q
      let Yu := deriv (physical q) u
      let Ru := deriv (record q) u
      z ∈ M.domain a ∧ Yq.IsInvertible ∧ ‖Yq.inverse‖ ≤ K * (w ^ loss)⁻¹ ∧
        ‖Ru - Rq (Yq.inverse Yu)‖ ≤ K * w ^ accuracy

/-- All inverted generators of the lifted formulas, including
the new helper stores, satisfy two-sided bounds at the images of
the selected endpoint on each prefix. Source: `05-elimination.tex:264–269,
283–314,451–462,1018–1026`. -/
def moderateOutput (V : Segment X I E) (ρ : ℕ → ℝ) : Prop :=
  ∀ i c, V.changes[i]? = some c →
    let U := V.stage i
    ∃ (suffix : U.Earlier E) (same : I.m = U.m),
      ∀ γ ∈ Factors.change I.F (I.instructions ++ (V.changes.take i).flatMap Change.instructions) c,
        Factors.moderate γ
          (fun a l => U.field.scale (U.inputAt E suffix (E.anchors.point a)) (Fin.cast same l))
          (ρ ∘ I.indexAt E V.earlier)

#print axioms withParameter_recovers
#print axioms lowerRecords
#print axioms moderateOutput

end Hilbert16.CleanRoom.LiftRequest
