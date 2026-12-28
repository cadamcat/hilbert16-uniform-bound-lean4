import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseFit
import Hilbert16.CleanRoom.Calculus.ScheduledFitHistory
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedWindows
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
/-! # Reusing the analytic reservation at a later inventory

For the selected occurrence the derivative list and the old
transition budgets determine the room and the held ceilings.
All other demands are free to vary.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic.BandwiseFit

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  {c₀ : Fin v} {input : Fin s → Fin v} {H : RegularOperation T coeff} {rm : Room T H.domain}
  (f : ∀ N, BandwiseFit c₀ input H rm V G N)

theorem trackedAt {ask Q : PacketRequest m n k b}
    (terms : Q.transitions = ask.transitions) (words : Q.derivatives = ask.derivatives)
    (O : PacketRequest m n k b)
    (held : ∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ ceiling f ask j)
    (jet : (f (ask.derivatives.sup List.length)).bound ≤ O.jetOrder)
    (taylor : (f (ask.derivatives.sup List.length)).bound ≤ O.taylorOrder)
    (inside : closure O.ordinary.larger ⊆ room f ask) :
    let D := f (ask.derivatives.sup List.length)
    ∃ (side : ℝ) (angle : Fin m → ℝ) (pos : ∀ j, 0 < angle j),
      TrackedFit c₀ input H rm V G (Recorded f) (settledControls O side angle pos) Q D.reserve D.reserve0 := by
  have guard (j) (hj : j ∈ O.retainedJoins) : O.maximumJoinEpsilon j ≤ ceiling f Q j := by
    rw [ceiling_eq f words (fun _ _ => by rw [terms])]
    exact held j hj
  have same : Q.derivatives.sup List.length = ask.derivatives.sup List.length := by rw [words]
  dsimp only
  rw [← same]
  have sub : closure O.ordinary.larger ⊆ room f Q := by unfold room; rw [same]; exact inside
  obtain ⟨side, angle, pos, ok, read⟩ := atControls f O Q guard (by rw [same]; exact jet)
    (by rw [same]; exact taylor) sub
  exact ⟨side, angle, pos, read, ok⟩

theorem tracked : TrackedWindows c₀ input H rm V G (Recorded f) := by
  intro _ ask
  let D := f (ask.derivatives.sup List.length)
  exact ⟨room f ask, ceiling f ask, D.bound, D.reserve, D.reserve0, D.opened, D.centre, positive f ask,
    fun O Q _ same words => trackedAt f same.transitions words O⟩

theorem atPart {place : Fin w → Option (Fin v)} (injective : Function.Injective place)
    {P : Set (Fin w)} {e : Fin w} (last : place e = none)
    (R₀ : ListRequest m n k w b) :
    let Q := R₀.member e
    let D := f (Q.derivatives.sup List.length)
    TrackedListWindow c₀ input H rm V G place P (Recorded f) R₀
      (room f Q) (ceiling f Q) D.bound D.reserve D.reserve0 := by
  intro Q D R _ same O _ held jet taylor inside
  by_cases active : e ∈ P
  · have terms : ((analyticClosure H rm).next (R.member e)).transitions = Q.transitions := by
      change (R.items e).transitions = (R₀.items e).transitions
      rw [same e active]
    have words : ((analyticClosure H rm).next (R.member e)).derivatives = Q.derivatives := by
      change (R.items e).derivatives = (R₀.items e).derivatives
      rw [same e active]
    obtain ⟨side, angle, pos, paid⟩ := trackedAt f terms words O held jet taylor inside
    refine ⟨side, angle, pos, fun i _ hi => ?_⟩
    rw [injective (hi.trans last.symm)]
    exact paid
  · refine ⟨O.minimumSideWeight, O.maximumJoinEpsilon, O.maximumJoinEpsilon_positive, fun i hi h => ?_⟩
    exact (active (injective (h.trans last.symm) ▸ hi)).elim

theorem earlier {P : Set (Fin w)} {e : Fin w} (active : e ∈ P)
    {A R₀ R : ListRequest m n k w b} (same : ∀ i ∈ P, R.items i = R₀.items i)
    (paid : Recorded f (A.member e))
    (advance : LaterRequestExtension (A.member e) (R.member e))
    (words : UniformGeometry f ∨ (R.member e).derivatives ⊆ (A.member e).derivatives) :
    closure R.controls.ordinary.larger ⊆ room f (R₀.member e) ∧
      ∀ j ∈ A.controls.retainedJoins, A.controls.maximumJoinEpsilon j ≤ ceiling f (R₀.member e) j := by
  have result := words.elim (inheritedUniform f paid advance) (inherited f paid advance)
  change closure R.controls.ordinary.larger ⊆ room f (R.items e) ∧
    ∀ j ∈ A.controls.retainedJoins, A.controls.maximumJoinEpsilon j ≤ ceiling f (R.items e) j at result
  rw [same e active] at result
  exact result

#print axioms tracked
#print axioms atPart
#print axioms earlier

end Hilbert16.CleanRoom.PositiveAnalytic.BandwiseFit
