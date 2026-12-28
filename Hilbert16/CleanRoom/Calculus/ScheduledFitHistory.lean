import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.ScheduledBandCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseFit
import Hilbert16.CleanRoom.Calculus.ScheduledBandwiseWindows
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The recorded room and angles of an analytic answer

A later request retaining its words and its earlier joins inherits
the prescribed room and the ceilings of those joins. Other bands
can take new budgets, and the side weight is chosen anew.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,407–432,494–537,540–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  {c₀ : Fin v} {input : Fin s → Fin v} {H : RegularOperation T coeff} {rm : Room T H.domain}

namespace BandwiseFit

variable (f : ∀ N, BandwiseFit c₀ input H rm V G N)

def room (R : PacketRequest m n k b) : Set (ComplexSpace n) := (f (R.derivatives.sup List.length)).zone

def ceiling (R : PacketRequest m n k b) : Fin m → ℝ :=
  let D := f (R.derivatives.sup List.length)
  bandwiseCap D.cap D.cost R

theorem positive (R : PacketRequest m n k b) (j : Fin m) : 0 < ceiling f R j :=
  bandwiseCap_positive (f _).cap0 (f _).cost0 R j

def Recorded (R : PacketRequest m n k b) : Prop :=
  closure R.ordinary.larger ⊆ room f R ∧
  ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ ceiling f R j

theorem ceiling_eq {R Q : PacketRequest m n k b} (words : Q.derivatives = R.derivatives)
    {j : Fin m} (same : ∀ t : TransitionRequest m, t.band = j → (t ∈ Q.transitions ↔ t ∈ R.transitions)) :
    ceiling f Q j = ceiling f R j := by
  have eq : Q.derivatives.sup List.length = R.derivatives.sup List.length := by rw [words]
  simp only [ceiling, bandwiseCap]
  rw [analyticBandCeiling_band _ Q R j same, eq]

theorem inherited {R Q : PacketRequest m n k b} (paid : Recorded f R)
    (later : LaterRequestExtension R Q) (words : Q.derivatives ⊆ R.derivatives) :
    closure Q.ordinary.larger ⊆ room f Q ∧
      ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ ceiling f Q j := by
  have eq := Finset.Subset.antisymm words (refines_iff.mp later.1).2.words
  refine ⟨?_, fun j hj => ?_⟩
  · have same : room f Q = room f R := by unfold room; rw [eq]
    rw [same]
    exact (closure_mono (refines_iff.mp later.1).1.larger).trans paid.1
  · have move := (later_iff.mp later).2
    rw [ceiling_eq f eq (fun t band =>
      ⟨fun mem => move.joined t mem (band.symm ▸ hj), move.transitions t⟩)]
    exact paid.2 j hj

/-- The order bound and the reserve are free to increase. Only the
ordinary and angular geometry and the cost at each band are fixed. -/
def UniformGeometry : Prop :=
  ∀ N M, (f N).zone = (f M).zone ∧ (f N).cap = (f M).cap ∧ (f N).cost = (f M).cost

theorem inheritedUniform {R Q : PacketRequest m n k b} (paid : Recorded f R)
    (later : LaterRequestExtension R Q) (fixed : UniformGeometry f) :
    closure Q.ordinary.larger ⊆ room f Q ∧
      ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ ceiling f Q j := by
  obtain ⟨zones, caps, costs⟩ := fixed (Q.derivatives.sup List.length) (R.derivatives.sup List.length)
  refine ⟨?_, fun j hj => ?_⟩
  · unfold room
    rw [zones]
    exact (closure_mono (refines_iff.mp later.1).1.larger).trans paid.1
  · simp only [ceiling, bandwiseCap]
    rw [caps, costs, analyticBandCeiling_retained _ later hj]
    exact paid.2 j hj

#print axioms inheritedUniform

theorem inheritedOnHeld {R Q : PacketRequest m n k b} (paid : Recorded f R)
    (later : LaterRequestExtension R Q) (words : WordsKept R Q) (held : R.retainedJoins.Nonempty) :
    closure Q.ordinary.larger ⊆ room f Q ∧
      ∀ j ∈ R.retainedJoins, R.maximumJoinEpsilon j ≤ ceiling f Q j :=
  inherited f paid later (words held)

theorem atControls (O Q : PacketRequest m n k b)
    (held : ∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ ceiling f Q j)
    (jet : (f (Q.derivatives.sup List.length)).bound ≤ O.jetOrder)
    (taylor : (f (Q.derivatives.sup List.length)).bound ≤ O.taylorOrder)
    (inside : closure O.ordinary.larger ⊆ room f Q) :
    ∃ (side : ℝ) (angle : Fin m → ℝ) (pos : ∀ j, 0 < angle j),
      let W := settledControls O side angle pos
      let D := f (Q.derivatives.sup List.length)
      Recorded f (W.withItems Q) ∧
        PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm W Q D.reserve D.reserve0 := by
  obtain ⟨side, angle, pos, all, read⟩ := (f (Q.derivatives.sup List.length)).fit O Q le_rfl held jet taylor inside
  exact ⟨side, angle, pos, ⟨inside, fun j _ => all j⟩, read⟩

#print axioms ceiling_eq
#print axioms inheritedOnHeld
#print axioms atControls

end BandwiseFit

end Hilbert16.CleanRoom.PositiveAnalytic
