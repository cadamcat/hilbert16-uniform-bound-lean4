import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftPlaced
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReorderNear
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionInput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackPrefix
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.TransverseTrack
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
/-! # The width at the transported center hit

For either substitution the first transverse equation is evaluated
at the transported inputs of the completed center hit. Its small derivative
in the transverse direction bounds the resulting displacement by the width
on the zero section at those same inputs.
Source: `05-elimination.tex:120–135,233–245,264–281,387–400`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

theorem Width.Regular.transverse_of_tracking (calculus : Packages.FormulaPacketClosure source)
    {v : StageWidth I} (reg : v.Regular I) {power : ℕ} (hp : 0 < power)
    {u : ℝ} {param : ℕ → ℝ} (limit : Tendsto param atTop (𝓝 u)) (w : Fin I.n) (center : I.b w = 0)
    {t : ℕ → Space (I.n + I.k)} {σ : ℕ → ℕ} (h : Tracks I.anchors.point I.b t σ)
    (inside : ∀ᶠ i in atTop, t i ∈ I.field.core.realDomain)
    (fixed : ∀ᶠ i in atTop, t i (Fin.castAdd I.k w) = v.current I (t i) ^ power * param i) :
    ∀ᶠ i in atTop, |t i (Fin.castAdd I.k w)| ≤ 2 * |param i| *
      |v.current I (transverseCenter (Fin.castAdd I.k w) (t i))| ^ power := by
  obtain ⟨p, rfl⟩ : ∃ p, power = p + 1 := ⟨power - 1, by omega⟩
  let f := v.formula.pow (p + 1)
  have wf : Stage.wellFormed I.slots I.anchors f :=
    PacketFormula.admissible_pow _ reg.admissible _
  obtain ⟨ok, _, _⟩ := (calculus.1 I).1 f wf
  have strict : PacketFormula.StrictArray ((I.history.packet f).get ok) :=
    reg.strict_power p (Option.some_get ok).symm
  have value (x) : I.history.value f x = v.current I x ^ (p + 1) :=
    PacketFormula.eval_power _ _ _ _ _
  have rule := I.history.transverse_tracking f ok strict limit w center h inside
    (by simpa only [value] using fixed)
  simpa only [value, abs_pow] using rule

namespace LiftRequest

variable (R : LiftRequest X I L)

theorem transverse_at_hit (calculus : Packages.FormulaPacketClosure source)
    (h : I.Earlier W) {extra : ℕ} (p : CommonInputs J W extra) (proj : CommonInputs J I 1)
    (lower : ∀ i, (proj.ordinary i).val = i.val)
    (inputs : ∀ x, proj.project (I.inputAt W h x) = p.project x)
    {time : ℕ → ℕ} (aligned : ∀ i, p.project (W.anchors.point i) = R.hit (time i))
    {w : Fin I.n} (hw : w.val = J.n) {power : ℕ} (hp : 0 < power)
    {u : ℝ} {param : ℕ → ℝ} (limit : Tendsto param atTop (𝓝 u))
    (fixed : ∀ᶠ i in atTop, I.inputAt W h (W.anchors.point i) (Fin.castAdd I.k w) =
      R.width.current I (I.inputAt W h (W.anchors.point i)) ^ power * param i) :
    ∀ᶠ i in atTop, |I.inputAt W h (W.anchors.point i) (Fin.castAdd I.k w)| ≤
      2 * |param i| * |R.referenceWidth (time i)| ^ power := by
  have center : I.b w = 0 :=
    (Fin.heq_fun_iff R.augmented.1).mp
      (Endpoint.restrict_base R.augmented.2.2.2.1 R.augmented.2.2.2.2).1 w
  have bound := R.regular.transverse_of_tracking calculus hp limit w center h.tracks_anchors
    (Eventually.of_forall fun i => h.inside _ (W.anchors.admissible i)) fixed
  filter_upwards [bound] with i hi
  have eq := R.augmented.inputAt_project proj lower (Fin.castAdd I.k w) hw
    (I.inputAt W h (W.anchors.point i))
  rw [inputs, aligned] at eq
  rw [referenceWidth, eq]
  exact hi

end LiftRequest

#print axioms Width.Regular.transverse_of_tracking
#print axioms LiftRequest.transverse_at_hit

end Hilbert16.CleanRoom
