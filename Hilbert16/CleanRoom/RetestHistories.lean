import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.PacketRestrictionComposition
/-! # The histories chosen for the primitive retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Hilbert16.Blueprint
open scoped Topology

variable {T : Type} {M N L : ℕ} {F' : FlagSignature M L} {b' : Space N}
  {K : PacketCore T F' N b'}

/-- The selected histories follow one actual anchor family at the working
request of the datum. The evaluation carries its own path and mark.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,1109–1113`. -/
def RetestAnchorFamily (D : PacketData K) (B : PacketRegimeWitness K)
    (R : PacketRequest M N L b') :=
  { history : ℕ → D.availability.History //
    ∃ (targets : PacketTargets K (D.plan R).working)
      (tests : IndependentAnchorTests targets (D.plan R).comparisons),
      ∃ offset : ℕ, (∀ q, targets.point q = B.point (q + offset)) ∧
      ∀ q,
        (D.availability.state (history q)).request = (D.plan R).working ∧
        HEq ((D.availability.state (history q)).family.test ()) (tests.family.test q) ∧
        ((D.availability.state (history q)).evaluation ()).lift = (tests.evaluation q).lift }

/-- The selected histories already belong to this datum. -/
def RetestAnchorFamily.history {D : PacketData K} {B : PacketRegimeWitness K}
    {R : PacketRequest M N L b'}
    (family : RetestAnchorFamily D B R) : ℕ → D.availability.History := family.val

theorem RetestAnchorFamily.request_eq {D : PacketData K} {B : PacketRegimeWitness K}
    {R : PacketRequest M N L b'}
    (family : RetestAnchorFamily D B R) (q : ℕ) :
    (D.availability.state (family.history q)).request = (D.plan R).working := by
  obtain ⟨_,_,_,_,attached⟩ := family.property
  exact (attached q).1

private theorem same_anchor_input {R R' : PacketRequest M N L b'}
    {left : PacketTest F' N b' R} {right : PacketTest F' N b' R'}
    (request : R = R') (test : HEq left right) :
    left.input left.workingAnchor = right.input right.workingAnchor := by
  subst R'
  rw [eq_of_heq test]

/-- The fitted histories use a strictly increasing subsequence of the
prescribed real anchors. Source: `04-calculus.tex:46–77,1109–1125`. -/
theorem RetestAnchorFamily.anchor_points {D : PacketData K} {B : PacketRegimeWitness K}
    {R : PacketRequest M N L b'} (family : RetestAnchorFamily D B R) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ q,
      let test := (D.availability.state (family.history q)).family.test ()
      test.input test.workingAnchor = fun j => (B.point (s q) j : ℂ) := by
  obtain ⟨targets,tests,offset,onRegime,attached⟩ := family.property
  refine ⟨fun q => tests.subsequence q + offset,
    fun _ _ h => Nat.add_lt_add_right (tests.strictMono h) _, fun q => ?_⟩
  exact (same_anchor_input (attached q).1 (attached q).2.1).trans
    ((tests.anchor_input q).trans
      (congrArg (fun x : Space (N + L) => fun j => (x j : ℂ)) (onRegime (tests.subsequence q))))

/-- Every finite request admits a tail of the prescribed saturated real
anchors. Ordinary convergence places this tail in the request's room.
Source: `04-calculus.tex:46–77,1109–1125`. -/
private theorem targets_on_regime (W : PacketRegimeWitness K) (R : PacketRequest M N L b') :
    ∃ (targets : PacketTargets K R) (offset : ℕ),
      ∀ q, targets.point q = W.point (q + offset) := by
  have hcomplex : Tendsto (fun q => fun j : Fin N =>
      (W.point q (Fin.castAdd L j) : ℂ)) atTop (𝓝 (fun j => (b' j : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_pi_nhds.mp W.ordinary_converges) j)
  have hroom := hcomplex.eventually
    (R.ordinary.smaller_open.mem_nhds R.ordinary.contains_germ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hroom
  refine ⟨{
    firstBand := K.firstBand
    firstBand_zero := K.firstBand_zero
    point := fun q => W.point (q + N)
    point_admissible := fun q => W.admissible (q + N)
    lift := fun q => K.realLift (W.point (q + N))
    lift_real := fun _ => rfl
    central := fun q => K.realCentral _ (W.admissible (q + N))
    logarithm := fun q i => K.realLogarithm _ (W.admissible (q + N)) i
    background := fun q i => K.realBackground _ (W.admissible (q + N)) i
    logarithm_real := fun q i => K.real_logarithm_values _ (W.admissible (q + N)) i
    background_real := fun q i => K.real_background_values _ (W.admissible (q + N)) i
    ordinary_range := fun q => hN (q + N) (by omega)
    flag := W.flag.tail N
    flag_saturated := W.flag_saturated.tail N
    flag_scale := fun q i => W.flag_scale (q + N) i
    flag_background := fun q i => W.flag_background (q + N) i
  }, N, fun _ => rfl⟩

/-- Choose the fitted histories at targets on the exact real regime of
the retest. Source: `04-calculus.tex:46–77,1109–1125`. -/
def RetestAnchorFamily.ofRegime (D : PacketData K) (B : PacketRegimeWitness K)
    (R : PacketRequest M N L b') : RetestAnchorFamily D B R := Classical.choice (by
  obtain ⟨targets,offset,points⟩ := targets_on_regime B (D.plan R).working
  obtain ⟨tests,history,attached⟩ := D.availability.through_anchors R targets
  exact ⟨⟨history,targets,tests,offset,points,attached⟩⟩)

/-- An edge of the datum's actual continuation tree. -/
def RetestHistoryStep (D : PacketData K) (h after : D.availability.History) : Prop :=
  ∃ (R : PacketRequest M N L b') (extension : LaterRequestExtension (D.availability.state h).request R)
    (words : HeldDemandsKept (D.availability.state h).request R),
    after = D.availability.next h R extension words

/-- The retest uses the chosen anchor histories and their actual continuations.
A later finite demand retains the fixed earlier path and lifts via the datum.
Source: `03-separation.tex:106–112`, `04-calculus.tex:73–77,1109–1113`. -/
def SelectedRetestHistory {D : PacketData K} {B : PacketRegimeWitness K}
    (selected : ∀ R, RetestAnchorFamily D B R) (h : D.availability.History) : Prop :=
  ∃ (R : PacketRequest M N L b') (q : ℕ),
    Relation.ReflTransGen (RetestHistoryStep D) ((selected R).history q) h

theorem SelectedRetestHistory.anchor {D : PacketData K} {B : PacketRegimeWitness K}
    {selected : ∀ R, RetestAnchorFamily D B R}
    (R : PacketRequest M N L b') (q : ℕ) : SelectedRetestHistory selected ((selected R).history q) :=
  ⟨R,q,.refl⟩

theorem SelectedRetestHistory.later {D : PacketData K} {B : PacketRegimeWitness K}
    {selected : ∀ R, RetestAnchorFamily D B R}
    {h : D.availability.History} (prior : SelectedRetestHistory selected h)
    (R : PacketRequest M N L b') (extension : LaterRequestExtension (D.availability.state h).request R)
    (words : HeldDemandsKept (D.availability.state h).request R) :
    SelectedRetestHistory selected (D.availability.next h R extension words) := by
  obtain ⟨start,q,steps⟩ := prior
  exact ⟨start,q,steps.tail ⟨R, extension, words, rfl⟩⟩

#print axioms RetestAnchorFamily.anchor_points
#print axioms RetestAnchorFamily.ofRegime

end Hilbert16.CleanRoom.Refinement
