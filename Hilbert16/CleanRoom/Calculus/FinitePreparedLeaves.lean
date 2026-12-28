import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedLeafFamilies
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.PreparedTerminalWords
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.Separation.SuccessorFamilies
/-! # One lead for a finite set of derivative leaves

The leaf exponents determine the closed ordinary room. The finite
derivative request determines the starting answer of each word on one
base answer. The distances of the finitely many leaf comparisons then
have a common upper bound before the selected family is used.
Source: `03-separation.tex:91–112,142–172,1065–1166,1211–1299,1335–1427`;
`04-calculus.tex:494–605`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

private abbrev Word (d : ℕ) := List (ComplexDerivativeSlot d)
private abbrev Leaf (d m : ℕ) := Word d × Space m × ℝ

/-- At the marked columns of one word, a prepared leaf has a terminal
comparison at a tail of the same columns. -/
def TerminalLeafPlacement {R : PacketRequest m n k b} (S : ControlledHistoryFamily D R)
    (ell : Space m) (L : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (z : ℕ → ℂ) (low : Fin m → ℝ), (∀ l, 0 < low l) →
    (∀ᶠ q in atTop, (S.family.test q).workingAnchor + L ≤ (z q).re) →
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) ell
        (ell (packetLastBand C)) (packetLastBand_last C)),
      (∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → 2 * T.epsilon l ≤ low l) ∧ T.backstep ≤ L ∧
      ∀ q, T.anchor q = (z (q + N)).re ∧
        LeafAt (T.isolated q) (S.family.test (q + N)) (S.evaluation (q + N)).lift sign j (z (q + N))

theorem TerminalLeafPlacement.mono {R : PacketRequest m n k b} {S : ControlledHistoryFamily D R}
    {ell : Space m} {L L' : ℝ} (placed : TerminalLeafPlacement S ell L) (le : L ≤ L') :
    TerminalLeafPlacement S ell L' := by
  intro sign j z low low0 ready
  obtain ⟨N, T, angle, back, each⟩ :=
    placed sign j z low low0 (ready.mono fun q ready => by linarith)
  exact ⟨N, T, angle, back.trans le, each⟩

/-- Prepare one ordinary room and a common lead for precisely the leaf
exponents requested by the finite derivative calculation. -/
theorem PreparedTerminalSuccessors.finiteLeaves
    (hm : 0 < m) (L : ℕ) (leaves : Set (Leaf (n + k) m)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (retainedWordPacket hm C D x.1).1.tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c)) :
    ∃ r : ℝ, 0 < r ∧ ∀ (Q : PacketRequest m n k b), Q.retainedJoins = ∅ →
      Q.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
    ∃ (B : PacketRequest m n k b), B.retainedJoins = ∅ ∧
    ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), B.Refines (P.request a) →
      (P.request a).retainedJoins = ∅ →
    ∃ (lag : ℝ) (Rw : {w : Word (n + k) // w.length ≤ L} → PacketRequest m n k b), 0 ≤ lag ∧
      (∀ w, Q.Refines (Rw w) ∧ (Rw w).retainedJoins = ∅ ∧ (Rw w).backstep = (P.request a).backstep) ∧
    ∀ S : ControlledHistoryFamily D (P.request a), P.admits a S → ClockValuesAtMost S.family.threshold 0 →
      (∀ q, (S.family.test q).path.anchor = (S.family.test q).workingAnchor) →
    ∃ U : ∀ w, ControlledHistoryFamily (retainedWordPacket hm C D w.val).2 (Rw w),
      (∀ w, FamilyFollows (U w) S) ∧
      ∀ (x : Leaf (n + k) m) (hx : x ∈ leaves), TerminalLeafPlacement (U ⟨x.1, length x hx⟩) x.2.1 lag := by
  classical
  have each (x : Leaf (n + k) m) (hx : x ∈ leaves) :=
    PreparedTerminalSuccessors.placedLeaf (D := (retainedWordPacket hm C D x.1).2) x.2.1 (zero x hx)
  choose radius positive reads using each
  obtain ⟨r, hr, lower⟩ := exists_pos_le_on finite (fun x => if hx : x ∈ leaves then radius x hx else 1)
    (fun x hx => by rw [dif_pos hx]; exact positive x hx)
  have lower' (x : Leaf (n + k) m) (hx : x ∈ leaves) : r ≤ radius x hx := by
    have le := lower x hx
    rwa [dif_pos hx] at le
  refine ⟨r, hr, fun Q joins box => ?_⟩
  obtain ⟨B, noJoins, base⟩ := exists_joinless_word_request (D := D) hm L Q joins
  refine ⟨B, noJoins, fun P a refines held => ?_⟩
  have selected (w : {w : Word (n + k) // w.length ≤ L}) :=
    P.wordAnswer hm a held w.val Q ((base _ w.property).trans refines) joins
  choose aw fits noJoin backstep lift using selected
  let Rw (w : {w : Word (n + k) // w.length ≤ L}) := (P.words hm w.val).request (aw w)
  have arranged (x : Leaf (n + k) m) (hx : x ∈ leaves) :
      ∃ s : ℝ, 0 ≤ s ∧
        ∀ T : ControlledHistoryFamily (retainedWordPacket hm C D x.1).2 (Rw ⟨x.1, length x hx⟩),
          (P.words hm x.1).admits (aw ⟨x.1, length x hx⟩) T → ClockValuesAtMost T.family.threshold 0 →
          (∀ q, (T.family.test q).path.anchor = (T.family.test q).workingAnchor) →
          TerminalLeafPlacement T x.2.1 s := by
    let w : {w : Word (n + k) // w.length ≤ L} := ⟨x.1, length x hx⟩
    have inside : (Rw w).ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) (radius x hx) :=
      ((fits w).2.2.2.2.2.2.2.2.2.2.2.2.1.trans box).trans (Metric.closedBall_subset_closedBall (lower' x hx))
    exact reads x hx (P.words hm x.1) (aw w) (noJoin w) inside
  choose margin nonneg placements using arranged
  obtain ⟨s, upper⟩ := (finite.image (fun x => if hx : x ∈ leaves then margin x hx else 0)).bddAbove
  let lag := max 0 s
  refine ⟨lag, Rw, le_max_left _ _, fun w => ⟨fits w, noJoin w, backstep w⟩,
    fun S admitted clock anchored => ?_⟩
  choose U admitU follows same using fun w => lift w S admitted
  refine ⟨U, follows, fun x hx => ?_⟩
  let w : {w : Word (n + k) // w.length ≤ L} := ⟨x.1, length x hx⟩
  have le : margin x hx ≤ lag := by
    have h := upper (Set.mem_image_of_mem (fun y => if hy : y ∈ leaves then margin y hy else 0) hx)
    rw [dif_pos hx] at h
    exact h.trans (le_max_right _ _)
  have clock' : ClockValuesAtMost (U w).family.threshold 0 := (same w).symm ▸ clock
  exact (placements x hx (U w) (admitU w) clock' ((follows w).anchored anchored)).mono le

#print axioms TerminalLeafPlacement.mono
#print axioms PreparedTerminalSuccessors.finiteLeaves

end Hilbert16.CleanRoom.JointGrowth
