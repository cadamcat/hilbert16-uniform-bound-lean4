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
import Hilbert16.CleanRoom.Calculus.FinitePreparedLeaves
import Hilbert16.CleanRoom.Calculus.PositiveJointPoint
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedLeafCut
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.PreparedTerminalWords
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.Separation.SuccessorFamilies
/-! # A finite collection of terminal leaves beyond the working cut -/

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
def TerminalLeafPlacementAtWorkingCut {R : PacketRequest m n k b} (S : ControlledHistoryFamily D R)
    (ell : Space m) (L : ℝ) : Prop :=
  ∀ (sign : Bool) (j : Fin m) (z : ℕ → ℂ) (low : Fin m → ℝ), (∀ l, 0 < low l) →
    (∀ᶠ q in atTop, (S.family.test q).workingAnchor - R.backstep + L ≤ (z q).re) →
    ∃ (N : ℕ) (T : ControlledTerminalFamily D.pathSupply (packetLastBand C) ell
        (ell (packetLastBand C)) (packetLastBand_last C)),
      (∀ l : Fin m, (l = j ∨ l.val + 1 = j.val) → 2 * T.epsilon l ≤ low l) ∧ T.backstep ≤ L ∧
      ∀ q, T.anchor q = (z (q + N)).re ∧
        LeafAt (T.isolated q) (S.family.test (q + N)) (S.evaluation (q + N)).lift sign j (z (q + N))

theorem TerminalLeafPlacementAtWorkingCut.mono {R : PacketRequest m n k b} {S : ControlledHistoryFamily D R}
    {ell : Space m} {L L' : ℝ} (placed : TerminalLeafPlacementAtWorkingCut S ell L) (le : L ≤ L') :
    TerminalLeafPlacementAtWorkingCut S ell L' := by
  intro sign j z low low0 ready
  obtain ⟨N, T, angle, back, each⟩ :=
    placed sign j z low low0 (ready.mono fun q ready => by linarith)
  exact ⟨N, T, angle, back.trans le, each⟩

/-- At each joinless seed, select the word answers over a chosen root
before selecting the family and its reference. The read at each word keeps the working
backstep, the marked paths, and the zero clock budget. Source:
`03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,245–313`. -/
def TerminalWordAnswersWith {core : Word (n + k) → PacketCore Tag F n b}
    (data : ∀ w, PacketData (core w)) (L : ℕ)
    (root : ∀ P : PreparedTerminalSuccessors D, P.Answer → Prop)
    (readRoot : ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), ControlledHistoryFamily D (P.request a) → Prop) : Prop :=
  ∀ (Q : PacketRequest m n k b), Q.retainedJoins = ∅ →
  ∃ (B : PacketRequest m n k b), B.retainedJoins = ∅ ∧
  ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), B.Refines (P.request a) →
    (P.request a).retainedJoins = ∅ → root P a →
  ∀ (w : {w : Word (n + k) // w.length ≤ L}),
    ∃ (T : PreparedTerminalSuccessors (data w.val)) (aw : T.Answer),
      Q.Refines (T.request aw) ∧ (T.request aw).retainedJoins = ∅ ∧
      (T.request aw).backstep = (P.request a).backstep ∧
      ∀ S : ControlledHistoryFamily D (P.request a), P.admits a S → readRoot P a S → ClockValuesAtMost S.family.threshold 0 →
      ∃ U : ControlledHistoryFamily (data w.val) (T.request aw),
        T.admits aw U ∧ FamilyFollows U S ∧ ClockValuesAtMost U.family.threshold 0

/-- At each joinless seed, select the word answers over a chosen root
before selecting the family. The read at each word keeps the working
backstep, the marked paths, and the zero clock budget. Source:
`03-separation.tex:91–112,142–147`; `04-calculus.tex:42–77,245–313`. -/
def TerminalWordAnswersOn {core : Word (n + k) → PacketCore Tag F n b}
    (data : ∀ w, PacketData (core w)) (L : ℕ)
    (root : ∀ P : PreparedTerminalSuccessors D, P.Answer → Prop) : Prop :=
  ∀ (Q : PacketRequest m n k b), Q.retainedJoins = ∅ →
  ∃ (B : PacketRequest m n k b), B.retainedJoins = ∅ ∧
  ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), B.Refines (P.request a) →
    (P.request a).retainedJoins = ∅ → root P a →
  ∀ (w : {w : Word (n + k) // w.length ≤ L}),
    ∃ (T : PreparedTerminalSuccessors (data w.val)) (aw : T.Answer),
      Q.Refines (T.request aw) ∧ (T.request aw).retainedJoins = ∅ ∧
      (T.request aw).backstep = (P.request a).backstep ∧
      ∀ S : ControlledHistoryFamily D (P.request a), P.admits a S → ClockValuesAtMost S.family.threshold 0 →
      ∃ U : ControlledHistoryFamily (data w.val) (T.request aw),
        T.admits aw U ∧ FamilyFollows U S ∧ ClockValuesAtMost U.family.threshold 0

theorem TerminalWordAnswersOn.withReference {core : Word (n + k) → PacketCore Tag F n b}
    {data : ∀ w, PacketData (core w)} {L : ℕ}
    {root : ∀ P : PreparedTerminalSuccessors D, P.Answer → Prop}
    (words : TerminalWordAnswersOn data L root) : TerminalWordAnswersWith data L root (fun _ _ _ => True) := by
  intro Q joins
  obtain ⟨B, noJoins, selected⟩ := words Q joins
  refine ⟨B, noJoins, fun P a refines held permitted w => ?_⟩
  obtain ⟨T, aw, fits, noJoin, backstep, fromLift⟩ := selected P a refines held permitted w
  exact ⟨T, aw, fits, noJoin, backstep, fun S admitted _ clock => fromLift S admitted clock⟩

/-- Place the finitely many leaf exponents on the admitted families of
selected word answers. The word requests and common backstep are fixed
before the family, and every leaf reads the same marked paths. Source:
`03-separation.tex:91–112,1211–1287`; `04-calculus.tex:42–77,541–605`. -/
theorem PreparedTerminalSuccessors.finiteLeavesAtWorkingCutWith
    (core : Word (n + k) → PacketCore Tag F n b) (data : ∀ w, PacketData (core w))
    (root : ∀ P : PreparedTerminalSuccessors D, P.Answer → Prop)
    (readRoot : ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), ControlledHistoryFamily D (P.request a) → Prop)
    (L : ℕ) (leaves : Set (Leaf (n + k) m)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (core x.1).tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c))
    (chooseWords : TerminalWordAnswersWith data L root readRoot) :
    ∃ r : ℝ, 0 < r ∧ ∀ (Q : PacketRequest m n k b), Q.retainedJoins = ∅ →
      Q.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
    ∃ (B : PacketRequest m n k b), B.retainedJoins = ∅ ∧
    ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), B.Refines (P.request a) →
      (P.request a).retainedJoins = ∅ → root P a →
    ∃ (lag : ℝ) (Rw : {w : Word (n + k) // w.length ≤ L} → PacketRequest m n k b), 0 ≤ lag ∧
      (∀ w, Q.Refines (Rw w) ∧ (Rw w).retainedJoins = ∅ ∧ (Rw w).backstep = (P.request a).backstep) ∧
    ∀ S : ControlledHistoryFamily D (P.request a), P.admits a S → readRoot P a S → ClockValuesAtMost S.family.threshold 0 →
    ∃ U : ∀ w, ControlledHistoryFamily (data w.val) (Rw w),
      (∀ w, FamilyFollows (U w) S) ∧
      ∀ (x : Leaf (n + k) m) (hx : x ∈ leaves), TerminalLeafPlacementAtWorkingCut (U ⟨x.1, length x hx⟩) x.2.1 lag := by
  classical
  have each (x : Leaf (n + k) m) (hx : x ∈ leaves) :=
    PreparedTerminalSuccessors.placedLeafAtWorkingCut (D := data x.1) x.2.1 (zero x hx)
  choose radius positive reads using each
  obtain ⟨r, hr, lower⟩ := exists_pos_le_on finite (fun x => if hx : x ∈ leaves then radius x hx else 1)
    (fun x hx => by rw [dif_pos hx]; exact positive x hx)
  have lower' (x : Leaf (n + k) m) (hx : x ∈ leaves) : r ≤ radius x hx := by
    have le := lower x hx
    rwa [dif_pos hx] at le
  refine ⟨r, hr, fun Q joins box => ?_⟩
  obtain ⟨B, noJoins, selected⟩ := chooseWords Q joins
  refine ⟨B, noJoins, fun P a refines held permitted => ?_⟩
  choose T aw fits noJoin backstep lift using selected P a refines held permitted
  let Rw (w : {w : Word (n + k) // w.length ≤ L}) := (T w).request (aw w)
  have arranged (x : Leaf (n + k) m) (hx : x ∈ leaves) :
      ∃ s : ℝ, 0 ≤ s ∧
        ∀ U : ControlledHistoryFamily (data x.1) (Rw ⟨x.1, length x hx⟩),
          (T ⟨x.1, length x hx⟩).admits (aw ⟨x.1, length x hx⟩) U → ClockValuesAtMost U.family.threshold 0 →
          TerminalLeafPlacementAtWorkingCut U x.2.1 s := by
    let w : {w : Word (n + k) // w.length ≤ L} := ⟨x.1, length x hx⟩
    have inside : (Rw w).ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) (radius x hx) :=
      ((fits w).2.2.2.2.2.2.2.2.2.2.2.2.1.trans box).trans (Metric.closedBall_subset_closedBall (lower' x hx))
    exact reads x hx (T w) (aw w) (noJoin w) inside
  choose margin nonneg placements using arranged
  obtain ⟨s, upper⟩ := (finite.image (fun x => if hx : x ∈ leaves then margin x hx else 0)).bddAbove
  let lag := max 0 s
  refine ⟨lag, Rw, le_max_left _ _, fun w => ⟨fits w, noJoin w, backstep w⟩,
    fun S admitted read clock => ?_⟩
  choose U admitU follows clockU using fun w => lift w S admitted read clock
  refine ⟨U, follows, fun x hx => ?_⟩
  let w : {w : Word (n + k) // w.length ≤ L} := ⟨x.1, length x hx⟩
  have le : margin x hx ≤ lag := by
    have h := upper (Set.mem_image_of_mem (fun y => if hy : y ∈ leaves then margin y hy else 0) hx)
    rw [dif_pos hx] at h
    exact h.trans (le_max_right _ _)
  exact (placements x hx (U w) (admitU w) (clockU w)).mono le

/-- Place the finitely many leaf exponents on the admitted families of
selected word answers. The word requests and common backstep are fixed
before the family, and every leaf reads the same marked paths. Source:
`03-separation.tex:91–112,1211–1287`; `04-calculus.tex:42–77,541–605`. -/
theorem PreparedTerminalSuccessors.finiteLeavesAtWorkingCutUsing
    (core : Word (n + k) → PacketCore Tag F n b) (data : ∀ w, PacketData (core w))
    (root : ∀ P : PreparedTerminalSuccessors D, P.Answer → Prop)
    (L : ℕ) (leaves : Set (Leaf (n + k) m)) (finite : leaves.Finite)
    (length : ∀ x ∈ leaves, x.1.length ≤ L)
    (zero : ∀ x ∈ leaves, ∀ (p : Fin m) (c : ℝ), c < x.2.1 p →
      ZeroSubtree (core x.1).tree
        (PacketLabel.child p (prefixCoefficients x.2.1 p) c))
    (chooseWords : TerminalWordAnswersOn data L root) :
    ∃ r : ℝ, 0 < r ∧ ∀ (Q : PacketRequest m n k b), Q.retainedJoins = ∅ →
      Q.ordinary.larger ⊆ Metric.closedBall (fun j => (b j : ℂ)) r →
    ∃ (B : PacketRequest m n k b), B.retainedJoins = ∅ ∧
    ∀ (P : PreparedTerminalSuccessors D) (a : P.Answer), B.Refines (P.request a) →
      (P.request a).retainedJoins = ∅ → root P a →
    ∃ (lag : ℝ) (Rw : {w : Word (n + k) // w.length ≤ L} → PacketRequest m n k b), 0 ≤ lag ∧
      (∀ w, Q.Refines (Rw w) ∧ (Rw w).retainedJoins = ∅ ∧ (Rw w).backstep = (P.request a).backstep) ∧
    ∀ S : ControlledHistoryFamily D (P.request a), P.admits a S → ClockValuesAtMost S.family.threshold 0 →
    ∃ U : ∀ w, ControlledHistoryFamily (data w.val) (Rw w),
      (∀ w, FamilyFollows (U w) S) ∧
      ∀ (x : Leaf (n + k) m) (hx : x ∈ leaves), TerminalLeafPlacementAtWorkingCut (U ⟨x.1, length x hx⟩) x.2.1 lag := by
  obtain ⟨r, hr, ready⟩ := PreparedTerminalSuccessors.finiteLeavesAtWorkingCutWith
    (D := D) core data root (fun _ _ _ => True) L leaves finite length zero chooseWords.withReference
  refine ⟨r, hr, fun Q joins box => ?_⟩
  obtain ⟨B, noJoins, prepare⟩ := ready Q joins box
  refine ⟨B, noJoins, fun P a refines held permitted => ?_⟩
  obtain ⟨lag, Rw, nonneg, fits, fromLift⟩ := prepare P a refines held permitted
  exact ⟨lag, Rw, nonneg, fits, fun S admitted clock => fromLift S admitted True.intro clock⟩

/-- The derivative overlays supply the prepared word answers on every
joinless root answer of their datum. -/
theorem PreparedTerminalSuccessors.retainedWordAnswers (hm : 0 < m) (L : ℕ) :
    TerminalWordAnswersOn (D := D) (fun w => (retainedWordPacket hm C D w).2) L (fun _ _ => True) := by
  intro Q joins
  obtain ⟨B, noJoins, base⟩ := exists_joinless_word_request (D := D) hm L Q joins
  refine ⟨B, noJoins, fun P a refines held _ w => ?_⟩
  obtain ⟨aw, fits, noJoin, backstep, lift⟩ :=
    P.wordAnswer hm a held w.val Q ((base _ w.property).trans refines) joins
  refine ⟨P.words hm w.val, aw, fits, noJoin, backstep, fun S admitted clock => ?_⟩
  obtain ⟨U, admitU, follows, same⟩ := lift S admitted
  exact ⟨U, admitU, follows, same.symm ▸ clock⟩

/-- Prepare one ordinary room and a common lead for precisely the leaf
exponents requested by the finite derivative calculation. -/
theorem PreparedTerminalSuccessors.finiteLeavesAtWorkingCut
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
    ∃ U : ∀ w, ControlledHistoryFamily (retainedWordPacket hm C D w.val).2 (Rw w),
      (∀ w, FamilyFollows (U w) S) ∧
      ∀ (x : Leaf (n + k) m) (hx : x ∈ leaves), TerminalLeafPlacementAtWorkingCut (U ⟨x.1, length x hx⟩) x.2.1 lag := by
  have place := PreparedTerminalSuccessors.finiteLeavesAtWorkingCutUsing (D := D)
    (fun w => (retainedWordPacket hm C D w).1) (fun w => (retainedWordPacket hm C D w).2)
    (fun _ _ => True) L leaves finite length zero (PreparedTerminalSuccessors.retainedWordAnswers hm L)
  obtain ⟨r, hr, placement⟩ := place
  refine ⟨r, hr, fun Q joins box => ?_⟩
  obtain ⟨B, noJoins, prepared⟩ := placement Q joins box
  exact ⟨B, noJoins, fun P a refines held => prepared P a refines held True.intro⟩

#print axioms PreparedTerminalSuccessors.retainedWordAnswers
#print axioms PreparedTerminalSuccessors.finiteLeavesAtWorkingCutWith
#print axioms PreparedTerminalSuccessors.finiteLeavesAtWorkingCutUsing
#print axioms PreparedTerminalSuccessors.finiteLeavesAtWorkingCut

end Hilbert16.CleanRoom.JointGrowth
