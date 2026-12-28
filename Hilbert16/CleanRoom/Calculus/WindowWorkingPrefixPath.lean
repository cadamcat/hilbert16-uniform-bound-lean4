import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedScalarLaterPrecision
import Hilbert16.CleanRoom.Calculus.TerminalWorkingPrefix
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowWorkingAdvanceNumbers
import Hilbert16.CleanRoom.Calculus.WindowWorkingNegativeAtPrefix
import Hilbert16.CleanRoom.Calculus.WindowWorkingPrefixNumbers
import Hilbert16.CleanRoom.Calculus.ZeroLeafCofinalReach
import Hilbert16.CleanRoom.Calculus.ZeroLeafWorkingLabelData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawChartPaths
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Separation.ChildRequestAt
import Hilbert16.Separation.SuccessorFamilies
/-! # The finite prefix of a selected negative label

Choose the requests and their bounds until the band of the label. The
family then follows those steps on matching cofinal tails.
Source: `03-separation.tex:91–112,1236–1264,1335–1392`;
`04-calculus.tex:504–532`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.OwnAnswers

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ}
  {P : OwnAnswers V growth} {service : RoomService V near} {regime : PacketRegimeWitness C}
  {within : P.FirstRoomsIn service}

local notation "H" => (P.windowTrackedHistories service regime within)

set_option maxHeartbeats 6500000 in
/-- Serve the finite prefix leading to a designated negative child. -/
theorem exists_window_working_negative_after_prefix_atPower (later : (H).LaterFamilies) (targets : (H).TargetFamilies)
    (probes : (H).ProbesAndAims) (order : ℕ) (coherence : PacketCoherence C order P.plan)
    (ν : Retest.FlagExponent m) (p : Fin m) (hp : p.val + 1 < m)
    (c : ℝ) (hc : c ∈ earlierChildSet C p (exponentCoordinates m ν) (exponentCoordinates m ν p))
    (O : OrdinaryRoom n b) (R₀ : PacketRequest m n k b)
    (zero : ∀ (j : Fin m) (t : ℝ), t < exponentCoordinates m ν j →
      ZeroSubtree C.tree (PacketLabel.child j (prefixCoefficients (exponentCoordinates m ν) j) t))
    (cap : Fin m → ℝ) (cap0 : ∀ j, 0 < cap j)
    (prepare : ∀ (answer : P.answers.Answer) (j : Fin m), j ≤ p →
      (∀ l ∈ (P.answers.working answer).retainedJoins, l < j) →
      (P.answers.working answer).ordinary.larger ⊆ R₀.ordinary.larger →
      ∀ t, t = exponentCoordinates m ν j ∨
        t ∈ earlierChildSet C j (exponentCoordinates m ν) (exponentCoordinates m ν j) →
      ∀ (eps : Fin m → ℝ), (∀ l, 0 < eps l) →
        (∀ l ∈ (P.answers.working answer).retainedJoins, eps l ≤ (P.answers.working answer).maximumJoinEpsilon l) →
      ∀ ε : ℝ, 0 < ε → P.answers.PreciseLaterAt answer
        (childRequestAt C (P.answers.working answer) j (exponentCoordinates m ν) t 1 one_pos)
        eps (fun l => min (cap l) ε))
    (start : Fin m) (below : start ≤ p) (answer : P.answers.Answer) (advance clock side power σ : ℝ)
    (eps : Fin m → ℝ) (clock0 : 0 ≤ clock) (powerLow : 2 < power)
    (powerHigh : power ≤ V.power) (σ0 : 0 < σ) (eps0 : ∀ j, 0 < eps j)
    (keptEps : ∀ j ∈ (P.answers.working answer).retainedJoins, eps j ≤ (P.answers.working answer).maximumJoinEpsilon j)
    (room : (P.answers.working answer).ordinary.larger ⊆ R₀.ordinary.larger)
    (held : ∀ j ∈ (P.answers.working answer).retainedJoins, j < start)
    (windowService : ∀ (T : ℕ) (Q : PacketRequest m n k b), Q.jetOrder ≤ T → Q.taylorOrder ≤ T →
      (∀ j, Q.maximumJoinEpsilon j ≤ service.ceiling T j) →
      ∃ (depth : RayDepth V.chart) (jets : ℕ), WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q)
    (backgrounds : WindowBackgroundsIn V.chart near V.order) :
    let D := (H).datum regime later targets probes order coherence
    ∃ L θ A c₀ : ℝ, 0 < θ ∧ 0 < c₀ ∧
      ∀ Seed : ControlledHistoryFamily D R₀ → Prop,
        (∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          ∃ (N : ℕ) (Q : TerminalWorkingPrefix D start (exponentCoordinates m ν)),
            WindowWorkingPrefixWithNumbers V near growth O (P.answers.working answer)
              clock side power σ eps Q ∧ CofinalRoomAdvance S Q.source N advance) →
        ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp L θ A power c₀) := by
  dsimp only
  let D := (H).datum regime later targets probes order coherence
  let ell := exponentCoordinates m ν
  let Ready (j : Fin m) (a : P.answers.Answer) (advance clock side power σ : ℝ) (eps : Fin m → ℝ)
      (Seed : ControlledHistoryFamily D R₀ → Prop) : Prop :=
    ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
      ∃ (N : ℕ) (Q : TerminalWorkingPrefix D j ell),
        WindowWorkingPrefixWithNumbers V near growth O (P.answers.working a) clock side power σ eps Q ∧
        CofinalRoomAdvance S Q.source N advance
  have build (d : ℕ) : ∀ (j : Fin m), j ≤ p → p.val - j.val = d →
      ∀ (answer : P.answers.Answer) (advance clock side power σ : ℝ) (eps : Fin m → ℝ),
        0 ≤ clock → 2 < power → power ≤ V.power → 0 < σ → (∀ l, 0 < eps l) →
        (∀ l ∈ (P.answers.working answer).retainedJoins, eps l ≤ (P.answers.working answer).maximumJoinEpsilon l) →
        (P.answers.working answer).ordinary.larger ⊆ R₀.ordinary.larger →
        (∀ l ∈ (P.answers.working answer).retainedJoins, l < j) →
      ∃ L θ A c₀ : ℝ, 0 < θ ∧ 0 < c₀ ∧
        ∀ Seed : ControlledHistoryFamily D R₀ → Prop, Ready j answer advance clock side power σ eps Seed →
          ∀ S : ControlledHistoryFamily D R₀, D.uniform_forward_anchors.certified R₀ S → Seed S →
          Nonempty (WorkingLabelRead S p (exponentCoordinates m ν) c hp L θ A power c₀) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro j below remain a advance clock side power σ eps clock0 powerLow powerHigh σ0 eps0 kept room held
      rcases lt_or_eq_of_le below with before | same
      · have nextBelow : j.val + 1 ≤ p.val := Fin.lt_def.mp before
        let j' : Fin m := ⟨j.val + 1, nextBelow.trans_lt p.isLt⟩
        obtain ⟨a', shift, clock', side', σ', eps', _, nextClock0, rate0, eps'0, hnextJoins, smaller, kept', step⟩ :=
          exists_window_working_advance_at_numbers_atPower (within := within) later targets probes order coherence
            a j ell j'.isLt O clock clock0 side power σ powerLow powerHigh σ0 eps cap eps0 cap0 kept
            (fun t ht => zero j t (Set.mem_Iio.mp ht.2)) (fun t ht => prepare a j below held room t ht eps eps0 kept) windowService backgrounds
        have held' (l : Fin m) (h : l ∈ (P.answers.working a').retainedJoins) : l < j' := by
          rw [hnextJoins, Finset.mem_insert] at h
          have step : j < j' := Fin.lt_def.mpr (Nat.lt_succ_self j.val)
          exact h.elim (fun equal => equal.symm ▸ step) (fun old => (held l old).trans step)
        let power' := power
        have depth : p.val - j'.val < d := by
          dsimp [j']
          omega
        obtain ⟨L, θ, A, c₀, θ0, c₀0, readLabel⟩ := ih _ depth j' (Fin.le_def.mpr nextBelow) rfl
          a' (advance + shift) clock' side' power' σ' eps' nextClock0
          powerLow powerHigh rate0 eps'0
          (fun l _ => kept' l) (smaller.trans room) held'
        refine ⟨L, θ, A, c₀, θ0, c₀0, fun Seed enter => readLabel Seed ?_⟩
        intro S hS seed
        obtain ⟨N, Q, hQ, reached⟩ := enter S hS seed
        obtain ⟨M, T, hT, next⟩ := step Q hQ
        exact ⟨M + N, T, hT, reached.trans next⟩
      · subst j
        exact exists_window_working_negative_at_prefix_atPower (within := within) later targets probes order coherence
          a p ν hp c O advance clock clock0 side power σ powerLow powerHigh σ0 eps cap eps0 cap0 kept hc
          (zero p) (fun t ht => prepare a p le_rfl held room t (Or.inr ht) eps eps0 kept) R₀ windowService backgrounds
  exact build _ start below rfl answer advance clock side power σ eps clock0 powerLow powerHigh σ0 eps0 keptEps room held

#print axioms exists_window_working_negative_after_prefix_atPower

end Hilbert16.CleanRoom.JointGrowth.OwnAnswers
