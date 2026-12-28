import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.CleanedLastBand
import Hilbert16.CleanRoom.Calculus.OldReads
import Hilbert16.CleanRoom.Calculus.PositiveDerivGerms
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.SolvedTransition
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.Retest.FormalArray
/-! # Negative child jets at the marked sheet points

At a nonfinal band the child is read at the next mark. At a final
band positivity and the actual coefficient domain give vanishing of
all negative jets on the ordinary room of the family.
Source: `03-separation.tex:132–147,191–205`, `04-calculus.tex:101–127,494–537,839–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {point : ι → ℂ} {owner : ι → Bool × Fin m} {rate : ℝ} {lift : ι → Bool → Fin m → Tag}

def TrialChildJets (A : ControlledPacketTests F b R ι) (C : PacketCore Tag F n b)
    (point : ι → ℂ) (owner : ι → Bool × Fin m) (lift : ι → Bool → Fin m → Tag) (d : ℕ) (rate : ℝ) : Prop :=
  ∃ (M : ℝ) (gate : RateThreshold m), 0 ≤ M ∧ CommonFar A gate ∧
    ∀ i sign (j : Fin m) (next : j.val + 1 < m), owner i = (sign, j) →
      ClearPoint (A.test i) sign j (point i) →
      ((A.test i).geometry.room sign j).good (point i).re < signedHeight sign (point i) →
      ForwardTarget A gate i (point i) → ∀ a ∈ C.tree.children sign j 0, a < 0 →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ d →
          ‖germJet (C.raw sign (PacketLabel.child j 0 a)) (lift i sign ⟨j.val + 1, next⟩)
            ((A.test i).input (point i)) w‖ ≤ M * Real.exp (-rate * (A.test i).path.joinCost j (point i).re)

theorem TrialChildJets.atTransition (child : TrialChildJets A C point owner lift d rate)
    (marks : ∀ i, (E i).lift = lift i)
    {t : TransitionRequest m} (zero : t.prefixValues = 0) (next : t.band.val + 1 < m) :
    NegativeAtTrial A E point owner t d rate := by
  obtain ⟨M, gate, M0, common, read⟩ := child
  refine ⟨M, gate, M0, common, ?_⟩
  intro i owned clear high target a mem neg here w short
  rw [evaluation_jet_eq_germJet _ here w, raw_nextLift]
  rw [zero] at mem
  simp only [nextLift, dite_eq_left next, marks, zero]
  exact read i _ _ next owned clear high target a mem neg w short

theorem negativeAtTrial_last (positive : C.tree.array.IsPositive)
    {t : TransitionRequest m} (zero : t.prefixValues = 0) (last : t.band.val + 1 = m)
    (fits : ∀ a ∈ C.tree.children t.sign t.band 0, a < 0 →
      ∀ terminal : (PacketLabel.child t.band 0 a).1 = Fin.last m,
        R.ordinary.larger ⊆ (C.coefficient t.sign ((PacketLabel.child t.band 0 a).terminalExponent terminal)).domain) :
    NegativeAtTrial A E point owner t d rate := by
  refine ⟨0, ⟨[]⟩, le_rfl, CommonFar.nil (A := A), ?_⟩
  intro i _ clear high _ a mem neg here w _
  rw [zero_mul, norm_le_zero_iff]
  cases m with
  | zero => exact Fin.elim0 t.band
  | succ l =>
    obtain ⟨sign, j, α, budget⟩ := t
    change j.val + 1 = l + 1 at last
    have eq : j = Fin.last l := Fin.ext (Nat.succ.inj last)
    subst j
    change α = 0 at zero
    subst α
    exact Cleanup.terminalNegativeChild_rawJet_eq_zero positive (E i) sign neg
      (fits a mem neg (Fin.ext rfl)) (fringe_of_clear clear high) here w

#print axioms TrialChildJets.atTransition
#print axioms negativeAtTrial_last

end Hilbert16.CleanRoom.Series
