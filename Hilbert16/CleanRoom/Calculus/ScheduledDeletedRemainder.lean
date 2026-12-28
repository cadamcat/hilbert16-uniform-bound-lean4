import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveFreeInterior
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedJets
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledScalarGeometry
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The remaining directions of a deleted child

The order-zero reading comes from the actual marked history. Every
word differentiating an earlier free input vanishes on the selected
raw domain. Thus the remaining estimates concern only nonempty words
in the independent inputs still present at the child.
Source: `04-calculus.tex:95–109,494–537,588–592`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {d : DeletedChild C} {w : List (ComplexDerivativeSlot (n + k))}

def DeletedChild.Discarded (d : DeletedChild C) (w : List (ComplexDerivativeSlot (n + k))) : Prop :=
  ∃ l, (F.freeNode l).val ≤ d.band.val ∧ ∃ im, (Fin.natAdd n l, im) ∈ w

theorem DeletedChild.discardedJet (discarded : d.Discarded w)
    (U : Set (ComplexSpace n)) (cap : Fin m → ℝ) (rate : ℝ) :
    d.UniformJet V U cap rate w 0 0 0 := by
  obtain ⟨l, earlier, slot⟩ := discarded
  intro R W gaps pay _ _ _ _ _ _ ι A seed O hard _ _ _ rates _ _
  have named : CommonFar A O.bounds.threshold := by
    intro e he
    obtain ⟨t, ht, eq⟩ := O.bounds.threshold_expressions e he
    obtain ⟨s, hs, same⟩ := O.family_threshold_expressions t ht
    rw [eq, same]
    exact rates s hs
  refine ⟨0, O.bounds.threshold, le_rfl, named, ?_⟩
  intro i z hit ready _
  have here := d.domain O gaps pay i (a := z) ⟨hit, (O.family.test i).cut_le_re_of_mem_room hit.1,
    (O.ready_iff i _ _).mpr ready.2.2⟩
  rw [raw_jet_eq_zero_of_later (O.evaluation i) d.sign (PacketLabel.child d.band 0 d.exponent)
    l (Nat.lt_succ_of_le earlier) w slot here, norm_zero, zero_mul]

def DeletedChild.LiveWords (d : DeletedChild C) (V : ServedChart K) : Prop :=
  ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ) (rate : ℝ),
    IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < cap j) ∧ 0 < rate ∧
    ∀ w, w ≠ [] → ¬ d.Discarded w →
      ∃ (J : ℕ) (side : ℝ → ℝ) (lead : ℝ), 0 ≤ lead ∧ d.UniformJet V U cap rate w J side lead

theorem DeletedChild.allWords (value : d.MarkedValue V) (live : d.LiveWords V) : d.AllWords V := by
  obtain ⟨U, cap, r, J, floor, start, op, mem, pos, r0, start0, root⟩ := value.fringe
  obtain ⟨U', cap', r', op', mem', pos', r0', read⟩ := live
  refine ⟨U ∩ U', fun j => min (cap j) (cap' j), min r r', op.inter op', ⟨mem, mem'⟩,
    fun j => lt_min (pos j) (pos' j), lt_min r0 r0', ?_⟩
  intro word
  by_cases empty : word = []
  · subst word
    refine ⟨J, fun _ => floor, start, start0, ?_⟩
    intro R W gaps pay inside small jet taylor side asked ι A seed O hard within powers marks rates tests reference
    exact (root gaps pay (inside.trans inter_subset_left) (fun j => (small j).trans (min_le_left _ _))
      jet taylor side asked O within powers marks rates tests reference).mono tests (min_le_left _ _) le_rfl
  by_cases discarded : d.Discarded word
  · exact ⟨0, 0, 0, le_rfl, discardedJet discarded _ _ _⟩
  obtain ⟨jets, weight, lead, lead0, estimate⟩ := read word empty discarded
  refine ⟨jets, weight, lead, lead0, ?_⟩
  intro R W gaps pay inside small jet taylor side asked ι A seed O hard within powers marks rates tests reference
  exact (estimate gaps pay (inside.trans inter_subset_right) (fun j => (small j).trans (min_le_right _ _))
    jet taylor side asked O within powers marks rates tests reference).mono tests (min_le_right _ _) le_rfl

theorem ScheduledSourcedChart.scalarGeometry_of_liveWords {near : ℕ → Set (ComplexSpace n)}
    {order : ℕ} {Y : Fin v → FrameAtom K}
    (H : ScheduledSourcedChart V near order Y) (e : Fin v) (positive : (Y e).core.tree.array.IsPositive)
    (jets : ∀ d : DeletedChild (Y e).core, d.LiveWords V) :
    ScalarGeometry V (Y e).core :=
  H.scalarGeometry_of_children e positive (gapChildren_of_allWords fun d =>
    d.allWords ((H.cleanup e positive).deletedValue positive (H.law.zero_pruned e) d) (jets d))

#print axioms DeletedChild.discardedJet
#print axioms DeletedChild.allWords
#print axioms ScheduledSourcedChart.scalarGeometry_of_liveWords

end Hilbert16.CleanRoom.Route
