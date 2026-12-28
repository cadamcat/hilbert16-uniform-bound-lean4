import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PositiveJointPremises
import Hilbert16.CleanRoom.Calculus.PreparedWindowBandSeams
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledCommonEquations
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # Synchronizing scalar gap readings for a square

Intersect the ordinary neighborhoods and take a positive lower bound
of the scalar ceilings at each band. Only the largest required jet
order and the leads are chosen anew for the requested words.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:34–77,223–231,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint JointGrowth

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F n b} {P : OrdinaryImplicitProblem Tag F n q b u}

def CommonGapSelections (K : PacketCore Tag F n b) (V : ServedChart C) : Prop :=
  ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ),
    IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < cap j) ∧
    ∀ words, ∃ needed : ℕ, ∀ paid : ℕ, needed ≤ paid →
      ∃ (model : PacketRequest m n k b) (lead : ℝ), 0 ≤ lead ∧
        ∀ (back : ℝ) {angles : Fin m → ℝ} (pos : ∀ j, 0 < angles j), (∀ j, angles j ≤ cap j) →
          let Q := windowWordRequest m k b words paid back Finset.univ pos
          ∃ W : PacketRequest m n k b, Q.Refines W ∧ model.SameBeforeCeiling W ∧
            (∀ j, W.maximumJoinEpsilon j = angles j) ∧ U ⊆ W.ordinary.larger ∧
            AngularWindowReadWithReserve K V.chart V.power V.mark Q W lead

variable {S : RealSquarePacketSystem P} {V : ServedChart S.context}

theorem nativeSelections_of_commonGaps (gaps : ∀ c, CommonGapSelections (S.tuple.core c) V)
    (words : ℕ) : NativeWindowEquationSelections S V.toWideChart V.mark V.power words := by
  intro c
  obtain ⟨_, cap, _, _, pos, each⟩ := gaps c
  obtain ⟨needed, atOrder⟩ := each words
  refine ⟨needed, fun paid large => ?_⟩
  obtain ⟨model, lead, lead0, read⟩ := atOrder paid large
  refine ⟨model, cap, lead, pos, lead0, fun back _ positive small => ?_⟩
  obtain ⟨W, refines, same, angles, _, estimates⟩ := read back positive small
  exact ⟨W, refines, same, angles, estimates⟩

def JointGapSelections (K : Fin q → PacketCore Tag F n b) (V : ServedChart C) : Prop :=
  ∀ (upper : Fin m → ℝ), (∀ j, 0 < upper j) →
    ∃ (cap : Fin m → ℝ) (pos : ∀ j, 0 < cap j) (U : Set (ComplexSpace n)),
      (∀ j, cap j ≤ upper j) ∧ IsOpen U ∧ Blueprint.complexify b ∈ U ∧
      ∀ words, ∃ (paid : ℕ) (model : Fin q → PacketRequest m n k b)
        (leads : Fin q → ℝ), (∀ c, 0 ≤ leads c) ∧
        ∀ back : ℝ, let Q := windowWordRequest m k b words paid back Finset.univ pos
        ∃ (request : Fin q → PacketRequest m n k b),
          (∀ c, Q.Refines (request c)) ∧ (∀ c, (model c).SameBeforeCeiling (request c)) ∧
          (∀ c j, (request c).maximumJoinEpsilon j = cap j) ∧ (∀ c, U ⊆ (request c).ordinary.larger) ∧
          ∀ c, AngularWindowReadWithReserve (K c) V.chart V.power V.mark Q (request c) (leads c)

theorem jointGapSelections_of_gaps {K : Fin q → PacketCore Tag F n b} {V : ServedChart C}
    (gaps : ∀ c, CommonGapSelections (K c) V) : JointGapSelections K V := by
  classical
  intro upper upper0
  choose zone ceilings opened centre pos serve using gaps
  choose small small0 below using fun j : Fin m =>
    exists_pos_le_on (Set.finite_univ (α := Fin q)) (fun c => ceilings c j) (fun c _ => pos c j)
  let cap j := min (upper j) (small j)
  have cap0 j : 0 < cap j := lt_min (upper0 j) (small0 j)
  have fits (c : Fin q) (j : Fin m) : cap j ≤ ceilings c j :=
    (min_le_right _ _).trans (below j c (mem_univ c))
  refine ⟨cap, cap0, ⋂ c, zone c, fun _ => min_le_left _ _, isOpen_iInter_of_finite opened,
    mem_iInter.mpr centre, fun words => ?_⟩
  choose need atOrder using fun c => serve c words
  let paid := Finset.univ.sup need
  choose model lead lead0 read using fun c =>
    atOrder c paid (Finset.le_sup (f := need) (Finset.mem_univ c))
  refine ⟨paid, model, lead, lead0, fun back => ?_⟩
  choose W refines same angles room estimates using fun c => read c back cap0 (fits c)
  exact ⟨W, refines, same, angles, fun c => (iInter_subset zone c).trans (room c), estimates⟩

theorem commonEquationSelections_of_gaps (gaps : ∀ c, CommonGapSelections (S.tuple.core c) V) :
    CommonEquationSelections S V :=
  jointGapSelections_of_gaps gaps

#print axioms jointGapSelections_of_gaps
#print axioms nativeSelections_of_commonGaps
#print axioms commonEquationSelections_of_gaps

end Hilbert16.CleanRoom
