import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.MarkEvaluation
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.OwnSize
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.SolvedPoints
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.PacketCalculus.LiftedEvaluation
/-! # Reading at one determination what is known at another

Where a function has at a point the same germs at two determinations, an evaluation at the first one has an evaluation at the second
one with the same jets at the point, so bounds at the point pass from the second to the first. Where the raw functions of a core have the
same germs at the bands of two determinations, the requested occurrences which are defined at the first are defined at the second.
Source: `04-calculus.tex:90–109,223–241,998–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.ScaleLoss
open scoped Topology

section Lifted

variable {Tag : Type} {d : ℕ}

/-- Where a function has at a point the same germs at two lifts, an evaluation at the first lift has one at the second with the same jets
at the point. -/
theorem exists_relift {g : LiftedFunction Tag d} {D : Set ℂ} {input : ℂ → ComplexSpace d} (V : LiftedEvaluation g D input) {z : ℂ}
    (hz : z ∈ D) (cont : ContinuousAt input z) {t : Tag} (same : SameGermAt g V.lift t (input z)) :
    ∃ V' : LiftedEvaluation g (Seed.domain g input t) input, V'.lift = t ∧ z ∈ Seed.domain g input t ∧
      ∀ w, V'.jet w z = V.jet w z := by
  obtain ⟨r⟩ := lifted_representative V hz
  obtain ⟨r', near⟩ := same r
  refine ⟨Seed.along g input t, rfl, Seed.mem_domain cont r', fun w => ?_⟩
  rw [Seed.along_jet g input t cont r' w, evaluation_jet_at_representative V hz r w]
  exact ((complexIndependentJet_eventuallyEq near w).self_of_nhds).symm

/-- Bounds at a point pass between two evaluations with the same jets there. -/
theorem _root_.Hilbert16.CleanRoom.ScaleLoss.PointBound.of_jets {m n k : ℕ} {b : Space n} {R : PacketRequest m n k b} {g g' : LiftedFunction Tag (n + k)} {D D' : Set ℂ}
    {input input' : ℂ → ComplexSpace (n + k)} {V : LiftedEvaluation g D input} {V' : LiftedEvaluation g' D' input'} {z : ℂ}
    (same : ∀ w, V'.jet w z = V.jet w z) {size mass : ℝ} (h : PointBound R V' z size mass) : PointBound R V z size mass :=
  fun w hw => by
    obtain ⟨bound, defect⟩ := h w hw
    refine ⟨by rw [← same]; exact bound, fun c => ?_⟩
    have e : liftedDefect V w (.independent c) z = liftedDefect V' w (.independent c) z := by
      simp only [liftedDefect, same]
    rw [e]
    exact defect c

/-- The input of a test is continuous at the points of its rooms. -/
theorem room_input_continuous {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) : ContinuousAt T.input z := by
  have inOrd := (T.room_ordinary_range hz).1
  have inPath := T.geometry.path_domain sign j hz
  refine continuousAt_pi.mpr fun c => ?_
  refine Fin.addCases (fun a => ?_) (fun l => ?_) c
  · simp only [PacketTest.input, Fin.append_left]
    exact continuousAt_pi.mp (T.ordinary.holomorphic z inOrd).differentiableAt.continuousAt a
  · simp only [PacketTest.input, Fin.append_right]
    exact (analyticAt_cexp.comp ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z inPath)) l)).continuousAt

end Lifted

section Marked

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}

/-- The requested occurrences of a core which are defined at one determination are defined at another one where the raw functions of
the bands at or below whose sides the point lies have the same germs. -/
theorem _root_.Hilbert16.CleanRoom.MarkedAt.of_germs {C : PacketCore Tag F n b} {T : PacketTest F n b R} {mark mark' : Bool → Fin m → Tag} {last : Bool → Tag} {z : ℂ}
    (h : MarkedAt C T mark last z)
    (germs : ∀ sign (j : Fin m), z ∈ (T.geometry.room sign j).belowSide → SameGerms C sign j (mark sign j) (mark' sign j) (T.input z)) :
    MarkedAt C T mark' last z := by
  refine ⟨fun sign α demand => ?_, fun v hv l node owned region => ?_⟩
  · obtain ⟨r⟩ := h.main sign α demand
    rcases label_cases α with ⟨j, β, rfl⟩ | ⟨ν, rfl⟩
    · have below : z ∈ (T.geometry.room sign j).belowSide := by
        rcases demand with ⟨j', β', e', _, region⟩ | ⟨v, _, _, rfl, e', owned, region⟩
        · have same : j = j' := Fin.castSucc_injective _ (congrArg Sigma.fst e')
          rw [same]
          exact ownerRegion_below _ region
        · exact owned_below owned region (congrArg Sigma.fst e')
      rw [labelMark_band] at r ⊢
      obtain ⟨r', _⟩ := (germs sign j below).raw _ rfl r
      exact ⟨r'⟩
    · rw [labelMark_leaf] at r ⊢
      exact ⟨r⟩
  · obtain ⟨r⟩ := h.background v hv l node owned region
    rcases label_cases v.label with ⟨j, β, e⟩ | ⟨ν, e⟩
    · have below : z ∈ (T.geometry.room v.sign j).belowSide := owned_below owned region (congrArg Sigma.fst e)
      rw [e, labelMark_band] at r ⊢
      obtain ⟨r', _⟩ := (germs v.sign j below).backgroundRaw l _ rfl r
      exact ⟨r'⟩
    · rw [e, labelMark_leaf] at r ⊢
      exact ⟨r⟩

/-- A representative of a raw function of a core at the determination of its label passes to another determination where the band of
the label has the same germs. -/
theorem rawRep_of_germs {C : PacketCore Tag F n b} {mark mark' : Bool → Fin m → Tag} {last : Bool → Tag} {sign : Bool} {α : PacketLabel m}
    {y : ComplexSpace (n + k)} (h : Nonempty (RepresentativeAt (C.raw sign α) (labelMark mark last sign α) y))
    (germs : ∀ j : Fin m, α.1 = j.castSucc → SameGerms C sign j (mark sign j) (mark' sign j) y) :
    Nonempty (RepresentativeAt (C.raw sign α) (labelMark mark' last sign α) y) := by
  obtain ⟨r⟩ := h
  rcases label_cases α with ⟨j, β, rfl⟩ | ⟨ν, rfl⟩
  · rw [labelMark_band] at r ⊢
    obtain ⟨r', _⟩ := (germs j rfl).raw _ rfl r
    exact ⟨r'⟩
  · rw [labelMark_leaf] at r ⊢
    exact ⟨r⟩

/-- The same for the raw functions of a background. -/
theorem backgroundRawRep_of_germs {C : PacketCore Tag F n b} {mark mark' : Bool → Fin m → Tag} {last : Bool → Tag} {sign : Bool} (l : Fin m)
    {α : PacketLabel m} {y : ComplexSpace (n + k)}
    (h : Nonempty (RepresentativeAt ((C.backgroundAtlas l).raw sign α) (labelMark mark last sign α) y))
    (germs : ∀ j : Fin m, α.1 = j.castSucc → SameGerms C sign j (mark sign j) (mark' sign j) y) :
    Nonempty (RepresentativeAt ((C.backgroundAtlas l).raw sign α) (labelMark mark' last sign α) y) := by
  obtain ⟨r⟩ := h
  rcases label_cases α with ⟨j, β, rfl⟩ | ⟨ν, rfl⟩
  · rw [labelMark_band] at r ⊢
    obtain ⟨r', _⟩ := (germs j rfl).backgroundRaw l _ rfl r
    exact ⟨r'⟩
  · rw [labelMark_leaf] at r ⊢
    exact ⟨r⟩

end Marked

#print axioms exists_relift
#print axioms PointBound.of_jets
#print axioms MarkedAt.of_germs

end Hilbert16.CleanRoom.Series
