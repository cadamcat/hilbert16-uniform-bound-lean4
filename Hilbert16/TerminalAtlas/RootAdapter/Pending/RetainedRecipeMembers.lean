import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalAnalyticRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestCoordinateMember
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestMonomialMember
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeLeavesOnChart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
/-! # Retest a recipe from its previously selected primitive members

The selected primitive packets stay in the list as the coordinate,
monomial, analytic and polynomial occurrences are retested. The
placement of each occurrence is carried through the later appends.
Source: `04-calculus.tex:95–109,185–241,245–354,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.PacketCalculus
open Joint JointGrowth

variable {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {L : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {O : Set (ComplexSpace S.ordinaryCount)}

/-- An operation on lists which contain the selected members of the
original finite list. -/
def ExtendsFrom (B : Fin v → FrameAtom L)
    (property : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop) : Prop :=
  ∀ {u : ℕ} (T : Fin u → FrameAtom L), CanonicalList.Extends B T → ListedLaw L T →
    (∀ e, (T e).core.realDomain = L.realDomain) →
    ∃ (u' : ℕ) (T' : Fin u' → FrameAtom L) (out : Fin u'),
      CanonicalList.Extends T T' ∧ ListedLaw L T' ∧
      (∀ e, (T' e).core.realDomain = L.realDomain) ∧ property (T' out).core

/-- A new member needing only the listed answers can be formed after
the primitive entries have been selected. -/
theorem ExtendsWith.from {B : Fin v → FrameAtom L}
    {property : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop}
    (h : ExtendsWith (L := L) property) : ExtendsFrom B property :=
  fun T _ => h T

/-- Select a retained primitive using its existing member index. -/
theorem extendsFrom_at {B : Fin v → FrameAtom L}
    {property : PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop}
    (idx : Fin v) (holds : property (B idx).core) : ExtendsFrom B property := by
  intro u T kept law room
  obtain ⟨index, same⟩ := kept
  exact ⟨u, T, index idx, CanonicalList.Extends.refl T, law, room, by rwa [same]⟩

/-- Extend in the order of the finite operand family, carrying the
original index map through each append. -/
theorem extendFrom_family {B : Fin v → FrameAtom L} {s u : ℕ}
    (property : Fin s → PacketCore (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit → Prop)
    (add : ∀ i, ExtendsFrom B (property i)) (T : Fin u → FrameAtom L)
    (retained : CanonicalList.Extends B T) (law : ListedLaw L T)
    (room : ∀ e, (T e).core.realDomain = L.realDomain) :
    ∃ (u' : ℕ) (T' : Fin u' → FrameAtom L) (out : Fin s → Fin u'),
      CanonicalList.Extends T T' ∧ ListedLaw L T' ∧
      (∀ e, (T' e).core.realDomain = L.realDomain) ∧ ∀ i, property i (T' (out i)).core := by
  induction s generalizing u with
  | zero => exact ⟨u, T, Fin.elim0, CanonicalList.Extends.refl T, law, room, fun i => i.elim0⟩
  | succ s ih =>
    obtain ⟨u₁, T₁, out₁, ext₁, law₁, room₁, selected₁⟩ :=
      ih (fun i => property i.castSucc) (fun i => add i.castSucc) T retained law room
    obtain ⟨u₂, T₂, out₂, ⟨keep, same⟩, law₂, room₂, selected₂⟩ :=
      add (Fin.last s) T₁ (retained.trans ext₁) law₁ room₁
    refine ⟨u₂, T₂, Fin.snoc (α := fun _ => Fin u₂) (fun i => keep (out₁ i)) out₂,
      ext₁.trans ⟨keep, same⟩, law₂, room₂, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using selected₂
    | cast i =>
      rw [Fin.snoc_castSucc, same]
      exact selected₁ i

set_option maxHeartbeats 1600000 in
/-- Retest every operation of a finite recipe after its selected
primitive occurrences have been supplied on the common chart. -/
theorem retestedMember_from_primitives
    (Q : RealPacketField (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (eligible : FloorPlan.eligible S free)
    (oldFrame : RootFrame C P.core) (newFrame : RootFrame D Q.core)
    (newScales : ∀ x ∈ Q.core.realDomain, Q.scale x = D.scale x)
    (scales : ∀ x ∈ Q.core.realDomain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (joint : ListedJoint) (B : Fin v → FrameAtom Q.core)
    (f : RootExpression C) (K : PacketCore (FlagLift F) F n b)
    (w : Occurrences (FlagLift F) f) (old : RealizesAt f w K)
    (value : ∀ x ∈ K.realDomain, K.realFunction x = (f.eval x : ℂ))
    (maps : MapsTo (project S free) Q.core.realDomain K.realDomain)
    (oldAtlas : K.backgroundAtlas = P.core.backgroundAtlas)
    (roomU : O ⊆ recipeOrdinaryDomain S.retainedOrdinary f)
    (primitives : ∀ address : PrimitiveLeaves f,
      let leaf := primitiveLeaf f K w address
      ∃ e : Fin v, RetestedMember (D := D) free Q.core O
        (.primitive leaf.model leaf.input leaf.word) leaf.core leaf.occurrence (B e).core) :
    ExtendsFrom B (RetestedMember (D := D) free Q.core O f K w) := by
  induction f generalizing K with
  | primitive =>
    obtain ⟨e, selected⟩ := primitives ()
    exact extendsFrom_at e selected
  | coordinate i => exact ExtendsWith.from (memberExtension_coordinate (O := O) Q eligible i K w old value maps)
  | analytic g G U hg op center hol germ =>
    exact ExtendsWith.from (memberExtension_ordinaryAnalytic (D := D) (L := Q.core) eligible g G U hg op center hol germ
      roomU K w old value maps)
  | monomial γ =>
    exact ExtendsWith.from
      (extendsWith_retested_monomial (O := O) Q eligible γ w old value oldFrame newFrame oldAtlas maps newScales scales)
  | polynomial p fs ih =>
    intro u T retained law room
    have add : ∀ i, ExtendsFrom B (RetestedMember (D := D) free Q.core O (fs i) (w.1 i) (w.2 i)) := by
      intro i
      exact ih i (w.1 i) (w.2 i) (old.2 i).1 (old.2 i).2 (maps.mono_right (old.1.1 i))
        ((old.1.2.2.2.2 i).2.1.trans oldAtlas) (roomU.trans (iInter_subset _ i))
        (fun address => primitives ⟨i, address⟩)
    obtain ⟨u', U, out, extended, laws, rooms, operands⟩ := extendFrom_family _ add T retained law room
    have base := (retest_chart_projection S free eligible).1
    obtain ⟨Z, appended, full, computed⟩ :=
      appendRetestedPolynomial joint base p fs K w old value maps U laws rooms out operands
    let next := Fin.snoc (α := fun _ => FrameAtom Q.core) U Z
    have rooms' (i : Fin (u' + 1)) : (next i).core.realDomain = Q.core.realDomain := by
      induction i using Fin.lastCases with
      | last => simpa only [next, Fin.snoc_last] using full
      | cast i => simpa only [next, Fin.snoc_castSucc] using rooms i
    refine ⟨u' + 1, next, Fin.last u', extended.trans (CanonicalList.Extends.snoc U Z), appended, rooms', ?_⟩
    simpa only [next, Fin.snoc_last] using computed

#print axioms retestedMember_from_primitives

end Hilbert16.CleanRoom.Refinement
